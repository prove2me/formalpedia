-- Prove2me | Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
-- name    : PPSLattice_ReactiveTapePPS
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:54:31.883551+00:00
-- url     : https://prove2.me/theorems/e849d526-ec48-5597-8837-95dd3d699c52
-- title:
--   One-step kernel of the nonce-abort PPS experiment
-- statement:
--   If a compiled reactive step approximates the exact PPS nonce-abort step by at most epsilon, the runner changes the experiment's Boolean acceptance probability by at most the fuel count times epsilon.
-- source:
--   Native finite-tape execution for the reactive PPS experiment in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_13.hex_da.Def_PPSLattice_ReactiveTape
import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice
namespace ReactiveTape

/-- The countdown is the number of still-available adversary activations
at this frame. It is passed explicitly to the compiled one-step kernel. -/
def ppsFrame (count : ℕ) (state input : Str) : Str :=
  BeyondDS.tup [encBin count,state,input]

def observe (cfg : Config) (r : Frame) : Bool ⊕ Str :=
  if r.1 then .inl r.2.1 else .inr (r.2.2.take cfg.2.1.length)

noncomputable def compiledStepLaw (f : Step) (cfg : Config) (frame : Str) : PMF (Bool ⊕ Str) :=
  (AvgPHETH.uniformDist cfg.2.2.length).map (fun coins => observe cfg (f (cfg.1,frame,coins)))

noncomputable def resume (next : Str → PMF Bool) : Bool ⊕ Str → PMF Bool
  | .inl b => PMF.pure b
  | .inr f => next f
abbrev PPSOutcome := Bool ⊕ (Str × Str)

noncomputable def fairStop : PMF PPSOutcome :=
  (PMF.uniformOfFintype Bool).map Sum.inl

/-- The exact nonrecursive PPS transition. A valid set query makes the
terminal activation only when one activation remains after this step. -/
noncomputable def abortStep (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool)
    (remaining : ℕ) (state input : Str) : PMF PPSOutcome :=
  (A.activate lam state input).bind fun r =>
    match decPMove r.2 with
    | .query i mu =>
      if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
        (E.skEnc lam N crs msk i mu).bind fun ct =>
          if reject ct then PMF.pure (.inl false) else PMF.pure (.inr (r.1,ct))
      else PMF.pure (.inr (r.1,[]))
    | .setS S =>
      if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) then
        (E.kgen lam N crs msk S).bind fun sk =>
          match remaining with
          | 0 => fairStop
          | _+1 => (A.activate lam r.1 sk).bind fun r' =>
            match decPMove r'.2 with
            | .guess b => PMF.pure (.inl b)
            | _ => fairStop
      else fairStop
    | .guess _ => fairStop

noncomputable def resumePPS (next : Str → Str → PMF Bool) : PPSOutcome → PMF Bool
  | .inl b => PMF.pure b
  | .inr (state,input) => next state input
def encodeOutcome (remaining : ℕ) : PPSOutcome → Bool ⊕ Str
  | .inl b => .inl b
  | .inr (state,input) => .inr (ppsFrame remaining state input)

end ReactiveTape
end PPSLattice


