-- Prove2me | Definitions.hex_75.hex_0b.Def_PPSLattice_Hybrid56PPTAdapter
-- name    : PPSLattice_Hybrid56PPTAdapter
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T00:51:44.013708+00:00
-- url     : https://prove2.me/theorems/750b26a6-a43d-5ff1-85f7-ab58530666af
-- title:
--   Adaptive polynomial-time LWE distinguisher adapter
-- statement:
--   The adaptive LWE distinguisher saves the original adversary's first state and message, supplies a valid sample-count request, and calls an explicit second-stage response on the raw LWE challenge.
-- source:
--   Constructive finite-tape realization of the adaptive PPS query loop in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
import Definitions.hex_d2.hex_9f.Def_PPSLattice_Hybrid56LWEReduction
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid

set_option autoImplicit false
set_option maxHeartbeats 3000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice

/-- Number of columns needed to supply both syndrome blocks. A null
recipient count is reserved for rejecting first moves. -/
def hybrid56Samples (P : Params) (lam N : ℕ) : ℕ :=
  if 1 ≤ N then Nat.clog 2 N * P.m lam N + lam else 0
/-- The second-round adapter receives a unary security clock, saved original
adversary state, saved first move, encoded LWE challenge, and fresh tape. -/
abbrev Hybrid56Reply := (Str × Str × Str × Str × Str) → Bool

def stage56State (r : Str × Str) : Str := BeyondDS.tup [r.1,r.2]

def stage56Choice (r : Str × Str) : ℕ :=
  max 1 (decBin ((BeyondDS.untup r.2).getD 0 []))

def stage56ChoiceWord (r : Str × Str) : Str := BeyondDS.tup [encBin (stage56Choice r)]
/-- The first message embeds the original game's chosen population. The
second message decodes the saved state and responds to the LWE challenge. -/
def hybrid56AdapterStep (A : RestrictedDec.Adversary) (response : Hybrid56Reply) (input : Str) : Str :=
  let fs := BeyondDS.untup input
  let clock := (fs.getD 0 []).drop 1
  let st := fs.getD 1 []
  let y := fs.getD 2 []
  let tape := fs.getD 3 []
  if y.isEmpty then
    let r := reactiveStep A clock.length [] (BeyondDS.tup []) tape
    BeyondDS.tup [stage56State r,stage56ChoiceWord r]
  else
    let args := BeyondDS.untup st
    BeyondDS.tup [[],[response (clock,args.getD 0 [],args.getD 1 [],y,tape)]]
/-- The fixed polynomial budget covers both capped first-round reply fields,
as well as a supplied second-stage sampler budget. -/
noncomputable def hybrid56Adapter (A : RestrictedDec.Adversary) (reply : Hybrid56Reply)
    (replyBudget : ℕ[X]) : RestrictedDec.Adversary :=
  ⟨hybrid56AdapterStep A reply,4*A.p+5+replyBudget⟩
/-- The serialized observation consumed by the mission's LWE distinguisher. -/
def lwe56Wire {n m : ℕ} (q : ℕ) (p : Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) : Str :=
  BeyondDS.tup [encMat q p.1,encVec q p.2]
abbrev Hybrid56Input (P : Params) (lam : ℕ) (r : Str × Str) :=
  LWESamplePair (P.q lam (stage56Choice r)) (P.n lam (stage56Choice r))
    (Nat.clog 2 (stage56Choice r)*P.m lam (stage56Choice r)+lam)

/-- Ideal responder after the adapter has chosen a positive population and
has been given the corresponding LWE matrix and syndrome. -/
noncomputable def hybrid56IdealReply (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (r : Str × Str) (ab : Hybrid56Input P lam r) : PMF Bool :=
  let args := BeyondDS.untup r.2
  let oldN := decBin (args.getD 0 [])
  let N := stage56Choice r
  let i := decBin (args.getD 1 [])
  let muA := args.getD 2 []
  if i ∈ Finset.Icc 1 oldN ∧ (payload = true → muA.length = lam) then
    (AvgPHETH.uniformDist lam).bind fun nonce =>
      let w := liftHybrid56Challenge P payload lam N i (lweSplit _ _ _ _ ab)
      hybrid56AfterCRS P K sC H F G payload A lam N i r.1 nonce w.1
        (ppsLWEProjectionRaw P H payload lam N i w.1 muA w.2)
  else PMF.uniformOfFintype Bool

end PPSLattice


