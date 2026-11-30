-- Prove2me | Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:53:36.027152+00:00
-- url     : https://prove2.me/theorems/c3250369-e6ee-500b-bbf2-2bbe4fafe698
-- title:
--   Levi Stability Real
-- statement:
--   Definitions and structural lemmas for Levi Stability Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.LevBd
section Abs
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
def adA (A C : Bool → ι → ι → R) (r : Bool) (p q : ι) : R :=
  ∑ t, ∑ b, C (xor r t) p b * A t q b - ∑ t, ∑ a, C (xor r t) a q * A t a p
def Wf (A C : Bool → ι → ι → R) (s : Bool) (a b : ι) : R :=
  ∑ t, ∑ c, C (xor s t) a c * A t b c
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}
variable {D : R}
end Abs
section Conc
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
abbrev Sx (lev : Fin n → ℕ) (a b : Fin n) : Prop := a < b ∧ lev a < lev b
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def aE (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  if h : Sx lev a b then annL (s, ⟨(a, b), h.1⟩) else 0
def cE (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  if h : Sx lev a b then creL (s, ⟨(a, b), h.1⟩) else 0
def xE (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) (a b : Fin n) : Module.End ℂ V :=
  if s then pA E1 E2 a b else kA E1 E2 a b
def lE (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  liftL n (xE E1 E2 s a b)
end Conc
end GlobalTheory.CompanionTheory.LevBd


