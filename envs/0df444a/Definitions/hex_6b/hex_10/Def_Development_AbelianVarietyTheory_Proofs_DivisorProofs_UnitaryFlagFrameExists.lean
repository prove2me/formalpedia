-- Prove2me | Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:53:17.914382+00:00
-- url     : https://prove2.me/theorems/6b107f2d-4ea4-505e-9474-b4c90f567c2f
-- title:
--   Unitary Flag Frame Exists
-- statement:
--   Definitions and structural lemmas for Unitary Flag Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.FlagFrame
variable {n : ℕ}
def stepIdx (i : Fin n) : Fin i ⊕ Unit → Fin n := Sum.elim (Fin.castLE i.2.le) fun _ => i
def stepIncl (i : Fin n) : Matrix (Fin n) (Fin i ⊕ Unit) ℂ :=
  of fun a b => if stepIdx i b = a then 1 else 0
def gsVec (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Fin n → ℂ :=
  stepIncl i *ᵥ (orthLift (stepGram K i) *ᵥ fun _ => 1)
end GlobalTheory.FlagFrame
namespace GlobalTheory.FlagFrame
section Main
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
def gsFrame (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (A : E → Matrix (Fin n) (Fin n) ℂ) (y : E) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a i => (((√(gradedGram (adaptedGram H π A y) i () ()).re)⁻¹ : ℝ) : ℂ) *
    (A y *ᵥ gsVec (adaptedGram H π A y) i) a
end Main
end GlobalTheory.FlagFrame


