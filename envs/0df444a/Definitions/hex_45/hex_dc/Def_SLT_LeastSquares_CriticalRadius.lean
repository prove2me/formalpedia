-- Prove2me | Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
-- name    : SLT_LeastSquares_CriticalRadius
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:45:57.317546+00:00
-- url     : https://prove2.me/theorems/45dcaf16-2608-5590-a845-ced492c6aca9
-- title:
--   Critical Radius
-- statement:
--   Definitions and structural lemmas for Critical Radius, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
namespace LeastSquares
variable {n : ℕ} {X : Type*}
def CriticalInequalitySet (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Set ℝ :=
  {δ | 0 < δ ∧ satisfiesCriticalInequality n σ δ H x}
noncomputable def criticalRadius (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : ℝ :=
  sInf (CriticalInequalitySet n σ H x)
structure CriticalRadiusExists (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Prop where
  nonempty : (CriticalInequalitySet n σ H x).Nonempty
  pos : 0 < criticalRadius n σ H x
  satisfies_CI : satisfiesCriticalInequality n σ (criticalRadius n σ H x) H x
end LeastSquares


