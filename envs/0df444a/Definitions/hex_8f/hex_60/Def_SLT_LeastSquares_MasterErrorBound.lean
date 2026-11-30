-- Prove2me | Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
-- name    : SLT_LeastSquares_MasterErrorBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:57:58.785833+00:00
-- url     : https://prove2.me/theorems/8f608248-8322-55ec-be7c-1a7db3902a92
-- title:
--   Master Error Bound
-- statement:
--   Definitions and structural lemmas for Master Error Bound, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
namespace LeastSquares
variable {n : ℕ} {X : Type*}
def empiricalSphere (n : ℕ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {g ∈ H | empiricalNorm n (fun i => g (x i)) = u}
def empiricalOuterRegion (n : ℕ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {g ∈ H | u ≤ empiricalNorm n (fun i => g (x i))}
noncomputable def Z_supremum (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X)
    (w : Fin n → ℝ) : ℝ :=
  ⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w i * g (x i)|
def badEvent (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) : Set (Fin n → ℝ) :=
  {w | ∃ g ∈ empiricalOuterRegion n H u x,
    |σ / n * ∑ i, w i * g (x i)| ≥ 2 * empiricalNorm n (fun i => g (x i)) * u}
def goodEvent (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (t δ_star : ℝ) (x : Fin n → X) :
    Set (Fin n → ℝ) :=
  (badEvent n σ H (Real.sqrt (t * δ_star)) x)ᶜ
end LeastSquares


