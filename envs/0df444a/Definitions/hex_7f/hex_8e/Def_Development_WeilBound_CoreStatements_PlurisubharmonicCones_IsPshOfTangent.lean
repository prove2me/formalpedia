-- Prove2me | Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:59:43.743281+00:00
-- url     : https://prove2.me/theorems/7f8e8a45-e609-4fc6-80c9-7950be71c8fb
-- title:
--   Is Psh Of Tangent
-- statement:
--   Definitions and structural lemmas for Is Psh Of Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
namespace LevelTowerAlt.Sg
section MS
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {X : Type} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {U : Set X} {l m p : Type}
def MS (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {X : Type} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (U : Set X) {l m : Type} (A : X → Matrix l m ℂ) : Prop :=
  ∀ i j, ContDiffOn 𝕜 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => A t i j) U
theorem MS.mul [Fintype m] {A : X → Matrix l m ℂ} {B : X → Matrix m p ℂ} (hA : MS 𝕜 U A) (hB : MS 𝕜 U B) :
    MS 𝕜 U (fun t => A t * B t) := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)
theorem MS.det [Fintype m] [DecidableEq m] {A : X → Matrix m m ℂ} (hA : MS 𝕜 U A) :
    ContDiffOn 𝕜 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (A t).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA _ _)
end MS
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
def lft (P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  (fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (0 : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ) *
    ((fromCols P Pᴴᵀ)⁻¹ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
variable {P : (Fin n → ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
end LevelTowerAlt.Sg


