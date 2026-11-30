-- Prove2me | solution 1 for GlobalTheory.ThFr.canFn_translate_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:29.082273+00:00
-- url     : https://prove2.me/submissions/0a7e32b4-f820-4650-b556-8604383e87b7

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_13.hex_04.Thm_GlobalTheory_ThFr_IsSamePt_perCx_eq
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_ThFr_hermForm_Hm_indep
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_ThFr_canFn_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {κ : ℂ} {a b a' b' : Fin g → ℝ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
namespace GlobalTheory.ThFr
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) {μ : ℂ}
    (h : ∀ z, canFn X bas' idx a' b' x z = μ * canFn X bas idx a b x z)
    {u u' : Fin g ⊕ Fin g → ℝ} (hu : IsSamePt X bas bas' u u') (z : Fin g → ℂ) :
    canFn X bas' idx (a' + u' ∘ Sum.inr) (b' + u' ∘ Sum.inl) x z =
      translConst b (u ∘ Sum.inr) (u ∘ Sum.inl) / translConst b' (u' ∘ Sum.inr) (u' ∘ Sum.inl) * μ *
        canFn X bas idx (a + u ∘ Sum.inr) (b + u ∘ Sum.inl) x z := by
  have hy : perCx X bas idx x (fun s => (u s : ℂ)) = perCx X bas' idx x (fun s => (u' s : ℂ)) :=
    hu.perCx_eq idx x
  have e1 := canFn_translate idx hs hx a b u rfl z
  have e2 := canFn_translate idx hs' hx a' b' u' hy z
  rw [hermForm_Hm_indep idx hs hs' hx, hermForm_Hm_indep idx hs hs' hx, h] at e2
  have ht : translConst b' (u' ∘ Sum.inr) (u' ∘ Sum.inl) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination μ * e1 - e2
end GlobalTheory.ThFr
