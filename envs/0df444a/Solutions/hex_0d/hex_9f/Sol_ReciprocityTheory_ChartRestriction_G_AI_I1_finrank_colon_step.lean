-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.finrank_colon_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:54.311689+00:00
-- url     : https://prove2.me/submissions/e1ad785a-9dfe-4956-a1c1-66fcd6af081e

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_4f.hex_13.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AI_I1_sup_span_inf_eq__af470d6d669c
import Theorems.hex_2e.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inf_map_mul_colon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : Ideal (MRingOver F ι)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) {g : MRingOver F ι}
    {δ : K → ℕ} (hg : g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ) (hg0 : g ≠ 0) {d : K → ℕ}
    (hd : δ ≤ d) :
    Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓
        (I ⊔ Ideal.span {g}).restrictScalars F) +
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ) ⊓
        (I.colon {g}).restrictScalars F) =
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓ I.restrictScalars F) +
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ)) := by
  have hB : (weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ)).map (LinearMap.mulLeft F g) ≤
      weightedHomogeneousSubmodule F (mw (ι := ι)) d := by
    rintro y ⟨z, hz, rfl⟩
    rw [LinearMap.mulLeft_apply]
    have := SetLike.GradedMul.mul_mem hg hz
    rwa [add_tsub_cancel_of_le hd] at this
  have hinj : Function.Injective (LinearMap.mulLeft F g) := by
    intro a b hab
    simp only [LinearMap.mulLeft_apply] at hab
    exact mul_left_cancel₀ hg0 hab
  have hmap : ∀ S : Submodule F (MRingOver F ι),
      Module.finrank F ↥(S.map (LinearMap.mulLeft F g)) = Module.finrank F ↥S := fun S =>
    (Submodule.equivMapOfInjective _ hinj S).finrank_eq.symm
  haveI hfd : ∀ e, FiniteDimensional F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) e) :=
    fun e => inferInstance
  haveI : FiniteDimensional F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓ I.restrictScalars F) :=
    Submodule.finiteDimensional_of_le inf_le_left
  haveI : FiniteDimensional F
      ↥((weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ)).map (LinearMap.mulLeft F g)) :=
    Submodule.finiteDimensional_of_le hB
  rw [sup_span_inf_eq' hI hg hd,
    ← hmap (weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ) ⊓ (I.colon {g}).restrictScalars F),
    ← inf_map_mul_colon I g _ _ hB, ← hmap (weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ))]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _
end ReciprocityTheory.ChartRestriction.G.AI.I1
