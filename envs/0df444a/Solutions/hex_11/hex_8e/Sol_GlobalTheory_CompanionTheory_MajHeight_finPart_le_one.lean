-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajHeight.finPart_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:44.75861+00:00
-- url     : https://prove2.me/submissions/afeb5efa-f4d2-4043-8345-4ced9cdee4d2

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
import Theorems.hex_6f.hex_3f.Thm_GlobalTheory_CompanionTheory_MajHeight_norm_intCast_le_one
import Theorems.hex_6c.hex_9b.Thm_GroundTheory_Automorphic_Reduction_finComp_ratVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeight
namespace GlobalTheory.CompanionTheory.MajHeight
theorem _root_.solution (y : Fin 3 → ℚ) (hy : ∀ i, ∃ k : ℤ, y i = k) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), ‖Reduction.finComp v (Reduction.ratVec y)‖ ≤ 1 := by
  have := finprod_induction (f := fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ‖Reduction.finComp v (Reduction.ratVec y)‖) (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    ⟨zero_le_one, le_rfl⟩
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
    (fun v => ⟨norm_nonneg _, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      obtain ⟨k, hk⟩ := hy i
      have h := norm_intCast_le_one v k
      rw [Reduction.finComp_ratVec] at h
      rw [Reduction.finComp_ratVec, hk]
      exact h⟩)
  exact this.2
end GlobalTheory.CompanionTheory.MajHeight
