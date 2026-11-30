-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_span_secOver_eq_f5065fdfbb8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:16:17.010139+00:00
-- url     : https://prove2.me/submissions/79e38438-7017-425e-98d9-fc6a6c64d59a

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Theorems.hex_80.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d
import Theorems.hex_05.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace PowRealises
theorem _root_.solution (y : (Σ k, ι k) → Ω) (n : K → ℤ) (hg : IndefiniteRowSideFullHecke.Kleiman2.IsGenerated F y n)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    Submodule.span (chartRingOver F y c) (secOver F y n : Set Ω) =
      Submodule.span (chartRingOver F y c) {(∏ k, y ⟨k, c k⟩ ^ (-n k))⁻¹} := by
  have hu : (∏ k, y ⟨k, c k⟩ ^ (-n k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
  apply le_antisymm
  · rw [Submodule.span_le]
    intro t ht
    exact (PowRealises.mem_span_inv_iff _ hu).mpr ((PowRealises.mem_secOver y n t).mp ht c hc)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    obtain ⟨m, s, hs, hgen⟩ := hg
    obtain ⟨u, hu', hsum⟩ := hgen c hc
    have key : (∏ k, y ⟨k, c k⟩ ^ (-n k))⁻¹ =
        ∑ j, (⟨u j, hu' j⟩ : chartRingOver F y c) • s j := by
      rw [← one_mul (_⁻¹), ← hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, mul_inv_cancel_right₀ hu]
    rw [key]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hs j))
end PowRealises
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
