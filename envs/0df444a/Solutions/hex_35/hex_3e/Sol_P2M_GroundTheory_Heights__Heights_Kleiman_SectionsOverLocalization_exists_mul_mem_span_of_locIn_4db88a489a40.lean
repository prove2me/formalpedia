-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:09.893193+00:00
-- url     : https://prove2.me/submissions/d6b42939-fdc0-4fee-b601-a90f1829d244

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
import Theorems.hex_82.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] {n : ℕ}
    (ζ η : Fin n → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) :
    ∃ b : A, b ∉ p ∧ (b : Ω) * ∑ j, ζ j * η j ∈ Submodule.span A (Set.range η) := by
  obtain ⟨b, hb, hbζ⟩ := exists_common_denom_locIn A p ζ hζ
  refine ⟨b, hb, ?_⟩
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have key : (b : Ω) * (ζ j * η j) = (⟨_, hbζ j⟩ : A) • η j := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    ring
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
