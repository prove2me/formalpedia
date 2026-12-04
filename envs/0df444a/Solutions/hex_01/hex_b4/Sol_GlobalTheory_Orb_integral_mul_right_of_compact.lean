-- Prove2me | solution 1 for GlobalTheory.Orb.integral_mul_right_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:51.697438+00:00
-- url     : https://prove2.me/submissions/1dd248d7-496f-41e8-b75b-57cd5701320e

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_a6.hex_32.Thm_GlobalTheory_Orb_integral_eq_subgroup
import Theorems.hex_a6.hex_5e.Thm_GlobalTheory_isMulRightInvariant_of_compactSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
namespace GlobalTheory.Orb
theorem _root_.solution (h0 : ∀ g ∉ K, F g = 0) (k : K) : ∫ g, F (g * k) ∂μ = ∫ g, F g ∂μ := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hc
  haveI : (μ.comap K.subtype).IsHaarMeasure := .comap (mH := inferInstance) μ ho.isOpenEmbedding_subtypeVal
  haveI := GlobalTheory.isMulRightInvariant_of_compactSpace (μ.comap K.subtype)
  rw [integral_eq_subgroup μ ho h0,
    integral_eq_subgroup μ ho fun g hg => h0 _ (by rwa [K.mul_mem_cancel_right k.2])]
  exact integral_mul_right_eq_self (fun x : K => F x) k
end GlobalTheory.Orb
