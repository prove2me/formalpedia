-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_setLIntegral_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:26.175163+00:00
-- url     : https://prove2.me/submissions/6c2cf7f7-0779-4599-89a1-4b59089a26e9

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_20.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_indicator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) {q : G} (hq : q ∈ Λ) (g : G) :
    ∑' ξ : L, ∫⁻ X in D, E.indicator 1 (u (-X) * (q * u ξ) * g) ∂ν =
      ∫⁻ Z, E.indicator 1 (q * u Z * g) ∂ν := by
  have key : ∀ (X : V) (η : L), u (-X) * (q * u ((h.latticeEquiv hq η : L) : V)) * g =
      q * u (S q (-((η : V) + X))) * g := by
    intro X η
    have e1 : ((h.latticeEquiv hq η : L) : V) = S q (-(η : V)) := rfl
    have e2 : S q (-((η : V) + X)) = S q (-X) + S q (-(η : V)) := by
      rw [neg_add, (S q).map_add, add_comm]
    rw [e1, e2, h.map_add, ← h.conj q hq (-X)]
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [← (h.latticeEquiv hq).tsum_eq]
  simp_rw [key]
  have hmp : MeasurePreserving (fun W : V => S q (-W)) ν ν :=
    (h.measurePreserving q hq).comp (Measure.measurePreserving_neg ν)
  rw [← hmp.lintegral_comp (h.measurable_indicator q g),
    h.isAddFundamentalDomain.lintegral_eq_tsum'' (fun W => E.indicator 1 (q * u (S q (-W)) * g))]
  refine tsum_congr fun η => setLIntegral_congr_fun h.measurableSet_D (fun X _ => ?_)
  rw [AddSubgroup.vadd_def, vadd_eq_add]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
