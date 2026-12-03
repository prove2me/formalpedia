-- Prove2me | Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T22:55:32.347813+00:00
-- url     : https://prove2.me/theorems/4243f1e4-f802-54a7-b55d-2ea40cb75877
-- title:
--   Finite Twists Degree Form Of First
-- statement:
--   Definitions and structural lemmas for Finite Twists Degree Form Of First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
namespace SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
def lineB {D : AddBlockData P} (G : ChartForms D) (Γ : GenSystem P) (N : HermLine n)
    (hN : N.deg = D.deg) (H : HermLine D.dims) (hH : H.deg = AddBlockData.eNew)
    (hmet : ∀ w, BlockNonzero w → H.metric w = hPlus G Γ N w) : HermLine D.dims where
  deg := D.degB
  metric := hB G Γ N
  metric_pos w hw := by
    show 0 < hPlus G Γ N w / N.metric (AddBlockData.basePart₂ w)
    rw [← hmet w hw]
    exact div_pos (H.metric_pos w hw) (N.metric_pos _ fun k ↦ hw (some k))
  metric_smul c w hc hw := by
    have hw' : BlockNonzero (fun o i ↦ c o * w o i : Cone D.dims ℂ) := fun o h ↦
      hw o (funext fun i ↦ by simpa [hc o] using congrFun h i)
    show hPlus G Γ N (fun o i ↦ c o * w o i) / N.metric (AddBlockData.basePart₂ (fun o i ↦ c o * w o i)) =
      (∏ o, ‖c o‖ ^ D.degB o) * (hPlus G Γ N w / N.metric (AddBlockData.basePart₂ w))
    have hNs : N.metric (AddBlockData.basePart₂ (fun o i ↦ c o * w o i : Cone D.dims ℂ)) =
        (∏ k, ‖c (some k)‖ ^ N.deg k) * N.metric (AddBlockData.basePart₂ w) :=
      N.metric_smul (fun k ↦ c (some k)) (AddBlockData.basePart₂ w) (fun k ↦ hc _) (fun k ↦ hw _)
    have hNp : 0 < N.metric (AddBlockData.basePart₂ w) := N.metric_pos _ fun k ↦ hw (some k)
    have hp : 0 < ∏ k, ‖c (some k)‖ ^ D.deg k :=
      Finset.prod_pos fun k _ ↦ zpow_pos (norm_pos_iff.2 (hc _)) _
    rw [← hmet _ hw', ← hmet _ hw, H.metric_smul c w hc hw, hH, hNs, hN, Fintype.prod_option,
      Fintype.prod_option]
    simp only [AddBlockData.eNew, AddBlockData.degB, Option.elim, zpow_one, zpow_zero,
      Finset.prod_const_one, mul_one, zpow_neg, Finset.prod_inv_distrib]
    field_simp
  metric_smooth := by
    have hold : ContDiff ℝ ∞ (fun w : Cone D.dims ℂ ↦ (AddBlockData.basePart₂ w : Cone n ℂ)) :=
      contDiff_pi.2 fun k ↦ contDiff_pi.1 contDiff_id (some k)
    have h1 : ContDiffOn ℝ ∞ (fun w ↦ H.metric w / N.metric (AddBlockData.basePart₂ w))
        {w : Cone D.dims ℂ | BlockNonzero w} :=
      H.metric_smooth.div (N.metric_smooth.comp hold.contDiffOn fun w hw k ↦ hw (some k))
        fun w hw ↦ (N.metric_pos _ fun k ↦ hw (some k)).ne'
    refine h1.congr fun w hw ↦ ?_
    show hPlus G Γ N w / N.metric (AddBlockData.basePart₂ w) = _
    rw [hmet w hw]
end SectionNorm
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


