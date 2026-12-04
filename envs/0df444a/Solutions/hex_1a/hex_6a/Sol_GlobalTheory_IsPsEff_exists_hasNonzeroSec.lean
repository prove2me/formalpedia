-- Prove2me | solution 1 for GlobalTheory.IsPsEff.exists_hasNonzeroSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:00:50.42918+00:00
-- url     : https://prove2.me/submissions/1c79a897-a4de-4ac6-bdea-31a42a31a5dd

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_IsAmpleLB_exists_hasNonzeroSec
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {X : Scheme.{0}} {H L M N A B : LB X}
variable [IsIntegral X]
namespace GlobalTheory
namespace IsPsEff
theorem _root_.solution [IsLocallyNoetherian X] (h : IsPsEff N) (hA : IsAmpleLB A)
    {m : ℕ} (hm : 1 ≤ m) : ∃ r, 1 ≤ r ∧ HasNonzeroSec (lbPow (_root_.GlobalTheory.CechPic.tens (lbPow N m) A) r) := by
  obtain ⟨B, hB, hs⟩ := h.2
  obtain ⟨q, hq, hq'⟩ := hA.exists_hasNonzeroSec (isLB_dual hB.isLB)
  obtain ⟨r, hr, hr'⟩ := hs (q * m) (Nat.mul_pos hq hm)
  have hP := isLB_tens (isLB_dual hB.isLB) (isLB_lbPow hA.isLB q)
  refine ⟨r * q, Nat.mul_pos hr hq, hr'.of_cls_eq_add
    ((hq' _ hP (by rw [cls_tens _ (isLB_lbPow hA.isLB q), cls_lbPow hA.isLB])).pow hP r)
    (isLB_lbPow (isLB_tens (isLB_lbPow h.1 m) hA.isLB) _)
    (isLB_lbPow (isLB_tens (isLB_lbPow h.1 _) hB.isLB) _) (isLB_lbPow hP r) ?_⟩
  rw [cls_lbPow_tens_lbPow h.1 hA.isLB, cls_lbPow_tens_lbPow h.1 hB.isLB, cls_lbPow hP,
    cls_tens (isLB_dual hB.isLB) (isLB_lbPow hA.isLB q), cls_dual hB.isLB, cls_lbPow hA.isLB]
  module
end IsPsEff
end GlobalTheory
