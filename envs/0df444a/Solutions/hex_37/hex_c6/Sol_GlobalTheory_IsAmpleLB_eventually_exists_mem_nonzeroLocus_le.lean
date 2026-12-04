-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.eventually_exists_mem_nonzeroLocus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:39:19.200816+00:00
-- url     : https://prove2.me/submissions/6266e93f-10de-43c3-ac3b-9e9501e77948

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_9a.hex_01.Thm_GlobalTheory_IsAmpleLB_eventually_isGloballyGenerated_twistZ
import Theorems.hex_90.hex_38.Thm_GlobalTheory_QCoh_notMem_support_of_mem_basicOpen
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_9a.hex_58.Thm_P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_one_a89f5a688235
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (hM : M.IsLB) {x : X}
    {U : X.Opens} (hx : x ∈ U) : ∀ᶠ n : ℤ in atTop, ∀ (N : LB X) (hN : N.IsLB),
      cls N hN = cls M hM + n • cls L h.isLB → ∃ t : N.Sec, x ∈ nonzeroLocus t ∧ nonzeroLocus t ≤ U := by
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  have hI : ∀ y, y ∉ I.support ↔ y ∈ U := fun y => by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact not_not
  have := isFiniteQC_twist (F := idealModule I) hM
  refine (h.eventually_isGloballyGenerated_twistZ (twist (idealModule I) M)).mono
    fun n hg N hN e => ?_
  obtain ⟨e⟩ := nonempty_twist_twist_iso_of_cls_eq (idealModule I) hM (isLB_lbZPow h.isLB n) hN
    (by rw [e, cls_lbZPow h.isLB])
  obtain ⟨m, a, ha⟩ := isGloballyGenerated_iff_spanStalks.1 (hg.of_epi e.hom)
  obtain ⟨t, ht⟩ := exists_idealModuleι_app_eq_one I fun y => (hI y).2
  obtain ⟨i, hi⟩ := exists_mem_nonzeroLocus_secOfTwist hN _ ha hx t ht
  refine ⟨_, hi, iSup_le fun c y hy => (hI y).1 ?_⟩
  rw [secOfTwist_f] at hy
  exact notMem_support_of_mem_basicOpen I _ ((X.basicOpen_res _ (homOfLE _).op).le hy).2
end IsAmpleLB
end GlobalTheory
