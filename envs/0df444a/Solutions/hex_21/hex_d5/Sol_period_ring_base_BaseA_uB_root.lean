-- Prove2me | solution 1 for period_ring_base.BaseA.uB_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:18.65636+00:00
-- url     : https://prove2.me/submissions/576bc2ae-9219-4042-b2b2-5128f1f6a570

import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
import Definitions.hex_47.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_BaseFixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
import Theorems.hex_25.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_exists_teichmuller_rootOfUnity
import Theorems.hex_5b.hex_da.Thm_GroundTheory_PAdicHodge_ACris_norm_eq_one_of_pow_eq_one
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_0f.hex_36.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_pow_eq_one
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_79.hex_b1.Thm_P2M_PositivityTheory_LocInh__CD_uB_4220527536fc
import Theorems.hex_3b.hex_d5.Thm_P2M_period_ring_base_BaseA___cB_e30306a76440
import Theorems.hex_e6.hex_95.Thm_P2M_period_ring_base_BaseA___eq_11b74ff99c89
import Theorems.hex_1f.hex_a0.Thm_P2M_period_ring_base_base___inj_ed6bf1338475
import Theorems.hex_bb.hex_dc.Thm_PositivityTheory_LocInh_GaloisCommutant_oD_apply
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseA
variable {l : ℕ} [Fact l.Prime]
open GroundTheory.PAdicHodge.ACris
namespace period_ring_base.BaseA
theorem _root_.solution {ζ : PadicAlgCl l} {m : ℕ} (hm : 0 < m) (hc : m.Coprime l) (hζ : ζ ^ m = 1)
    (h : ζ ∈ Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l) : PositivityTheory.LocInh.uB l ⟨ζ, h⟩ ∈ Ainf' l := by
  obtain ⟨T, hT, hθT⟩ := exists_teichmuller_rootOfUnity hm hc hζ
  have hζ0 : (ζ : ℂ_[l]) ≠ 0 := by
    intro h0
    have := norm_eq_one_of_pow_eq_one hm (show (ζ : ℂ_[l]) ^ m = 1 by
      rw [PadicComplex.coe_eq, ← map_pow, hζ, map_one])
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hx : iota ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) T) = algClToBdR l ζ := by
    apply eq_of_pow_eq_one_of_theta_eq hm
    · rw [← map_pow, ← map_pow, hT, map_one, map_one]
    · rw [← map_pow, hζ, map_one]
    · rw [thetaAlgHom_apply, thetaField_iota, theta_algebraMap, hθT, thetaAlgHom_algClToBdR]
    · rw [thetaAlgHom_algClToBdR]; exact hζ0
  have e : aB l T = PositivityTheory.LocInh.uB l ⟨ζ, h⟩ := by
    apply base_ι_inj l
    have e1 : ι l (aB l T) = algebraMap (BdRp l) (BdR l)
        (iota ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) T)) := ι_cB l _
    rw [e1, hx, ι_eq, PositivityTheory.LocInh.ιCD_uB, PositivityTheory.LocInh.GaloisCommutant.oD_apply]
  rw [← e]
  exact Subring.subset_closure (Or.inl ⟨T, rfl⟩)
end period_ring_base.BaseA
