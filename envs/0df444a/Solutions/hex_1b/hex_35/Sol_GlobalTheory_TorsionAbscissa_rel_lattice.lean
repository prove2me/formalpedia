-- Prove2me | solution 1 for GlobalTheory.TorsionAbscissa.rel_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:09:14.77425+00:00
-- url     : https://prove2.me/submissions/0f479719-b832-472c-811e-125c68619d3b

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_2f.hex_cd.Thm_GlobalTheory_TorsionAbscissa_rel_of_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_07.Thm_GlobalTheory_TorsionIntegral_dbl
import Theorems.hex_65.hex_df.Thm_GlobalTheory_TorsionIntegral_sum_prod
import Theorems.hex_79.hex_b2.Thm_GlobalTheory_derivWeierstrassP_eq_zero_iff
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_weierstrassP_eq_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa
namespace GlobalTheory.TorsionAbscissa
theorem _root_.solution (L : PeriodPair) (z : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    Rel (⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩ : WeierstrassCurve ℂ) (hX L z) (hZ L z) (hX L w) (hZ L w)
      (hX L (z + w)) (hZ L (z + w)) (hX L (z - w)) (hZ L (z - w)) := by
  by_cases hz : z ∈ L.lattice
  · have a : z + w ∉ L.lattice := fun h => hw (by simpa using sub_mem h hz)
    have b : z - w ∉ L.lattice := fun h => hw (by simpa using sub_mem hz h)
    have c : L.weierstrassP (z + w) = L.weierstrassP w :=
      (GlobalTheory.weierstrassP_eq_iff L a hw).2 (Or.inl (by simpa using hz))
    have d : L.weierstrassP (z - w) = L.weierstrassP w :=
      (GlobalTheory.weierstrassP_eq_iff L b hw).2 (Or.inr (by simpa using hz))
    refine rel_of_smul 1 ?_ ?_ ?_ <;> simp only [hX, hZ, hz, hw, a, b, c, d, prodF, sumF, if_true, if_false] <;>
      ring
  by_cases hm : z - w ∈ L.lattice
  · have e := (GlobalTheory.weierstrassP_eq_iff L hz hw).2 (Or.inl hm)
    by_cases hp : z + w ∈ L.lattice
    · have hww : w + w ∈ L.lattice := by
        have := sub_mem hp hm
        rwa [show z + w - (z - w) = w + w by ring] at this
      have hy := (GlobalTheory.derivWeierstrassP_eq_zero_iff L hw).2 hww
      have hsq := L.derivWeierstrassP_sq w hw
      rw [hy] at hsq
      refine rel_of_smul (prodF (⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩ : WeierstrassCurve ℂ)
        (hX L z) (hZ L z) (hX L w) (hZ L w)) ?_ ?_ ?_ <;>
        simp only [hX, hZ, hz, hw, hm, hp, e, prodF, sumF, if_true, if_false, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      · ring
      · linear_combination -hsq
      · ring
    · have hww : w + w ∉ L.lattice := fun h => hp (by
        have := add_mem hm h
        rwa [show z - w + (w + w) = z + w by ring] at this)
      have c : L.weierstrassP (z + w) = L.weierstrassP (w + w) :=
        (GlobalTheory.weierstrassP_eq_iff L hp hww).2 (Or.inl (by simpa using hm))
      have hd := GlobalTheory.TorsionIntegral.dbl L hw hww
      refine rel_of_smul (4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) ?_ ?_ ?_ <;>
        simp only [hX, hZ, hz, hw, hm, hp, e, c, prodF, sumF, if_true, if_false, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      · linear_combination -hd
      · ring
      · ring
  by_cases hp : z + w ∈ L.lattice
  · have e := (GlobalTheory.weierstrassP_eq_iff L hz hw).2 (Or.inr hp)
    have hww : w + w ∉ L.lattice := fun h => hm (by
      have := sub_mem hp h
      rwa [show z + w - (w + w) = z - w by ring] at this)
    have c : L.weierstrassP (z - w) = L.weierstrassP (w + w) :=
      (GlobalTheory.weierstrassP_eq_iff L hm hww).2 (Or.inr (by
        rwa [show z - w + (w + w) = z + w by ring]))
    have hd := GlobalTheory.TorsionIntegral.dbl L hw hww
    refine rel_of_smul (4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) ?_ ?_ ?_ <;>
      simp only [hX, hZ, hz, hw, hm, hp, e, c, prodF, sumF, if_true, if_false, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    · linear_combination -hd
    · ring
    · ring
  · have hne : L.weierstrassP z ≠ L.weierstrassP w := fun h =>
      ((GlobalTheory.weierstrassP_eq_iff L hz hw).1 h).elim hm hp
    obtain ⟨hs, hq⟩ := GlobalTheory.TorsionIntegral.sum_prod L hz hw hne
    refine rel_of_smul ((L.weierstrassP z - L.weierstrassP w) ^ 2) ?_ ?_ ?_ <;>
      simp only [hX, hZ, hz, hw, hm, hp, prodF, sumF, if_true, if_false, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    · linear_combination -hq
    · linear_combination -hs
    · ring
end GlobalTheory.TorsionAbscissa
