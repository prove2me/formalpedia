-- Prove2me | solution 1 for GlobalTheory.HWL.InvCont.letter_formal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:26.801103+00:00
-- url     : https://prove2.me/submissions/cabaa44b-d0aa-4996-81b1-663f958a451d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_c2.hex_86.Thm_GlobalTheory_HWL_InvCont_invariant_of_comm
import Theorems.hex_c9.hex_01.Thm_GlobalTheory_HWL_InvCont_frob_relation
import Theorems.hex_16.hex_0c.Thm_GlobalTheory_HWL_InvCont_map_act
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_76.hex_96.Thm_GlobalTheory_HWL_InvCont_const_act
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_Cyc_XX_QQ_properties
import Theorems.hex_dc.hex_7a.Thm_P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {O L : Type} [CommRing O] [Field L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [Algebra O L]
  [IsScalarTower ℤ_[l] O L]
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (s r n m m' : ℕ) (hs : 1 ≤ s) (hl : (l : L) ≠ 0) {I : Type} (c : I → ℤ_[l])
    (i₀ : I) (G : I → ZMod n → Matrix (Fin r) (Fin r) (PowerSeries O))
    (Pm Pm' : ZMod n → Matrix (Fin r) (Fin r) (PowerSeries O))
    (hG0 : ∀ g k, (G g k).map constantCoeff = 1)
    (hc : ∀ g k, G i₀ k * (G g k).map (act l _ (c i₀)) = G g k * (G i₀ k).map (act l _ (c g)))
    (hP : ∀ k, Pm k * Pm' k = QQ l O s ^ m' • (1 : Matrix (Fin r) (Fin r) (PowerSeries O)))
    (hGP : ∀ k, act l _ (c i₀) (QQ l O s) ^ m • (Pm k * (G i₀ (k - 1)).map (phi l _)) =
      QQ l O s ^ m • (G i₀ k * (Pm k).map (act l _ (c i₀))))
    (U V : ZMod n → Matrix (Fin r) (Fin r) (PowerSeries L)) (hUV : ∀ k, U k * V k = 1)
    (hU0 : ∀ k, (U k).map constantCoeff = 1)
    (hGU : ∀ k, (G i₀ k).map (PowerSeries.map (algebraMap O L)) * (U k).map (act l L (c i₀)) = U k)
    (hU : ∀ k (b : Fin r → PowerSeries L), ((G i₀ k).map (PowerSeries.map (algebraMap O L))).mulVec
      (fun i => act l L (c i₀) (b i)) = b → b = (U k).mulVec fun i => C (constantCoeff (b i))) :
    (∀ g k, (G g k).map (PowerSeries.map (algebraMap O L)) * (U k).map (act l _ (c g)) = U k) ∧
      ∃ A B : ZMod n → Matrix (Fin r) (Fin r) L, (∀ k,
        (Pm k).map (PowerSeries.map (algebraMap O L)) * (U (k - 1)).map (phi l _) =
          QQ l L s ^ m • (U k * (A k).map C)) ∧
        (∀ k, QQ l L s ^ (m + m') • U k = (QQ l O s ^ m' • Pm k).map (PowerSeries.map (algebraMap O L)) *
          (U (k - 1)).map (phi l L) * (B k).map C) ∧
        ∀ k, QQ l L s ^ (m + m') • (V k).transpose =
          (QQ l O s ^ (m + m) • (Pm' k).transpose).map (PowerSeries.map (algebraMap O L)) *
          (V (k - 1)).transpose.map (phi l L) * (A k).transpose.map C := by
  set ι : PowerSeries O →+* PowerSeries L := PowerSeries.map (algebraMap O L) with hι
  have hact : ∀ (x : ℤ_[l]) (M : Matrix (Fin r) (Fin r) (PowerSeries O)),
      (M.map (act l _ x)).map ι = (M.map ι).map (act l _ x) := fun x M => by
    ext1 i j; exact map_act x _
  have hsm : ∀ (a : PowerSeries O) (M : Matrix (Fin r) (Fin r) (PowerSeries O)),
      (a • M).map ι = ι a • M.map ι := fun a M => by
    ext1 i j; simp
  have hQ : IsUnit (QQ l L s) := by
    rw [isUnit_iff_constantCoeff, (XX_QQ_properties l _ s hs).2.2.1]
    exact hl.isUnit
  choose A B hA hB hV using fun k => frob_relation (act l _ (c i₀)) (phi l _) _ _ (U k) (U (k - 1)) (V k)
    (V (k - 1)) ((Pm k).map ι) ((Pm' k).map ι) (QQ l L s) m m' (hU k) (hUV k) (hUV (k - 1)) (hGU (k - 1)) hQ
    (fun a => act_comm' l _ _ _ a)
    (by rw [← Matrix.map_mul, hP, hsm, map_pow, map_QQ, Matrix.map_one _ (map_zero _) (map_one _)])
    (by
      have h := congrArg (fun M => M.map ι) (hGP k)
      simp only [hsm, Matrix.map_mul, map_pow] at h
      rw [map_act, map_QQ, phi, hact, hact] at h
      exact h)
  refine ⟨fun g k => ?_, A, B, hA, fun k => by rw [hB k, hsm, map_pow, map_QQ],
    fun k => by rw [hV k, hsm, map_pow, map_QQ, Matrix.transpose_map (M := Pm' k)]⟩
  refine invariant_of_comm (act l _ (c i₀)) (act l _ (c g)) _ _ _ (hU k) (hU0 k) (hGU k) ?_ (const_act _)
    (fun a => act_comm' l _ _ _ a) ?_
  · ext i j
    have : constantCoeff (G g k i j) = (1 : Matrix (Fin r) (Fin r) O) i j := by rw [← hG0 g k]; rfl
    rw [Matrix.map_apply, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, hι, coeff_map,
      coeff_zero_eq_constantCoeff_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [← hact, ← hact, ← Matrix.map_mul, ← Matrix.map_mul, hc]
end GlobalTheory.HWL.InvCont
