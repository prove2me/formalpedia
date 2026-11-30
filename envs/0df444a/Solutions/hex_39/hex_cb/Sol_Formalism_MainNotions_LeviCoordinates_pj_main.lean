-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:53:03.230282+00:00
-- url     : https://prove2.me/submissions/161abf12-c1ec-452b-b014-cde3c8494bd6

import Definitions.hex_1f.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Theorems.hex_1c.hex_76.Thm_Formalism_MainNotions_LeviCoordinates_pj_fdegAll_pos
import Theorems.hex_6b.hex_18.Thm_Formalism_MainNotions_LeviCoordinates_pj_norm_tens
import Theorems.hex_5c.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_pj_coef_tens
import Theorems.hex_3a.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_pj_Re_proj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_da.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_abstract_projector_statements_hold
import Theorems.hex_9e.hex_27.Thm_Formalism_MainNotions_BridgeLemma_cyclic_of_schur_relation
import Theorems.hex_86.hex_68.Thm_Formalism_MainNotions_LeviCoordinates_pj_comm
import Theorems.hex_a2.hex_87.Thm_Formalism_MainNotions_LeviCoordinates_pj_counted
import Theorems.hex_92.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_pj_fubini
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (hph : Integrable (phOf X.I X.σ X.w) (muInf X))
    (hR : RepA X) (hUm : UnimodF X) (hSep : SepF X) (hTR : TensRep X) (hS : SchurS X) :
    X.ProjStep ∧ X.CountedStep := by
  have : SecondCountableTopology X.I.Gf := hSep
  have : ∀ v, (Formalism.REAL.muG (X.I.ε v)).IsMulRightInvariant :=
    fun v => ⟨fun g => Formalism.REAL.indefinite_unitary_unimodular X.I.n (X.I.ε v) g⟩
  have hd := pj_fdegAll_pos D h1 X hX
  set d := fdegAll X.I X.σ X.w with hddef
  have hw := pj_norm_tens X hX
  let σH : X.I.Ginf →* (X.Hs →L[ℂ] X.Hs) :=
    { toFun := X.σs, map_one' := hTR.2.1, map_mul' := fun a b => hTR.1 a b }
  let π1 : X.I.Ginf →* (X.L2 →L[ℂ] X.L2) :=
    { toFun := fun g => X.R (g, 1)
      map_one' := hR.2.1
      map_mul' := fun a b => by
        rw [ContinuousLinearMap.mul_def, ← hR.1]
        simp }
  have hphA : phOf X.I X.σ X.w = phA d σH (X.tens X.w) := by
    funext g
    unfold phOf phA
    rw [← pj_coef_tens X hX g]
    rfl
  have hcoef : Integrable (fun g => ⟪X.tens X.w, σH g (X.tens X.w)⟫_ℂ) (muInf X) := by
    have h2 : Integrable (fun g => ((d : ℂ)⁻¹) * phOf X.I X.σ X.w g) (muInf X) := hph.const_mul _
    have h3 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h2
    refine h3.congr (Filter.Eventually.of_forall fun g => ?_)
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hphA]
    simp only [phA]
    rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    simp
  obtain ⟨-, -, c3⟩ := abstract_projector_statements_hold D X.I.Ginf (muInf X) X.Hs σH hTR.2.2.1 hTR.2.2.2 d hd hS (X.tens X.w) hw hcoef
  obtain ⟨⟨P1, hP1⟩, c4⟩ := c3 X.L2 π1 (fun g x => hR.2.2.1 _ x) (fun x => (hR.2.2.2 x).comp (by fun_prop))
  obtain ⟨hP1s, -, -, hrange⟩ := c4 P1 hP1
  have hRe := pj_Re_proj X hX hR hUm hSep
  have hcyc := cyclic_of_schur_relation (muInf X) d hd σH hS (X.tens X.w) hw
  have hcomm : ∀ g : X.I.Ginf, X.Re ∘L X.R (g, 1) = X.R (g, 1) ∘L X.Re :=
    pj_comm X.μf X.R hR.1 X.e X.Re hX.2.1.2.2.2.2.2.2.2
  have key : ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → T = P1 ∘L X.Re ∧ T = X.Re ∘L P1 := by
    intro T hT
    refine pj_fubini (muInf X) X.μf X.R hR.1 hR.2.2.1
      (fun x y => (continuous_const.inner (hR.2.2.2 y)).aestronglyMeasurable)
      (phOf X.I X.σ X.w) X.e hT.1 P1 X.Re T ?_ hX.2.1.2.2.2.2.2.2.2 hT.2
    intro x y
    rw [hP1.2 x y, hphA]
    rfl
  have fin : ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → _ := fun T hT =>
    pj_counted X.σs (fun g => X.R (g, 1)) (X.tens X.w) P1 X.Re T hP1s hRe (key T hT).1 (key T hT).2 hrange hcomm hcyc
      (X.I.HomS X.σs X.μf X.fund X.R) (fun Ψ => Iff.rfl)
  exact ⟨fun T hT => (fin T hT).1, fun T hT _ => (fin T hT).2⟩
end Formalism.MainNotions.LeviCoordinates
