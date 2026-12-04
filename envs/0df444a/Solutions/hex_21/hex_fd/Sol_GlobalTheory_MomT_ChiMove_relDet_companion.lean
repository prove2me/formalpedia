-- Prove2me | solution 1 for GlobalTheory.MomT.ChiMove.relDet_companion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:23.044485+00:00
-- url     : https://prove2.me/submissions/fcf2e224-628e-49c4-92d1-8d42a2b83b5b

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Theorems.hex_be.hex_52.Thm_GlobalTheory_MomT_ChiMove_val_det_ker
import Theorems.hex_0d.hex_b8.Thm_GlobalTheory_MomT_ChiMove_val_of_simple
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e5.hex_a9.Thm_GlobalTheory_CharValCompare_Gen_val_eq
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_ea.hex_8e.Thm_GlobalTheory_CharValCompare_gen_detI
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_CharValCompare_gen_of
import Theorems.hex_32.hex_17.Thm_GlobalTheory_CharValCompare_val_dual
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_83.hex_d5.Thm_GlobalTheory_CharValCompare_val_star_eq_one
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_a0.hex_b1.Thm_GlobalTheory_CharVal_maxV_span_singleton
import Theorems.hex_1b.hex_37.Thm_GlobalTheory_RelDetIdeal_eq_of_gen
import Theorems.hex_ac.hex_db.Thm_GlobalTheory_RelDetIdeal_gen_relDet
import Theorems.hex_18.hex_0d.Thm_GlobalTheory_RelDetIdeal_val_pos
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiMove
open GlobalTheory.CharValCompare GlobalTheory.RelDetIdeal GlobalTheory.IdealTransport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.MomT.ChiMove
theorem _root_.solution {SG : Finset (HeightOneSpectrum (𝓞 E))} {ϖ : 𝓞 E} (d : DecoSet E n (divs ϖ) SG)
    {N'' : Submodule (𝓞 E) (Sp E n)} (h0 : ϖ ≠ 0) (hcop : IsCoprime ϖ (cO E ϖ)) (hsq : ∀ P ∈ divs ϖ, ϖ ∉ P.asIdeal ^ 2)
    (hN'' : IsSdLat N'') (h1 : ∀ y ∈ d.1.N, (ϖ : E) • y ∈ N'') (h2 : ∀ y ∈ N'', star (ϖ : E) • y ∈ d.1.N)
    (h3 : ∀ (P : ↥(divs ϖ)) (y : Sp E n), y ∈ localization₂ P.1.asIdeal N'' ↔ y ∈ d.1.at P.1 ∧ d.1.f P y = 0) :
    relDet d.1.N N'' = Submodule.span (𝓞 E) {(ϖ : E) / star (ϖ : E)} := by
  have hN : IsSdLat d.1.N := ⟨d.2.lat, d.2.uni⟩
  choose f hf using fun P => exists_isFr P hN.1
  choose f'' hf'' using fun P => exists_isFr P hN''.1
  have hϖ : (ϖ : E) ≠ 0 := by simpa using h0
  have hϖ' : star (ϖ : E) ≠ 0 := star_ne_zero.2 hϖ
  have hnot : ∀ P : HeightOneSpectrum (𝓞 E), ϖ ∈ P.asIdeal → cO E ϖ ∉ P.asIdeal := fun P a b => by
    obtain ⟨u, v, e⟩ := hcop
    exact one_notMem P (e ▸ add_mem (P.asIdeal.mul_mem_left _ a) (P.asIdeal.mul_mem_left _ b))
  have hA : ∀ P : HeightOneSpectrum (𝓞 E), ϖ ∈ P.asIdeal →
      P.valuation E (dt (f'' P) / dt (f P)) = P.valuation E (ϖ : E) := fun P hP => by
    have hP' := (mem_divs h0 P).2 hP
    rw [val_det_ker (hf P) (hf'' P) (d.1.f ⟨P, hP'⟩) (d.2.f_add ⟨P, hP'⟩) (d.2.f_smul ⟨P, hP'⟩) (d.2.f_ne ⟨P, hP'⟩)
      (h3 ⟨P, hP'⟩)]
    exact (val_of_simple hP (hsq P hP')).symm
  refine eq_of_gen _ (fun _ => (ϖ : E) / star (ϖ : E)) (fun P => gen_relDet hN.1.fg (hf P) (hf'' P))
    (fun P => gen_of (div_ne_zero hϖ hϖ') (le_locP P _ (Submodule.mem_span_singleton_self _))
      (GlobalTheory.CharVal.maxV_span_singleton _).1) fun P => ?_
  by_cases hP : ϖ ∈ P.asIdeal
  · have : P.valuation E (star (ϖ : E)) = 1 := val_of_notMem (hnot P hP)
    rw [hA P hP, map_div₀, this, div_one]
  have hv : P.valuation E (ϖ : E) = 1 := val_of_notMem hP
  by_cases hP' : cO E ϖ ∈ P.asIdeal
  · have e1 := hA (conjPrime₂ P) ((mem_conjP P ϖ).2 hP')
    have e2 : (conjPrime₂ P).valuation E (dt (f'' (conjPrime₂ P)) / dt (f (conjPrime₂ P)) / (ϖ : E)) = 1 := by
      rw [map_div₀, e1, div_self (val_pos hϖ).ne']
    have e3 := val_star_eq_one e2
    have e4 := val_dual hN (hf (conjPrime₂ P)) (f' := f P) (by rw [conjP_conjP]; exact hf P)
    have e5 := val_dual hN'' (hf'' (conjPrime₂ P)) (f' := f'' P) (by rw [conjP_conjP]; exact hf'' P)
    rw [conjP_conjP] at e3 e4 e5
    have e6 : dt (f'' P) / dt (f P) = (star (dt (f'' (conjPrime₂ P))) * dt (f'' P)) / (star (dt (f (conjPrime₂ P))) * dt (f P)) /
        star (dt (f'' (conjPrime₂ P)) / dt (f (conjPrime₂ P)) / (ϖ : E)) / star (ϖ : E) := by
      have := star_ne_zero.2 (dt_ne (f'' (conjPrime₂ P)))
      have := star_ne_zero.2 (dt_ne (f (conjPrime₂ P)))
      have := dt_ne (f P)
      rw [star_div₀, star_div₀]
      field_simp
    rw [e6, map_div₀, map_div₀, map_div₀, e3, e4, e5, map_div₀, hv]
    simp
  · have hv' : P.valuation E (star (ϖ : E)) = 1 := val_of_notMem hP'
    have e : IsFr P N'' (f P) := fun x => by
      rw [← hf P x, mem_locP, mem_locP]
      constructor
      · rintro ⟨s, hs, h⟩
        refine ⟨cO E ϖ * s, fun hm => (P.isPrime.mem_or_mem hm).elim hP' hs, ?_⟩
        rw [mul_smul, ← algebraMap_smul E (cO E ϖ)]
        exact h2 _ h
      · rintro ⟨s, hs, h⟩
        refine ⟨ϖ * s, fun hm => (P.isPrime.mem_or_mem hm).elim hP hs, ?_⟩
        rw [mul_smul, ← algebraMap_smul E ϖ]
        exact h1 _ h
    rw [map_div₀, map_div₀, hv, hv', (gen_detI e).val_eq (gen_detI (hf'' P)), div_self (val_pos (dt_ne _)).ne', div_one]
end GlobalTheory.MomT.ChiMove
