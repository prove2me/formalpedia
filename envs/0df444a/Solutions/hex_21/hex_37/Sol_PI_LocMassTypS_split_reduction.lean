-- Prove2me | solution 1 for PI.LocMassTypS.split_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:05.00917+00:00
-- url     : https://prove2.me/submissions/9aa6b134-25db-49dd-8a7d-1e007141d67e

import Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
import Definitions.hex_1c.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_03.Thm_PI_LocMassTypS_finDim_tens
import Theorems.hex_ee.hex_d6.Thm_PI_LocMassTypS_finrank_tens
import Theorems.hex_45.hex_53.Thm_PI_LocMassTypS_idem_cases
import Theorems.hex_0a.hex_95.Thm_PI_LocMassTypS_inclR_injective
import Theorems.hex_f0.hex_60.Thm_PI_LocMassTypS_oev_iff_tensInt
import Theorems.hex_d4.hex_86.Thm_PI_LocMassTypS_sigR_inclR
import Theorems.hex_fb.hex_e3.Thm_PI_LocMassTypS_sigR_sigR
import Theorems.hex_a5.hex_5e.Thm_PI_LocMassTypS_sigR_smul
import Theorems.hex_34.hex_0c.Thm_PI_LocMassTypS_sigma_invol
import Theorems.hex_3f.hex_fb.Thm_PI_LocMassTypS_sigma_ne_id
import Theorems.hex_71.hex_ae.Thm_PI_LocMassTypU_sc_mul_eq_smul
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
import Theorems.hex_fa.hex_e8.Thm_split_integral_local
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
open PI PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
namespace PI.LocMassTypS
theorem _root_.solution : SplitR := by
  intro F E _ _ _ _ _ σ n J ψ v hStd _ hEta
  have hCM := hStd.1
  have h2 := finrank_tens (E := E) v hCM.2.2.1
  have := finDim_tens (E := E) v
  obtain ⟨e, he, h0, h1⟩ : ∃ x : Fv F v ⊗[F] E, x * x = x ∧ x ≠ 0 ∧ x ≠ 1 := by
    unfold etaV at hEta
    split_ifs at hEta with h
    · exact h
    all_goals norm_num at hEta
  set π₁ := p1 h2 he h0 h1 with hπ₁
  set π₂ := p2 h2 he h0 h1 with hπ₂
  have hm1 : ∀ x, x * e = π₁ x • e := mul_e h2 he h0 h1
  have hm2 : ∀ x, x * (1 - e) = π₂ x • (1 - e) := mul_ce h2 he h0 h1
  have hdec : ∀ x, x = π₁ x • e + π₂ x • (1 - e) := decomp h2 he h0 h1
  have hσσ := sigma_invol σ hCM
  set f := sigR (Fv F v) σ e with hf
  have hff : f * f = f := by rw [hf, ← map_mul, he]
  have hfe : f = 1 - e := by
    have c1 := idem_cases (show π₁ f * π₁ f = π₁ f by rw [← map_mul, hff])
    have c2 := idem_cases (show π₂ f * π₂ f = π₂ f by rw [← map_mul, hff])
    have hfd := hdec f
    rcases c1 with a | a <;> rcases c2 with b | b <;> rw [a, b] at hfd
    · exfalso
      apply h0
      rw [← sigR_sigR σ v hσσ e, ← hf, hfd]
      simp
    · simpa using hfd
    · exfalso
      obtain ⟨y, hy⟩ := sigma_ne_id σ hCM
      have hfe : f = e := by simpa using hfd
      have hid : ∀ x, sigR (Fv F v) σ x = x := by
        intro x
        conv_lhs => rw [hdec x]
        rw [map_add, sigR_smul, sigR_smul, map_sub, map_one, ← hf, hfe]
        exact (hdec x).symm
      apply hy
      apply inclR_injective (E := E) v
      rw [← sigR_inclR, hid]
    · exfalso
      apply h1
      rw [← sigR_sigR σ v hσσ e, ← hf, hfd]
      simp
  have hσe : sigR (Fv F v) σ e = 1 - e := hfe
  have hσ1 : sigR (Fv F v) σ (1 - e) = e := by
    rw [map_sub, map_one, hσe, sub_sub_cancel]
  have hp2σ : ∀ x, π₂ (sigR (Fv F v) σ x) = π₁ x := by
    intro x
    apply uniq2 h1 (K := Fv F v)
    calc π₂ (sigR (Fv F v) σ x) • (1 - e) = sigR (Fv F v) σ x * (1 - e) := (hm2 _).symm
      _ = sigR (Fv F v) σ x * sigR (Fv F v) σ e := by rw [hσe]
      _ = sigR (Fv F v) σ (x * e) := (map_mul _ _ _).symm
      _ = sigR (Fv F v) σ (π₁ x • e) := by rw [hm1]
      _ = π₁ x • sigR (Fv F v) σ e := sigR_smul σ v _ _
      _ = π₁ x • (1 - e) := by rw [hσe]
  have hp1σ : ∀ x, π₁ (sigR (Fv F v) σ x) = π₂ x := by
    intro x
    apply uniq1 h0 (K := Fv F v)
    calc π₁ (sigR (Fv F v) σ x) • e = sigR (Fv F v) σ x * e := (hm1 _).symm
      _ = sigR (Fv F v) σ x * sigR (Fv F v) σ (1 - e) := by rw [hσ1]
      _ = sigR (Fv F v) σ (x * (1 - e)) := (map_mul _ _ _).symm
      _ = sigR (Fv F v) σ (π₂ x • (1 - e)) := by rw [hm2]
      _ = π₂ x • sigR (Fv F v) σ (1 - e) := sigR_smul σ v _ _
      _ = π₂ x • e := by rw [hσ1]
  have hsc : ∀ c : Fv F v, π₁ (sc (E := E) v c) = c ∧ π₂ (sc (E := E) v c) = c := by
    intro c
    refine ⟨uniq1 h0 (K := Fv F v) ?_, uniq2 h1 (K := Fv F v) ?_⟩
    · rw [← hm1, PI.LocMassTypU.sc_mul_eq_smul]
    · rw [← hm2, PI.LocMassTypU.sc_mul_eq_smul]
  have he1 : π₁ e = 1 := uniq1 h0 (K := Fv F v) (by rw [← hm1, he, one_smul])
  have he2 : π₂ e = 0 := uniq2 h1 (K := Fv F v) (by rw [← hm2, idem_mul_compl he, zero_smul])
  have hce1 : π₁ (1 - e) = 0 := by rw [map_sub, map_one, he1, sub_self]
  have hce2 : π₂ (1 - e) = 1 := by rw [map_sub, map_one, he2, sub_zero]

  let φ : (Fv F v ⊗[F] E) →+* Fv F v × Fv F v := RingHom.prod π₁ π₂
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have h1' : π₁ x = π₁ y := congrArg Prod.fst hxy
      have h2' : π₂ x = π₂ y := congrArg Prod.snd hxy
      rw [hdec x, hdec y, h1', h2']
    · rintro ⟨a, b⟩
      refine ⟨sc (E := E) v a * e + sc (E := E) v b * (1 - e), ?_⟩
      show (π₁ _, π₂ _) = (a, b)
      rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, (hsc a).1, (hsc b).1, (hsc a).2,
        (hsc b).2, he1, he2, hce1, hce2]
      simp
  let spl : E ⊗[F] Fv F v ≃+* Fv F v × Fv F v :=
    (cm (E := E) v).toRingEquiv.trans (RingEquiv.ofBijective φ hbij)
  have hspl_apply : ∀ y, spl y = (π₁ (cm (E := E) v y), π₂ (cm (E := E) v y)) := fun _ => rfl
  have hspl : ∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a) := by
    intro a
    rw [hspl_apply]
    have e1 : cm (E := E) v ((1 : E) ⊗ₜ[F] a) = sc (E := E) v a := by
      simp [cm, sc]
    rw [e1, (hsc a).1, (hsc a).2]
  have hOE : ∀ x, x ∈ OEv (E := E) v ↔
      π₁ x ∈ v.adicCompletionIntegers F ∧ π₂ x ∈ v.adicCompletionIntegers F := by
    intro x
    rw [oev_iff_tensInt, split_integral_local F E v spl hspl, hspl_apply]
    simp
  refine ⟨e, π₁, π₂, he, hσe, fun x => ?_, fun x => ?_, he1, he2, hsc, hp2σ, hp1σ, hOE⟩
  · rw [PI.LocMassTypU.sc_mul_eq_smul]
    exact hm1 x
  · rw [PI.LocMassTypU.sc_mul_eq_smul]
    exact hm2 x
end PI.LocMassTypS
