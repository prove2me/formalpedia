-- Prove2me | Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
-- name    : Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:28.367736+00:00
-- url     : https://prove2.me/theorems/e79397c5-4c24-52a6-ba09-4d1fb76f8419
-- title:
--   KOne Character Trivial Near One
-- statement:
--   Definitions and structural lemmas for KOne Character Trivial Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KOneCharacterTrivialNearOne.lean

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_18.hex_b8.Thm_TwChrOne
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section IntegralTwistedLevel
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))
def kOneLastExponents (n c : ℕ) (l : ℕ) : ℤ := if l + 1 = n then (c : ℤ) else 0
def twistedLevelExponent (n c : ℕ) (l : ℕ) : ℤ := if l + 1 = n then 0 else (c : ℤ)
theorem scaledConstLattice_stable {n c : ℕ} {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ GLint E n P) {x : Sp E n}
    (hx : x ∈ LocE.sclLat P (qOf P) n (fun _ => (c : ℤ))) :
    g x ∈ LocE.sclLat P (qOf P) n (fun _ => (c : ℤ)) := by
  rw [ciMem_sclLat] at hx ⊢
  have hy : ((qOf P : E) ^ (c : ℤ))⁻¹ • x ∈ stdAt E n P := by
    rw [ciMem_stdAt]; intro l; simpa [Pi.smul_apply, smul_eq_mul] using hx l
  have h1 := (hg _).2 hy
  rw [map_smul, ciMem_stdAt] at h1
  intro l
  simpa [Pi.smul_apply, smul_eq_mul] using h1 l
def twK1H (n r c : ℕ) : Subgroup ↥(GLint E n P) where
  carrier := {g | (g : Sp E n ≃ₗ[E] Sp E n) ∈ LocE.JQ P (qOf P) r n 0 ∧
    (g : Sp E n ≃ₗ[E] Sp E n) ∈ stabL E n (LocE.sclLat P (qOf P) n (kOneLastExponents n c)) ∧
    (g : Sp E n ≃ₗ[E] Sp E n) ∈ stabL E n (LocE.sclLat P (qOf P) n (twistedLevelExponent n c)) ∧
    ∀ w ∈ LocE.sclLat P (qOf P) n (twistedLevelExponent n c), (g : Sp E n ≃ₗ[E] Sp E n) w - w ∈ LocE.sclLat P (qOf P) n (fun _ => (c : ℤ))}
  one_mem' := ⟨Subgroup.one_mem _, Subgroup.one_mem _, Subgroup.one_mem _, fun w _ => by
    show (1 : Sp E n ≃ₗ[E] Sp E n) w - w ∈ _
    rw [show (1 : Sp E n ≃ₗ[E] Sp E n) w = w from rfl, sub_self]; exact zero_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨Subgroup.mul_mem _ ha1 hb1, Subgroup.mul_mem _ ha2 hb2, Subgroup.mul_mem _ ha3 hb3, fun w hw => ?_⟩
    show (a : Sp E n ≃ₗ[E] Sp E n) ((b : Sp E n ≃ₗ[E] Sp E n) w) - w ∈ _
    have e : (a : Sp E n ≃ₗ[E] Sp E n) ((b : Sp E n ≃ₗ[E] Sp E n) w) - w =
        (a : Sp E n ≃ₗ[E] Sp E n) ((b : Sp E n ≃ₗ[E] Sp E n) w - w) + ((a : Sp E n ≃ₗ[E] Sp E n) w - w) := by
      rw [map_sub]; abel
    rw [e]
    exact add_mem (scaledConstLattice_stable P a.2 (hb4 w hw)) (ha4 w hw)
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3, ha4⟩
    refine ⟨Subgroup.inv_mem _ ha1, Subgroup.inv_mem _ ha2, Subgroup.inv_mem _ ha3, fun w hw => ?_⟩
    have e : ((a⁻¹ : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n) w - w =
        -(((a⁻¹ : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n) ((a : Sp E n ≃ₗ[E] Sp E n) w - w)) := by
      rw [map_sub]
      show _ = -((a : Sp E n ≃ₗ[E] Sp E n).symm _ - (a : Sp E n ≃ₗ[E] Sp E n).symm w)
      rw [LinearEquiv.symm_apply_apply]
      show (a : Sp E n ≃ₗ[E] Sp E n).symm w - w = _
      abel
    rw [e]
    exact neg_mem (scaledConstLattice_stable P (a⁻¹).2 (ha4 w hw))
theorem mem_R1_zero {n : ℕ} (g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) : g ∈ Loc.R1 E n 0 := by
  have hc : ∀ r : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0), Loc.R1cond E n 0 r := fun r => by
    have hU : ∀ i (v : Sp E (n + 0)), v ∈ Loc.Ufl E n 0 i := fun i v l hl => absurd (show l.1 < n + i by have := l.2; omega) hl
    have he : Loc.eN E (n + 0) n = 0 := by
      funext l; unfold Loc.eN; rw [if_neg (by have := l.2; omega)]; rfl
    exact ⟨fun i v _ => hU i _, by rw [he, map_zero], fun i => hU i _⟩
  exact ⟨hc g, hc g⁻¹⟩
def kOneCharacter (n r c : ℕ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) : ↥(twK1H P n r c) →* K where
  toFun g := LocE.lamQB ξ r n ((g : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n).toLinearMap
  map_one' := by
    obtain ⟨h1, h2⟩ := _root_.TwChrOne E K P (fun _ => 1) ξ r n 0 (fun _ _ => rfl)
    have hm : (1 : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) ∈ Loc.Cbe (LocE.JQ P (qOf P) r n 0) 1 := Subgroup.one_mem _
    have a := h2 1 hm 1 hm 1 hm (fun _ => rfl)
    have b := h1 1 hm
    have e : PI.TwChrOne.ChiL P (fun _ => (1 : K)) ξ r n 0 1 1 = LocE.lamQB ξ r n (1 : Sp E n ≃ₗ[E] Sp E n).toLinearMap := by
      unfold PI.TwChrOne.ChiL; simp only [inv_one, one_mul, mul_one]; rfl
    rw [e] at a b
    show LocE.lamQB ξ r n (1 : Sp E n ≃ₗ[E] Sp E n).toLinearMap = 1
    exact (mul_left_cancel₀ b ((mul_one _).trans a)).symm
  map_mul' g g' := by
    obtain ⟨-, h2⟩ := _root_.TwChrOne E K P (fun _ => 1) ξ r n 0 (fun _ _ => rfl)
    have hC : ∀ x : ↥(twK1H P n r c), ((x : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n) ∈ Loc.Cbe (LocE.JQ P (qOf P) r n 0) 1 :=
      fun x => ⟨mem_R1_zero _, by
        show (MulAut.conj (1 : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0))⁻¹) _ ∈ _
        rw [inv_one, map_one]; exact x.2.1⟩
    have a := h2 _ (hC g) _ (hC g') _ (hC (g * g')) (fun _ => rfl)
    have e : ∀ y : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0), PI.TwChrOne.ChiL P (fun _ => (1 : K)) ξ r n 0 1 y = LocE.lamQB ξ r n y.toLinearMap :=
      fun y => by unfold PI.TwChrOne.ChiL; simp only [inv_one, one_mul, mul_one]; rfl
    rw [e, e, e] at a
    exact a
def kOneLevel (n r c : ℕ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) : LevI E K n P :=
  ⟨twK1H P n r c, (kOneCharacter P n r c ξ).toHomUnits⟩
end IntegralTwistedLevel
section TwTop
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
def twTopDepth (R : Ranks) : ℕ := 4 * R.m + 1
def twLt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs := colLevSym Ch
def twTt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)) := fun j P =>
  kOneLevel P.1 (R.N j) R.r (twTopDepth R) (resChar (mu : Chr X.F X.E X.K) P.1)
end TwTop
end Formalism.L2.Col


