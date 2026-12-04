-- Prove2me | solution 1 for GlobalTheory.CoverCharacter.exists_sim_inducing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:36:21.15048+00:00
-- url     : https://prove2.me/submissions/12421667-e878-4bfa-ba90-dbd09980ab06

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Theorems.hex_47.hex_1f.Thm_GlobalTheory_CoverCharacter_sup_eq_top_of_level
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_exists_sim_of_aut_mod
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
open GlobalTheory GlobalTheory.CoverCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.CoverCharacter
theorem _root_.solution (D : Datum H) (hpq : 1 ≤ D.p + D.q) (l l₂ : Level H) (p : ℕ) (I : Ideal (𝓞 E))
    (hd : l.Dvd l₂) (hM : l₂.M = l.M * p) (hp : Nat.Coprime p l.M) (hI : l₂.Mb = l.Mb * I) (hA : l₂.A = 1)
    (k : (D.La ⧸ (I • ⊤ : Submodule (𝓞 E) D.La)) ≃ₗ[𝓞 E] (D.La ⧸ (I • ⊤ : Submodule (𝓞 E) D.La))) :
    ∃ g : Sim D, g.InGam l l₂ ∧
      ∀ a : D.La, (Submodule.Quotient.mk (g.f l₂.M a) : D.La ⧸ (I • ⊤ : Submodule (𝓞 E) D.La)) =
        k (Submodule.Quotient.mk a) := by
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.1
    (show (1 : 𝓞 E) ∈ l.Mb ⊔ I by rw [sup_eq_top_of_level l l₂ p I hM hp hI]; trivial)
  haveI : Module.Projective (𝓞 E) D.La := D.proj
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (I • ⊤ : Submodule (𝓞 E) D.La).mkQ
    (k.toLinearMap ∘ₗ (I • ⊤ : Submodule (𝓞 E) D.La).mkQ) (Submodule.mkQ_surjective _)
  have hf' : ∀ a, (Submodule.Quotient.mk (f a) : D.La ⧸ (I • ⊤ : Submodule (𝓞 E) D.La)) =
      k (Submodule.Quotient.mk a) := fun a => LinearMap.congr_fun hf a
  set F : D.La →ₗ[𝓞 E] D.La := e • f + e' • LinearMap.id with hF
  have h1 : ∀ x, F x - f x ∈ (I • ⊤ : Submodule (𝓞 E) D.La) := fun x => by
    have : F x - f x = e' • (x - f x) := by
      have h : e = 1 - e' := by linear_combination hee
      simp only [hF, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [h, sub_smul, one_smul, smul_sub]; abel
    rw [this]
    exact Submodule.smul_mem_smul he' Submodule.mem_top
  have h2 : ∀ x, F x - x ∈ (l.Mb • ⊤ : Submodule (𝓞 E) D.La) := fun x => by
    have : F x - x = e • (f x - x) := by
      have h : e' = 1 - e := by linear_combination hee
      simp only [hF, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [h, sub_smul, one_smul, smul_sub]; abel
    rw [this]
    exact Submodule.smul_mem_smul he Submodule.mem_top
  have lM : (l₂.Mb • ⊤ : Submodule (𝓞 E) D.La) ≤ l.Mb • ⊤ := Submodule.smul_mono_left hd.2.1
  have lI : (l₂.Mb • ⊤ : Submodule (𝓞 E) D.La) ≤ I • ⊤ :=
    Submodule.smul_mono_left (by rw [hI]; exact Ideal.mul_le_inf.trans inf_le_right)
  obtain ⟨g, g1, -⟩ := GlobalTheory.exists_sim_of_aut_mod E H D l₂ 1 F hpq one_pos (Nat.coprime_one_left _) (by
    intro x hx
    have x1 : x ∈ (l.Mb • ⊤ : Submodule (𝓞 E) D.La) := by
      have := Submodule.sub_mem _ (lM hx) (h2 x)
      rwa [sub_sub_cancel] at this
    have x2 : x ∈ (I • ⊤ : Submodule (𝓞 E) D.La) := by
      have := Submodule.sub_mem _ (lI hx) (h1 x)
      rw [sub_sub_cancel, ← Submodule.Quotient.mk_eq_zero, hf', k.map_eq_zero_iff,
        Submodule.Quotient.mk_eq_zero] at this
      exact this
    have : x = e • x + e' • x := by rw [← add_smul, hee, one_smul]
    rw [this, hI]
    refine Submodule.add_mem _ ?_ ?_
    · rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul he x2
    · rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul he' x1)
  have hM0 : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hp0 : 0 < p := by
    have := l₂.three_le
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [hM, h] at this; omega
    · exact h
  have hMM : (l.M : 𝓞 E) ∈ l.Mb := by
    have : (l.M : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [l.prod]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_inf this).1
  have hA1 : l.A = 1 := Nat.dvd_one.1 (hA ▸ hd.2.2)
  refine ⟨g, ⟨by rw [hA]; simp, fun a => ?_, fun a => ⟨g.f l.A a - a, by rw [hA1, one_smul]⟩⟩, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := g.tower l.M p hM0 hp0 a
    rw [← hM] at hb
    have h3 : g.f l₂.M a - g.f l.M a ∈ (l.Mb • ⊤ : Submodule (𝓞 E) D.La) := by
      rw [hb, ← Nat.cast_smul_eq_nsmul (𝓞 E)]
      exact Submodule.smul_mem_smul hMM Submodule.mem_top
    have := Submodule.sub_mem _ (Submodule.add_mem _ (lM (g1 a)) (h2 a)) h3
    convert this using 1
    abel
  · rw [← hf', Submodule.Quotient.eq]
    have := Submodule.add_mem _ (lI (g1 a)) (h1 a)
    rwa [sub_add_sub_cancel] at this
end GlobalTheory.CoverCharacter
