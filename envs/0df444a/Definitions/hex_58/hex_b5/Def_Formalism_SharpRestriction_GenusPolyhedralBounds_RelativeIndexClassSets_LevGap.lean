-- Prove2me | Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:51:23.853545+00:00
-- url     : https://prove2.me/theorems/58b50910-0ef0-58a8-ba62-9ac00ee57e22
-- title:
--   Lev Gap
-- statement:
--   Definitions and structural lemmas for Lev Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGap.lean

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ef.hex_e3.Thm_Formalism_MainNotions_Gaps_LG_Par_Uloc_le
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
noncomputable section
namespace Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [NumberField F]
theorem asm_not_both {p q : ℕ} (h : Nat.Coprime p q) (v : HeightOneSpectrum (𝓞 F)) (hp : (p : 𝓞 F) ∈ v.asIdeal)
    (hq : (q : 𝓞 F) ∈ v.asIdeal) : False := by
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [h] at hg
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have : (1 : 𝓞 F) = ((p : ℤ) : 𝓞 F) * ((Nat.gcdA p q : ℤ) : 𝓞 F) + ((q : ℤ) : 𝓞 F) * ((Nat.gcdB p q : ℤ) : 𝓞 F) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← hg]; simp
    rw [this]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ (by simpa using hp)) (v.asIdeal.mul_mem_right _ (by simpa using hq))
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
theorem asm_exists_place (p : ℕ) (hp : p.Prime) : ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ |>.isMaximal (by simpa using hpZ.ne_zero)
  obtain ⟨Q, hQ, hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hmem : (p : 𝓞 F) ∈ Q := by
    have : (p : ℤ) ∈ Q.under ℤ := by rw [← hov.over]; exact Ideal.mem_span_singleton_self _
    simpa using this
  refine ⟨⟨Q, hQ.isPrime, ?_⟩, hmem⟩
  rintro rfl
  have : (p : 𝓞 F) = 0 := by simpa using hmem
  exact hp.ne_zero (by exact_mod_cast this)
end SlopeTestRemainingChoices
section Col
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (sp : Spaces R F E)
def parOf (gp : Fin 2 → ℕ) (T : ℕ) (pz : 𝓞 E) (a : Fin 2 → E) : Par F E R.k := ⟨sp.cm.sig, sp.gram0, gp, T, pz, a⟩
def latBack (M : Submodule (𝓞 E) (Fin R.k → E)) : Submodule (𝓞 E) (sp.X 0).V :=
  M.comap ((sp.crd0 : (sp.X 0).V →ₗ[E] (Fin R.k → E)).restrictScalars (𝓞 E))
end Col
namespace Par
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ} (P : Par F E k)
theorem T_Ld {d : ℕ} (h : P.LbOK d) : ∀ y ∈ P.Ld, (P.T : E) • y ∈ P.Lb := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h.dual y hy
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
theorem T_LdV {d : ℕ} (h : P.LbOK d) (v : HeightOneSpectrum (𝓞 F)) :
    ∀ x ∈ P.LdV v, (P.T : intV E v) • x ∈ P.LbV v := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    refine Submodule.subset_span ⟨(P.T : E) • y, P.T_Ld h y hy, ?_⟩
    ext i
    simp [Subring.smul_def]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
theorem fT_L (v : HeightOneSpectrum (𝓞 F)) (x : P.LdV v) (hx : x.1 ∈ P.LbV v) : P.fT v x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hx)
theorem fT_T {d : ℕ} (h : P.LbOK d) (v : HeightOneSpectrum (𝓞 F)) (x : P.LdV v) :
    P.fT v ((P.T : intV E v) • x) = 0 := P.fT_L v _ (P.T_LdV h v x.1 x.2)
theorem fT_ne (v : HeightOneSpectrum (𝓞 F)) (hc : Nat.card (P.fM v) ≠ 1) : P.fT v ≠ 0 := by
  intro h0
  apply hc
  have : Subsingleton (P.fM v) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (LinearMap.congr_fun h0 x).trans (LinearMap.congr_fun h0 y).symm⟩
  exact Nat.card_unique
theorem UlocAlt (S : P.Splits) (v : HeightOneSpectrum (𝓞 F)) (h : (P.T : 𝓞 F) ∈ v.asIdeal) :
    P.Uloc S v = levelVL P.σ P.J v P.Lb ⊓ stabFun _ (P.fT v) := by
  unfold Uloc; rw [if_pos h]
theorem Uloc_hyp (S : P.Splits) (v : HeightOneSpectrum (𝓞 F)) (h0 : (P.gp 0 : 𝓞 F) ∉ v.asIdeal)
    (h1 : (P.gp 1 : 𝓞 F) ∉ v.asIdeal) (h : (P.T : 𝓞 F) ∉ v.asIdeal) :
    P.Uloc S v = levelVL P.σ P.J v P.Lb := by
  unfold Uloc; rw [if_neg h, dif_neg h0, dif_neg h1]
theorem Uloc_g (S : P.Splits) (hT : ∀ i, Nat.Coprime P.T (P.gp i)) (hg : Nat.Coprime (P.gp 0) (P.gp 1)) :
    ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (h : (P.gp i : 𝓞 F) ∈ v.asIdeal),
      P.Uloc S v = P.iwPre v (S i v h).φ
  | 0, v, h => by
    unfold Uloc; rw [if_neg (fun hh => asm_not_both (hT 0) v hh h), dif_pos h]
  | 1, v, h => by
    unfold Uloc; rw [if_neg (fun hh => asm_not_both (hT 1) v hh h), dif_neg (fun hh => asm_not_both hg v hh h), dif_pos h]
theorem Uloc_lev (S : P.Splits) (hiw : P.IwLe) (v : HeightOneSpectrum (𝓞 F)) :
    P.Uloc S v ≤ levelVL P.σ P.J v P.Lb := by
  unfold Uloc
  split_ifs with h h0 h1
  · exact inf_le_left
  · exact hiw 0 v h0 _
  · exact hiw 1 v h1 _
  · exact le_rfl
theorem U_eq (S : P.Splits) (x : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    x ∈ P.U S ↔ x ∈ UPts P.σ P.J (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ P.Uloc S v :=
  Subgroup.mem_inf.trans (and_congr Iff.rfl (Subgroup.mem_iInf.trans (forall_congr' fun _ => Subgroup.mem_comap)))
end Par
section Col
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (sp : Spaces R F E)
def colLevel {gp : Fin 2 → ℕ} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (A : ColumnsAtT R C)
    (clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V) (pz : 𝓞 E) (a : Fin 2 → E)
    (S : (parOf sp gp A.T pz a).Splits)
    (e : C.cls 0 ≃ (parOf sp gp A.T pz a).Cls S)
    (hst : ∀ c, Subsingleton (C.stab 0 c))
    (hl : ∀ c, sp.crdLat0 (clsLat 0 c) =
      CS.globLat ((Quotient.out (e c) : (parOf sp gp A.T pz a).GA) : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
        (parOf sp gp A.T pz a).Lb)
    (hLb : (parOf sp gp A.T pz a).LbOK (2 * R.f)) (hcard : (parOf sp gp A.T pz a).FMCard)
    (hiw : (parOf sp gp A.T pz a).IwLe) (hcp : (parOf sp gp A.T pz a).UCompact)
    (hop : (parOf sp gp A.T pz a).UOpen) (hstab : (parOf sp gp A.T pz a).StabTriv)
    (hTg : ∀ i, Nat.Coprime A.T (gp i)) (hg01 : Nat.Coprime (gp 0) (gp 1)) (hg0 : (gp 0).Prime) :
    ColLevel R F E sp gp C A clsLat where
  Lb := (parOf sp gp A.T pz a).Lb
  Lb_fin := hLb.fin
  Lb_span := hLb.span
  Lb_int := hLb.int
  Lb_dual := hLb.dual
  Lb_index := hLb.index
  Uloc := (parOf sp gp A.T pz a).Uloc S
  Uloc_le := fun v => ((parOf sp gp A.T pz a).Uloc_lev S hiw v).trans inf_le_left
  Uloc_lev := (parOf sp gp A.T pz a).Uloc_lev S hiw
  Uloc_hyp := fun v h0 h1 h => (parOf sp gp A.T pz a).Uloc_hyp S v h0 h1 h
  splitG := fun i v h => (S i v h).φ
  splitG_sig := fun i v h x => (S i v h).sig x
  frG := fun _ _ _ => 1
  Uloc_g := fun i v h x hx => by
    rw [(parOf sp gp A.T pz a).Uloc_g S hTg hg01 i v h, inv_one, one_mul, mul_one]
    exact ⟨fun hh => hh.2, fun hh => ⟨hx, hh⟩⟩
  fM := fun v _ => (parOf sp gp A.T pz a).fM v
  fM_acg := fun _ _ => inferInstance
  fM_mod := fun _ _ => inferInstance
  fT := fun v _ => (parOf sp gp A.T pz a).fT v
  fT_ne := fun v h => (parOf sp gp A.T pz a).fT_ne v (by rw [hcard v h]; exact A.T_prime.ne_one)
  fT_T := fun v _ x => (parOf sp gp A.T pz a).fT_T hLb v x
  fM_card := fun v h => hcard v h
  fT_L := fun v _ x hx => (parOf sp gp A.T pz a).fT_L v x hx
  UlocAlt := fun v h => (parOf sp gp A.T pz a).UlocAlt S v h
  U := (parOf sp gp A.T pz a).U S
  U_eq := (parOf sp gp A.T pz a).U_eq S
  U_compact := hcp S
  U_open := hop S
  w1 := (asm_exists_place (F := F) (gp 0) hg0).choose
  reflection_mem_Glev_castSucc := (asm_exists_place (F := F) (gp 0) hg0).choose_spec
  y := fun c => Quotient.out (e c)
  y_bij := by
    have h : ∀ c : C.cls 0, (Quotient.mk'' (Quotient.out (e c)) : (parOf sp gp A.T pz a).Cls S) = e c :=
      fun c => Quotient.out_eq _
    constructor
    · intro c c' hcc
      exact e.injective ((h c).symm.trans (hcc.trans (h c')))
    · intro z
      exact ⟨e.symm z, (h _).trans (e.apply_symm_apply z)⟩
  y_lat := fun c x => by
    rw [hl c]
    exact Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds F E (Fin R.k) (parOf sp gp A.T pz a).Lb hLb.fin hLb.span _ x
  stabI := fun _ => 1
  stabI_inj := fun c => by
    have := hst c
    exact Function.injective_of_subsingleton _
  stabI_range := fun c γ hγ => by
    constructor
    · rintro ⟨_, hx⟩
      have h1 : γ = 1 := by
        have := congrArg Subtype.val hx
        exact this.symm
      rw [h1, map_one]
      exact one_mem _
    · intro h
      have h1 : γ = 1 := hstab S _ (Quotient.out (e c)).2 γ hγ h
      exact ⟨1, Subtype.ext h1.symm⟩
  stabI_lat := fun c γ x => by simp
end Col
structure Par.AllOK {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
    (P : Par F E k) (d : ℕ) : Prop where
  splits : Nonempty P.Splits
  lb : P.LbOK d
  card : P.FMCard
  iw : P.IwLe
  cp : P.UCompact
  op : P.UOpen
  fin : P.ClsFinite
  stab : P.StabTriv
def clsPkg (X : Type) [Finite X] (d : ℕ) (hd : 0 < d) : ClsPkg where
  cls := fun i => match i with
    | 0 => X
    | _ + 1 => Empty
  clsFin := fun i => match i with
    | 0 => Fintype.ofFinite X
    | _ + 1 => inferInstanceAs (Fintype Empty)
  stab := fun _ _ => Unit
  stabGrp := fun _ _ => inferInstance
  stabFin := fun _ _ => inferInstance
  DGam := d
  DGam_pos := hd
  dvd := fun _ _ => by simp
section HostA
variable {R : Ranks} (H : Host R) (T : ℕ) [hT : Fact T.Prime] (pz : 𝓞 H.E)
  (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
end HostA
def parD (D : D7) (u : D.what₂.Word) (pz : 𝓞 D.host.E) (piG : Fin 2 → 𝓞 D.host.E) : Par D.host.F D.host.E D.R.k :=
  letI := D.host.cmStar
  parOf D.sp D.host.g (D.mem u).A.T pz (fun i => D.host.conj (piG i : D.host.E))
section HostB
variable {R : Ranks} (H : Host R) (T : ℕ) [hT : Fact T.Prime] (pz : 𝓞 H.E)
  (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
def latOf (a : Fin 2 → H.E) (S : (letI := H.cmStar; parOf (hostSpacesOfNorm H T pz hpz) H.g T pz a).Splits)
    [Finite ((letI := H.cmStar; parOf (hostSpacesOfNorm H T pz hpz) H.g T pz a).Cls S)] (d : ℕ) (hd : 0 < d) :
    letI := H.cmStar
    ∀ i, (clsPkg ((parOf (hostSpacesOfNorm H T pz hpz) H.g T pz a).Cls S) d hd).cls i →
      Submodule (𝓞 H.E) ((hostSpacesOfNorm H T pz hpz).X i).V :=
  letI := H.cmStar
  fun i => match i with
  | 0 => fun c => latBack (hostSpacesOfNorm H T pz hpz)
      (CS.globLat ((Quotient.out c : (parOf (hostSpacesOfNorm H T pz hpz) H.g T pz a).GA) :
        GL (Fin R.k) (H.E ⊗[H.F] FiniteAdeleRing (𝓞 H.F) H.F)) (parOf (hostSpacesOfNorm H T pz hpz) H.g T pz a).Lb)
  | _ + 1 => fun c => Empty.elim c
end HostB
def LevGapGen (dOf : Ranks → ℕ) : Prop :=
  ∀ {R : Ranks} (H : Host R) (T : ℕ) [Fact T.Prime] (hlev : T ∈ H.levelPrimes) (hpde : T ≠ H.pde ∧ T ≠ H.pde')
    (pz : 𝓞 H.E) (hK : (pz : H.E) ∈ H.K) (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
    (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)}),
    (∀ i, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E)) →
    ∃ (K : ClsPkg) (_ : ∀ i, IsEmpty (K.cls (i + 1))) (_ : K.DGam = dOf R)
      (lat : letI := H.cmStar; ∀ i, K.cls i → Submodule (𝓞 H.E) ((hostSpacesOfNorm H T pz hpz).X i).V)
      (hlat : letI := H.cmStar; ∀ i c, Submodule.IsLattice H.E (lat i c)),
      ∀ hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol Dst hD du hdu Gam hG hwin hg ht G kb ks tw htw,
        Nonempty (LevGapD (twistRecord H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw))
end Formalism.MainNotions.Gaps.LG
end


