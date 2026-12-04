-- Prove2me | Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:07:32.912503+00:00
-- url     : https://prove2.me/theorems/6d8f5e2d-0853-5bb1-b2e5-6c38094a256d
-- title:
--   Integral GLSucc Embedding Mem Parahoric Times Principa
-- statement:
--   Definitions and structural lemmas for Integral GLSucc Embedding Mem Parahoric Times Principa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/IntegralGLSuccEmbeddingMemParahoricTimesPrincipa.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9d.hex_66.Thm_Formalism_L2_Col_DecoSet_tilH_smul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_97.hex_b1.Thm_Formalism_L2_Col_diagEmb_injective
import Theorems.hex_de.hex_cd.Thm_Formalism_L2_Col_exists_g_mem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_4b.hex_d2.Thm_Formalism_L2_Col_twistPrimes_trivialTuple_empty
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply
import Theorems.hex_6c.hex_93.Thm_GlobalTheory_TopStep_extI_val
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_TopStep_extUH_val
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_TopStep_isLiftFr_tilH
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_95.hex_98.Thm_GlobalTheory_TopStep_redGL_extI
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
import Theorems.hex_06.hex_8c.Thm_GlobalTheory_TopStep_redGL_passFr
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section Index
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E] in

theorem exists_int_approx (c : ℕ) {a : E} (ha : IntAt P a) :
    ∃ r : 𝓞 E, IntAt P (((qOf P : E) ^ c)⁻¹ * (a - algebraMap (𝓞 E) E r)) := by
  obtain ⟨r, s, hs, h⟩ := ha
  have hq := qOf_ne_zero (P := P)
  have hq' : (((qOf P : ℕ) : 𝓞 E) ^ c) ≠ 0 := pow_ne_zero _ fun h0 => hq (by simpa using congrArg (algebraMap (𝓞 E) E) h0)
  have := P.isMaximal
  obtain ⟨I, k, hI, e⟩ : ∃ (I : Ideal (𝓞 E)) (k : ℕ), P.asIdeal ⊔ I = ⊤ ∧
      Ideal.span {((qOf P : ℕ) : 𝓞 E) ^ c} = P.asIdeal ^ k * I := by
    obtain ⟨I, hI, e⟩ := Ideal.eq_prime_pow_mul_coprime (Ideal.span_singleton_eq_bot.not.2 hq') P.asIdeal
    exact ⟨I, _, hI, e⟩
  have hIP : ¬ I ≤ P.asIdeal := fun hle => P.isPrime.ne_top (by rw [← hI, sup_of_le_left hle])
  obtain ⟨s', hs'I, hs'⟩ := Set.not_subset.1 hIP
  have hcop : IsCoprime (Ideal.span {s}) (P.asIdeal ^ k) := by
    refine IsCoprime.pow_right ?_
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    exact this.out.2 _ (left_lt_sup.2 fun hle => hs (hle (Ideal.mem_span_singleton_self s)))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.1 hcop
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (e ▸ Ideal.mul_mem_mul hy hs'I : y * s' ∈ Ideal.span {((qOf P : ℕ) : 𝓞 E) ^ c})
  refine ⟨r * t, r * z, s * s', fun hm => (P.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e1 := congrArg (algebraMap (𝓞 E) E) hxy
  have e2 := congrArg (algebraMap (𝓞 E) E) hz
  simp only [map_mul, map_add, map_one, map_pow, map_natCast] at e1 e2 ⊢
  field_simp
  linear_combination (algebraMap (𝓞 E) E s') * h - (algebraMap (𝓞 E) E r) * e2 -
    (algebraMap (𝓞 E) E r) * (algebraMap (𝓞 E) E s') * e1
instance prinCong_finiteIndex (c : ℕ) : (prinCong n P c).FiniteIndex := by
  have hq := qOf_ne_zero (P := P)
  have hq' : (((qOf P : ℕ) : 𝓞 E) ^ c) ≠ 0 := pow_ne_zero _ fun h0 => hq (by simpa using congrArg (algebraMap (𝓞 E) E) h0)
  have : Finite (𝓞 E ⧸ Ideal.span {((qOf P : ℕ) : 𝓞 E) ^ c}) :=
    (Ideal.absNorm_ne_zero_iff _).1 fun h => hq' (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h))
  choose r hr using fun (k : GLint E n P) (i j : Fin n) => exists_int_approx c (glint_entry k i j)
  have : Finite (GLint E n P ⧸ prinCong n P c) := by
    refine Finite.of_injective (fun (x : GLint E n P ⧸ prinCong n P c) (i j : Fin n) =>
      Ideal.Quotient.mk (Ideal.span {((qOf P : ℕ) : 𝓞 E) ^ c}) (r x.out i j)) fun x y h => ?_
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    intro v hv
    have e : (x.out⁻¹ * y.out).1 v - v = (x.out⁻¹).1 (y.out.1 v - x.out.1 v) := by
      have : (x.out⁻¹).1 (x.out.1 v) = v := LinearEquiv.symm_apply_apply x.out.1 v
      rw [map_sub, this]
      rfl
    rw [e, ← map_smul]
    refine glint_mem _ (mem_stdAt.2 fun i => ?_)
    have e1 := apply_eq_sum (y.out.1 : Sp E n →ₗ[E] Sp E n) v i
    have e2 := apply_eq_sum (x.out.1 : Sp E n →ₗ[E] Sp E n) v i
    rw [LinearEquiv.coe_coe] at e1 e2
    rw [Pi.smul_apply, Pi.sub_apply, e1, e2, ← Finset.sum_sub_distrib, smul_eq_mul, Finset.mul_sum]
    refine intAt_sum _ fun j _ => ?_
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun h i) j))
    have hz' := congrArg (algebraMap (𝓞 E) E) hz
    simp only [map_mul, map_sub, map_pow, map_natCast] at hz'
    have h3 := (mem_stdAt.1 hv j).mul (intAt_sub (intAt_sub (hr y.out i j) (hr x.out i j)) (IntAt.coe P z))
    convert h3 using 1
    field_simp
    linear_combination (v j) * hz'
  exact Subgroup.finiteIndex_of_finite_quotient
end Index
section Lev
variable {κ K : Type} [CommRing κ] [Field K] {n N : ℕ} (h : n ≤ N) (l : Lev κ K n)
def levExt : Lev κ K N :=
  ⟨l.H.map (diagEmb κ h), l.lam.comp (l.H.equivMapOfInjective _ (diagEmb_injective h)).symm.toMonoidHom⟩
theorem diagEmb_mem_levExt {j : GL (Fin n) κ} : diagEmb κ h j ∈ (levExt h l).H ↔ j ∈ l.H :=
  Subgroup.mem_map_iff_mem (diagEmb_injective h)
theorem levExt_lam {g : GL (Fin N) κ} (hg : g ∈ (levExt h l).H) {j : GL (Fin n) κ} (hj : j ∈ l.H) (e : g = diagEmb κ h j) :
    (levExt h l).lam ⟨g, hg⟩ = l.lam ⟨j, hj⟩ := by
  subst e
  show l.lam ((l.H.equivMapOfInjective _ (diagEmb_injective h)).symm _) = _
  congr 1
  exact (MulEquiv.symm_apply_eq _).2 rfl
theorem lev_lam_congr {l l' : Lev κ K n} (e : l = l') {g g' : GL (Fin n) κ} (e' : g = g') (hg : g ∈ l.H) (hg' : g' ∈ l'.H) :
    l.lam ⟨g, hg⟩ = l'.lam ⟨g', hg'⟩ := by
  subst e e'
  rfl
end Lev
section K1
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n) (c : ℕ)
def levJ : Subgroup (GLint E n P) := l.H.comap (redGL n P)
def K1 : Subgroup (GLint E N P) := (levJ l).map (extI hN P) ⊔ prinCong N P c
theorem mem_parahoricTimesPrincipalCongruence_iff {k : GLint E N P} : k ∈ K1 hN l c ↔ ∃ j ∈ levJ l, ∃ κ ∈ prinCong N P c, k = extI hN P j * κ := by
  rw [K1, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, κ, hκ, rfl⟩
    exact ⟨j, hj, κ, hκ, rfl⟩
  · rintro ⟨j, hj, κ, hκ, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, κ, hκ, rfl⟩
theorem integralGLSuccEmbedding_mem_parahoricTimesPrincipalCongruence {j : GLint E n P} (hj : j ∈ levJ l) : extI hN P j ∈ K1 hN l c :=
  (mem_parahoricTimesPrincipalCongruence_iff hN l c).2 ⟨j, hj, 1, one_mem _, (mul_one _).symm⟩
variable {c} (hc : 0 < c)
include hc
theorem reductionModPrime_mem_levelExtendDiagonal_of_parahoric {k : GLint E N P} (hk : k ∈ K1 hN l c) : redGL N P k ∈ (levExt (by omega : n ≤ N) l).H := by
  obtain ⟨j, hj, κ, hκ, rfl⟩ := (mem_parahoricTimesPrincipalCongruence_iff hN l c).1 hk
  rw [map_mul, redGL_of_prinCong hc hκ, mul_one, redGL_extI, diagEmb_mem_levExt]
  exact hj
def levelParahoricTimesPrincipalCongruence : LevI E K N P where
  H := K1 hN l c
  lam := (levExt (by omega : n ≤ N) l).lam.comp
    (((redGL N P).comp (K1 hN l c).subtype).codRestrict _ fun k => reductionModPrime_mem_levelExtendDiagonal_of_parahoric hN l hc k.2)
theorem parahoricTimesPrincipalCongruence_character_eq {j : GLint E n P} (hj : j ∈ levJ l) {κ : GLint E N P} (hκ : κ ∈ prinCong N P c) {k : GLint E N P}
    (hk : k ∈ (levelParahoricTimesPrincipalCongruence hN l hc).H) (e : k = extI hN P j * κ) : (levelParahoricTimesPrincipalCongruence hN l hc).lam ⟨k, hk⟩ = l.lam ⟨redGL n P j, hj⟩ := by
  refine levExt_lam _ l (reductionModPrime_mem_levelExtendDiagonal_of_parahoric hN l hc hk) hj ?_
  show redGL N P k = _
  rw [e, map_mul, redGL_of_prinCong hc hκ, mul_one, redGL_extI]
end K1
def TopDepth (R : Ranks) (M : ℕ) : Type := {c : ℕ // max (4 * R.m + 1) (2 * R.m + 2 * M) ≤ c}
instance (R : Ranks) (M : ℕ) : Inhabited (TopDepth R M) := ⟨⟨max (4 * R.m + 1) (2 * R.m + 2 * M), le_rfl⟩⟩
theorem TopDepth.pos {R : Ranks} {M : ℕ} (c : TopDepth R M) : 0 < c.1 :=
  lt_of_lt_of_le (Nat.succ_pos _) ((le_max_left _ _).trans c.2)
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable (R) in

abbrev TopPt (u : Pr.Word) : Type := ChPt (R := R) sel mu u R.m
def topLevG (P : LevFam X.E X.K R.r Pr.vGs) : LevFam X.E X.K (R.N R.m) Pr.vGs := fun w =>
  levExt (Nat.sub_le _ 1) (rowTyG Ch P w)
variable (R) in

def topLevQ {c : ℕ} (hc : 0 < c) : LevQFam X.E X.K (R.N R.m) (QE sel (mu : Chr X.F X.E X.K)) := fun P =>
  levelParahoricTimesPrincipalCongruence (N_m_succ R) (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) P) hc
@[reducible] def topGSD (P : LevFam X.E X.K R.r Pr.vGs) (u : Pr.Word) {M : ℕ} (c : TopDepth R M) : GSD X.K :=
  frmGSD (colValF W sel mu u R.m) (topLevG Ch P) (topLevQ R sel mu c.pos)
open Classical in

abbrev inG (w : Pr.vGs) : rowSG Pr sel mu := ⟨w.1, Finset.mem_union_left _ w.2⟩
open Classical in
variable (Pr) in

abbrev inQ (w : QE sel (mu : Chr X.F X.E X.K)) : rowSG Pr sel mu := ⟨w.1, Finset.mem_union_right _ w.2⟩
variable (Pr) in

def TilOk (u : Pr.Word) : Prop :=
  (∀ P : Pr.vT u, cO X.E (Pr.piT u) ∉ P.1.asIdeal) ∧ (∀ w : rowSG Pr sel mu, Pr.piT u ∉ w.1.asIdeal) ∧
    Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))
variable {sel mu}
theorem tilOk_of (hPr : Pr.Ok) (u : Pr.Word)
    (hQ : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), (Pr.T u : 𝓞 X.E) ∉ P.asIdeal ∧ ∀ i, (Pr.g i : 𝓞 X.E) ∉ P.asIdeal) :
    TilOk Pr sel mu u := by
  classical
  refine ⟨conj_piT_notMem hPr u, fun w => ?_, Finset.disjoint_left.2 fun w hw hw' => ?_⟩
  · rcases Finset.mem_union.1 w.2 with h | h
    · exact piT_notMem_vGs hPr u ⟨w.1, h⟩
    · intro hm
      apply (hQ w.1 h).1
      rw [← hPr.piT_norm u]
      exact Ideal.mul_mem_right _ _ hm
  · obtain ⟨i, hi⟩ := exists_g_mem hPr ⟨w, hw⟩
    exact (hQ w hw').2 i hi
variable {u : Pr.Word}
def piU (H : TilOk Pr sel mu u) (P : rowSG Pr sel mu) : X.Eˣ :=
  Units.mk0 ((Pr.piT u : 𝓞 X.E) : X.E) fun h => H.2.1 P (by
    rw [RingOfIntegers.coe_eq_zero_iff.1 h]
    exact Ideal.zero_mem _)
def tilFr (H : TilOk Pr sel mu u) (d : RowPt Pr R sel mu) (P : rowSG Pr sel mu) : Sp X.E (R.N R.m) ≃ₗ[X.E] Sp X.E (R.N R.m) :=
  sumE (N_m_succ R) (d.1.liftFr P) (piU H P)
theorem tilFr_isLiftFr (H : TilOk Pr sel mu u) (d : RowPt Pr R sel mu) (P : rowSG Pr sel mu) :
    IsLiftFr (tilQ sel mu u d).1 P (tilFr H d P) :=
  isLiftFr_tilH (N_m_succ R) d H.1 H.2.1 P (liftFr_spec d.2 P) _ rfl
open Classical in

def tilTop (H : TilOk Pr sel mu u) (d : RowPt Pr R sel mu) : TopPt R sel mu u :=
  ⟨((tilQ sel mu u d).res Finset.subset_union_left, fun P => tilFr H d (inQ Pr sel mu P)),
    fun P => (tilFr_isLiftFr H d (inQ Pr sel mu P)).1⟩
variable {Ch} {P : LevFam X.E X.K R.r Pr.vGs}
theorem rowTy_inG (w : Pr.vGs) : rowTy Ch sel mu P (inG sel mu w) = rowTyG Ch P w := LevFam.glue_of_mem _ _ (inG sel mu w) w.2
theorem rowTy_inQ (H : TilOk Pr sel mu u) (w : QE sel (mu : Chr X.F X.E X.K)) :
    rowTy Ch sel mu P (inQ Pr sel mu w) = rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) w :=
  LevFam.glue_of_not _ _ (inQ Pr sel mu w) (Finset.disjoint_right.1 H.2.2 w.2)
theorem row_mem_g (g : (rowTy Ch sel mu P).inv.grp) (w : Pr.vGs) :
    g.1 (inG sel mu w) ∈ (rowTyG Ch P w).H := by
  rw [← rowTy_inG (sel := sel) (mu := mu)]
  exact g.2 (inG sel mu w) (Set.mem_univ _)
theorem row_mem_Q (H : TilOk Pr sel mu u) (g : (rowTy Ch sel mu P).inv.grp) (w : QE sel (mu : Chr X.F X.E X.K)) :
    g.1 (inQ Pr sel mu w) ∈ (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) w).H := by
  rw [← rowTy_inQ (Ch := Ch) (P := P) H]
  exact g.2 (inQ Pr sel mu w) (Set.mem_univ _)
def rowPass (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) (w : rowSG Pr sel mu) : GLint X.E (R.N R.m - 1) w.1 :=
  passFr g.1.1 g.2.1 (liftFr_spec d.2 w) (liftFr_spec (g • d).2 w)
theorem redGL_rowPass (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) (w : rowSG Pr sel mu) :
    redGL _ w.1 (rowPass g d w) = g.2.1 w := redGL_passFr _ _ _ _
theorem rowPass_mem (H : TilOk Pr sel mu u) (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu)
    (w : QE sel (mu : Chr X.F X.E X.K)) : rowPass g d (inQ Pr sel mu w) ∈
      levJ (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) w) := by
  have h := row_mem_Q H g.2 w
  rw [← redGL_rowPass g d] at h
  exact h
def tilEl (H : TilOk Pr sel mu u) {c : ℕ} (hc : 0 < c) (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) :
    FrmG (topLevG Ch P) (topLevQ R sel mu hc) :=
  (extUH (N_m_succ R) g.1,
    ⟨fun w => diagEmb _ (Nat.sub_le _ 1) (g.2.1 (inG sel mu w)),
      fun w _ => (diagEmb_mem_levExt _ _).2 (row_mem_g g.2 w)⟩,
    ⟨fun w => extI (N_m_succ R) w.1 (rowPass g d (inQ Pr sel mu w)),
      fun w _ => integralGLSuccEmbedding_mem_parahoricTimesPrincipalCongruence _ _ _ (rowPass_mem H g d w)⟩)
theorem tilEl_smul (H : TilOk Pr sel mu u) {c : ℕ} (hc : 0 < c) (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) :
    tilEl H hc g d • tilTop H d = tilTop H (g • d) := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · have h := DecoSet.tilH_smul (ST := Pr.vT u) (N_m_succ R) (FormG.incl _ g) d H.1 H.2.1
    apply Subtype.ext
    have h' := congrArg (fun x => Deco.res (Finset.subset_union_left (s₁ := Pr.vGs)) x.1) h
    refine Eq.trans ?_ h'.symm
    ext1
    · rfl
    · rfl
    · funext w x
      exact congrArg (fun A : GL (Fin (R.N R.m)) (𝓞 X.E ⧸ w.1.asIdeal) => A.1.mulVec
        ((tilQ sel mu u d).1.be (inG sel mu w) ((extUH (N_m_succ R) g.1).1.symm x)))
        (extGH_apply (N_m_succ R) g.2.1 (inG sel mu w)).symm
  · funext w
    show (extUH (N_m_succ R) g.1).1 * tilFr H d (inQ Pr sel mu w) *
      ((extI (N_m_succ R) w.1 (rowPass g d (inQ Pr sel mu w)))⁻¹).1 = tilFr H (g • d) (inQ Pr sel mu w)
    rw [← map_inv, extI_val, extUH_val, tilFr, tilFr, ← sumE_mul, ← sumE_mul, one_mul, mul_one]
    have e : g.1.1 * d.1.liftFr (inQ Pr sel mu w) * ((rowPass g d (inQ Pr sel mu w))⁻¹).1 = (g • d).1.liftFr (inQ Pr sel mu w) := by
      show g.1.1 * d.1.liftFr (inQ Pr sel mu w) *
        (((g • d).1.liftFr (inQ Pr sel mu w))⁻¹ * g.1.1 * d.1.liftFr (inQ Pr sel mu w))⁻¹ = _
      group
    rw [e]
theorem tilEl_chr (H : TilOk Pr sel mu u) {c : ℕ} (hc : 0 < c) (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) :
    (topLevG Ch P).chr (tilEl H hc g d).2.1 * (topLevQ R sel mu hc).chr (tilEl H hc g d).2.2 =
      ((rowTy Ch sel mu P).inv.chr g.2)⁻¹ := by
  classical
  have e1 := LevFam.chr_apply (topLevG Ch P) (tilEl H hc g d).2.1
  have e2 : (topLevQ R sel mu hc).chr (tilEl H hc g d).2.2 = _ :=
    piChar_apply (fun w => (topLevQ R sel mu hc w).H) (fun w => (topLevQ R sel mu hc w).lam) (tilEl H hc g d).2.2
  have e3 := LevFam.chr_apply (rowTy Ch sel mu P).inv g.2
  rw [e1, e2, e3, ← Finset.prod_inv_distrib]
  refine Eq.trans ?_ ((Equiv.Finset.union _ _ H.2.2).prod_comp _)
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun w _ => ?_
    refine (levExt_lam _ _ _ (row_mem_g g.2 w) rfl).trans ?_
    exact (lev_lam_congr (rowTy_inG w).symm rfl (row_mem_g g.2 w) (g.2.2 (inG sel mu w) (Set.mem_univ _))).trans (inv_inv _).symm
  · refine Finset.prod_congr rfl fun w _ => ?_
    refine (parahoricTimesPrincipalCongruence_character_eq _ _ hc (rowPass_mem H g d w) (one_mem _) _ (mul_one _).symm).trans ?_
    exact (lev_lam_congr (rowTy_inQ H w).symm (redGL_rowPass g d (inQ Pr sel mu w)) (rowPass_mem H g d w)
      (g.2.2 (inQ Pr sel mu w) (Set.mem_univ _))).trans (inv_inv _).symm
theorem tilEl_rho (H : TilOk Pr sel mu u) {M : ℕ} (c : TopDepth R M) (g : FormG (rowTy Ch sel mu P).inv) (d : RowPt Pr R sel mu) :
    (topGSD W Ch sel mu P u c).ρ (tilEl H c.pos g d) = evRho W Ch sel mu P u g := by
  exact congrArg (fun z : X.Kˣ => (z : X.K) • (colVal W u R.m (Pr.vT u) (rowSG Pr sel mu)).rho (extUH (N_m_succ R) g.1))
    (tilEl_chr H c.pos g d)
variable (Ch P) in

def evTop (H : TilOk Pr sel mu u) {M : ℕ} (c : TopDepth R M) :
    (topGSD W Ch sel mu P u c).EqFun →ₗ[X.K] (evGSD W Ch sel mu P u).EqFun where
  toFun φ := ⟨fun d => φ.1 (tilTop H d), fun g d => by
    have h := φ.2 (tilEl H c.pos g d) (tilTop H d)
    rw [tilEl_rho] at h
    exact (congrArg φ.1 (tilEl_smul H c.pos g d).symm).trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Top
section Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def locTop (m2 : ℕ) (P : rowSG Pr sel mu) (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) (y' : Sp X.E (R.N (m2 + 1))) : X.K :=
  PhiTop Ch mu cst.sharp m2 P.1 (prXp X.E R ∘ₗ y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) *
    ftY sel mu cst P (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y'
def XiTop {u : Pr.Word} (m2 : ℕ) (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : TopPt R sel mu u)
    (x : HomE X.E (R.N (m2 + 1)) (R.N R.m)) : X.K :=
  phiT X.K p.deco.1 p'.deco.1 x *
    ∏ P : rowSG Pr sel mu,
      locTop Ch sel mu cst m2 P (inFr (frsF sel mu p P) (frsF sel mu p' P) x) ((frsF sel mu p P).symm (repY Y))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
open Classical in

def topDegreeKTwo (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : TopPt R sel mu u) :
    (colValF W sel mu u (m2 + 1)).V →ₗ[X.K] (colValF W sel mu u R.m).V :=
  if Y ∈ ybSet sel mu cst p.deco.1.N then
    kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p)
      p'.deco.1.N (frsF sel mu p') (XiTop Ch sel mu cst m2 p Y p')
  else 0
variable {Ch sel mu cst}
end Ker
section Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
  (P : LevFam X.E X.K R.r Pr.vGs) (c : TopDepth R cst.M)
def TopEquiv : Prop :=
  CplEq2 (S := midGSD W sel mu L u m2 b) (S₁ := topGSD W Ch sel mu P u c) (ybCpl W sel mu cst L u m2 b hY) (topDegreeKTwo W Ch sel mu cst T)
def TopEquivOn : Prop :=
  CplEq2On (S := midGSD W sel mu L u m2 b) (S₁ := topGSD W Ch sel mu P u c) (ybCpl W sel mu cst L u m2 b hY) (topDegreeKTwo W Ch sel mu cst T)
variable {W Ch sel mu cst L T b hY P c}
def topCpl (h1 : Cp1Equiv W Ch sel mu cst L T b hY) (h2 : TopEquiv W Ch sel mu cst L T b hY P c) (al : L.β m2) :
    CplKer ((chF W sel mu L u m2).mem al) (midGSD W sel mu L u m2 b) (topGSD W Ch sel mu P u c) (ybCpl W sel mu cst L u m2 b hY) :=
  CplKer.mk (cp1K W Ch sel mu cst L T al) (topDegreeKTwo W Ch sel mu cst T) (h1 al) h2
open Classical in

def matFam (hM : MatEquiv W Ch sel mu cst L T) : KerFam (chF W sel mu L u) := fun i al be =>
  if h : i < m2 then ClsKer.mk (matK W Ch sel mu cst L T i al be) (hM i h al be) else zeroKer _ _
def colTop (hM : MatEquiv W Ch sel mu cst L T) (h1 : Cp1Equiv W Ch sel mu cst L T b hY) (h2 : TopEquiv W Ch sel mu cst L T b hY P c)
    (hF : ∀ j, (chF W sel mu L u j).Ok) {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2) :
    MfV W Ch u →ₗ[X.K] (topGSD W Ch sel mu P u c).EqFun :=
  colCpl (matFam hM) hF m2 (topCpl h1 h2) (hF (m2 + 1) b) ∘ₗ startC hL u
end Col
section Checks
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
instance (u : Pr.Word) : Nonempty (TopPt R sel mu u) :=
  haveI : NeZero (R.N R.m) := ⟨(R.N_pos _).ne'⟩
  ⟨DecoF.base _ _ _ _ _⟩
example (hPr : Pr.Ok) (u : Pr.Word) : TilOk Pr sel (mu0 X.F X.E X.K S) u :=
  tilOk_of hPr u fun P hP => by
    rw [twistPrimes_trivialTuple_empty] at hP
    simp at hP
example (R : Ranks) (h : R.m = 2) : (default : TopDepth R 1).1 = 9 ∧ (default : TopDepth R 5).1 = 14 := by
  constructor
  · show max (4 * R.m + 1) (2 * R.m + 2 * 1) = 9
    rw [h]; rfl
  · show max (4 * R.m + 1) (2 * R.m + 2 * 5) = 14
    rw [h]; rfl
end Checks
end GlobalTheory.TopStep


