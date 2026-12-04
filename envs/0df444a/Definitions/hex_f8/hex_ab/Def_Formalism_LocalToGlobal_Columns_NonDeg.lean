-- Prove2me | Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
-- name    : Formalism_LocalToGlobal_Columns_NonDeg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T12:21:35.908769+00:00
-- url     : https://prove2.me/theorems/f8abeed9-979b-5523-8ebd-9bfcf39a2dfa
-- title:
--   Non Deg
-- statement:
--   Definitions and structural lemmas for Non Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_2c.hex_21.Thm_Formalism_L2_Col_Primes_PiGCong_g_cong
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_a8.hex_7a.Thm_Formalism_L2_Col_card_divs_of_norm
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Col_chars_at
import Theorems.hex_9d.hex_e0.Thm_Formalism_L2_Col_chi_at
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_Col_conj_norm
import Theorems.hex_79.hex_f7.Thm_Formalism_L2_Col_exists_addChar_ne
import Theorems.hex_79.hex_e2.Thm_Formalism_L2_Col_exists_faithful
import Theorems.hex_21.hex_c3.Thm_Formalism_L2_Col_gauss_Kq
import Theorems.hex_5a.hex_a4.Thm_Formalism_L2_Col_gauss_f
import Theorems.hex_69.hex_48.Thm_Formalism_L2_Col_gauss_rank
import Theorems.hex_13.hex_a6.Thm_Formalism_L2_Col_gz_cop
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_Col_gz_norm
import Theorems.hex_8f.hex_f4.Thm_Formalism_L2_Col_hasEnoughRoots
import Theorems.hex_83.hex_e4.Thm_Formalism_L2_Col_norm_divs_of_norm
import Theorems.hex_41.hex_fb.Thm_Formalism_L2_DIV_fin_adjoin
import Theorems.hex_5b.hex_87.Thm_Formalism_L2_DIV_finite_pow_eq
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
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
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section TBig
variable {X : Fields} {Pr : Primes X}
end TBig
section Gen
open GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
end Gen
section ColsRam
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end ColsRam
section Delta
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
end Delta
section ColsUD
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end ColsUD
section SeenEx
variable {X : Fields} {Pr : Primes X}
end SeenEx
section Pos
open ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
def GSD.pairEmb (σ : K →+* ℂ) (x y : S.V) : ℂ :=
  ∑ i, ∑ j, starRingEnd ℂ (σ (S.bV.repr x i)) * σ (S.gramV i j) * σ (S.bV.repr y j)
def GSD.ipEmb (h : S.Ok) (σ : K →+* ℂ) (φ ψ : S.D → S.V) : ℂ :=
  letI : Fintype S.Cl := h.fintypeCl
  ∑ c : S.Cl, (((S.toCSD h).wt c : ℕ) : ℂ)⁻¹ * S.pairEmb σ (φ (S.outSec.rep c)) (ψ (S.outSec.rep c))
end Pos
section ColPos
open ComplexOrder
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end ColPos
section LatGen
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
end LatGen
section ColLat
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end ColLat
section Cert
def ndPowMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, a, e => (if e % 2 = 1 then a else 1) * ndPowMod m f (a * a % m) (e / 2) % m
theorem ndPowMod_spec (m : ℕ) : ∀ f a e : ℕ, e < 2 ^ f → ndPowMod m f a e ≡ a ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro a e he
    have : e = 0 := by simpa using he
    subst this
    simp only [ndPowMod, pow_zero]
    exact Nat.ModEq.refl _
  | succ f ih =>
    intro a e he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have h1 := ih (a * a % m) (e / 2) he2
    have h2 : (a * a % m) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
    have h3 : a ^ e = (if e % 2 = 1 then a else 1) * (a * a) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul]
      split_ifs with h
      · simp [h, sq]
      · have h0 : e % 2 = 0 := by omega
        simp [h0, sq]
    rw [h3]
    simp only [ndPowMod]
    exact (Nat.mod_modEq _ _).trans ((h1.trans h2).mul_left _)
theorem ndPowMod_zmod (m f a e c : ℕ) (he : e < 2 ^ f) (hc : ndPowMod m f a e = c) :
    ((a : ℕ) : ZMod m) ^ e = ((c : ℕ) : ZMod m) := by
  rw [← Nat.cast_pow, ← hc]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (ndPowMod_spec m f a e he)).symm
theorem prime_seven_hundred_trillion_example_lemma : ∀ e c : ℕ, e < 2 ^ 50 → ndPowMod 763521676554817 50 5 e = c →
    (5 : ZMod 763521676554817) ^ e = (c : ZMod 763521676554817) := by
  intro e c he hc
  have := ndPowMod_zmod 763521676554817 50 5 e c he hc
  simpa using this
theorem prime_seven_hundred_trillion_example_lemma_2 : (5 : ZMod 763521676554817) ^ 763521676554816 = 1 :=
  (prime_seven_hundred_trillion_example_lemma 763521676554816 1 (by norm_num) (by decide)).trans Nat.cast_one
theorem prime_seven_hundred_trillion_example_lemma_3 : (5 : ZMod 763521676554817) ^ 381760838277408 ≠ 1 := by
  rw [prime_seven_hundred_trillion_example_lemma 381760838277408 763521676554816 (by norm_num) (by decide)]
  intro h
  have h' := (ZMod.natCast_eq_natCast_iff' 763521676554816 1 763521676554817).mp (h.trans Nat.cast_one.symm)
  norm_num at h'
theorem prime_seven_hundred_trillion_example_lemma_4 : (5 : ZMod 763521676554817) ^ 254507225518272 ≠ 1 := by
  rw [prime_seven_hundred_trillion_example_lemma 254507225518272 381849785353851 (by norm_num) (by decide)]
  intro h
  have h' := (ZMod.natCast_eq_natCast_iff' 381849785353851 1 763521676554817).mp (h.trans Nat.cast_one.symm)
  norm_num at h'
theorem prime_seven_hundred_trillion_example_lemma_5 : (5 : ZMod 763521676554817) ^ 26328333674304 ≠ 1 := by
  rw [prime_seven_hundred_trillion_example_lemma 26328333674304 635982050010579 (by norm_num) (by decide)]
  intro h
  have h' := (ZMod.natCast_eq_natCast_iff' 635982050010579 1 763521676554817).mp (h.trans Nat.cast_one.symm)
  norm_num at h'
theorem prime_seven_hundred_trillion_example_lemma_6 : (5 : ZMod 763521676554817) ^ 20635720987968 ≠ 1 := by
  rw [prime_seven_hundred_trillion_example_lemma 20635720987968 699479234267360 (by norm_num) (by decide)]
  intro h
  have h' := (ZMod.natCast_eq_natCast_iff' 699479234267360 1 763521676554817).mp (h.trans Nat.cast_one.symm)
  norm_num at h'
theorem prime_seven_hundred_trillion_example : Nat.Prime 763521676554817 := by
  refine lucas_primality 763521676554817 5 prime_seven_hundred_trillion_example_lemma_2 ?_
  intro q hq hqd
  have hq' : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 37 := by
    have hqd' : q ∣ 2 ^ 6 * 3 ^ 2 * 29 ^ 4 * 37 ^ 4 := by
      have e : (763521676554817 - 1 : ℕ) = 2 ^ 6 * 3 ^ 2 * 29 ^ 4 * 37 ^ 4 := by norm_num
      rwa [e] at hqd
    rcases (Nat.Prime.dvd_mul hq).mp hqd' with h | h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    · right; left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    · right; right; left
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    · right; right; right
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
  rcases hq' with rfl | rfl | rfl | rfl
  · exact prime_seven_hundred_trillion_example_lemma_3
  · exact prime_seven_hundred_trillion_example_lemma_4
  · exact prime_seven_hundred_trillion_example_lemma_5
  · exact prime_seven_hundred_trillion_example_lemma_6
end Cert
section GaussInst
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
theorem gaussChars_of (Pr : Primes (gaussFields ι LL hE)) (hPr : Pr.Ok) {N : ℕ} (hN : 0 < N) (h1 : ∀ i, Pr.g i ∣ N)
    (h2 : ∀ i, Pr.g i - 1 ∣ N) (h3 : ∀ i, Pr.g i ≠ 2) (h4 : ∀ i, (2 : ZMod (Pr.g i)) ^ 2 ≠ 2 ^ 4) (hLL : cycQ N ≤ LL) :
    ∃ Ch : Chars (gaussFields ι LL hE) Pr 2, Ch.Ok := by
  classical
  have hi : ∀ w : {w // w ∈ Pr.vGs}, ∃ i, w.1 ∈ Pr.vG i := by
    intro w
    have hw := w.2
    unfold Primes.vGs at hw
    rcases Finset.mem_union.1 hw with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have key : ∀ w : {w // w ∈ Pr.vGs},
      ∃ ψ : AddChar (𝓞 (gaussFields ι LL hE).E ⧸ w.1.asIdeal) (CoF ι LL), ψ ≠ 1 := by
    intro w
    obtain ⟨i, hw⟩ := hi w
    exact (chars_at ι LL hE w.1 hN (hPr.g_prime i) (h3 i) (hPr.vG_norm i w.1 hw) (h1 i) (h2 i) hLL).1
  have hf : ∀ i, ∃ φ : (ZMod (Pr.g i))ˣ →* (CoF ι LL)ˣ, Function.Injective φ := by
    intro i
    have : Fact (Pr.g i).Prime := ⟨hPr.g_prime i⟩
    have hex : Monoid.exponent (ZMod (Pr.g i))ˣ ∣ N := by
      refine dvd_trans ?_ (h2 i)
      rw [← ZMod.card_units (Pr.g i)]
      exact Group.exponent_dvd_card
    have := hasEnoughRoots ι LL hN hex hLL
    exact exists_faithful _ _
  let om : ∀ q : ℕ, (ZMod q)ˣ →* (CoF ι LL)ˣ := fun q =>
    if h : ∃ φ : (ZMod q)ˣ →* (CoF ι LL)ˣ, Function.Injective φ then h.choose else 1
  have hom : ∀ i, Function.Injective (om (Pr.g i)) := by
    intro i
    have e : om (Pr.g i) = (hf i).choose := dif_pos (hf i)
    rw [e]
    exact (hf i).choose_spec
  have keyχ : ∀ w : {w // w ∈ Pr.vGs},
      ∃ χ : Fin 2 → ((𝓞 (gaussFields ι LL hE).E ⧸ w.1.asIdeal)ˣ →* (CoF ι LL)ˣ), Function.Injective χ ∧
        ∀ q : ℕ, Ideal.absNorm w.1.asIdeal = q → ∀ (j : Fin 2) (a : (ZMod q)ˣ)
          (x : (𝓞 (gaussFields ι LL hE).E ⧸ w.1.asIdeal)ˣ),
          (x : 𝓞 (gaussFields ι LL hE).E ⧸ w.1.asIdeal) =
            (((a : ZMod q).val : ℕ) : 𝓞 (gaussFields ι LL hE).E ⧸ w.1.asIdeal) →
          χ j x = om q a ^ (2 * (j.1 + 1)) := by
    intro w
    obtain ⟨i, hw⟩ := hi w
    exact chi_at ι LL hE w.1 (hPr.g_prime i) (hPr.vG_norm i w.1 hw)
      ((Nat.coprime_primes Nat.prime_two (hPr.g_prime i)).2 (h3 i).symm) (h4 i) om (hom i)
  have one : ∀ (i : Fin 2) (w w' : {w // w ∈ Pr.vGs}), w.1 ∈ Pr.vG i → w'.1 ∈ Pr.vG i → w = w' := by
    intro i w w' hw hw'
    obtain ⟨P, hP⟩ := Finset.card_eq_one.1 ((hPr.vG_card i).trans (gauss_f ι LL hE))
    rw [hP, Finset.mem_singleton] at hw hw'
    exact Subtype.ext (hw.trans hw'.symm)
  choose ψ hψ using key
  choose χ hχ using keyχ
  refine ⟨{ psi0 := ψ, chi := fun j w => χ w j, muVal := fun _ _ => 1, etaVal := fun _ => 1 },
    hψ, fun w => (hχ w).1, ?_, ?_, ?_⟩
  · intro i w w' hw hw' j a x x' hx hx'
    obtain rfl : w = w' := one i w w' hw hw'
    obtain rfl : x = x' := Units.ext (hx.trans hx'.symm)
    rfl
  · intro i w w' hw hw' a
    obtain rfl : w = w' := one i w w' hw hw'
    rfl
  · intro i
    exact ⟨om _, hom i, fun w hw j a x hx => (hχ w).2 _ (hPr.vG_norm i w.1 hw) j a x hx⟩
theorem gaussCharT_of (Pr : Primes (gaussFields ι LL hE)) (hPr : Pr.Ok) {N : ℕ} (hN : 0 < N) (hd : ∀ u, Pr.T u ∣ N)
    (hLL : cycQ N ≤ LL) : ∃ Ps : CharT (gaussFields ι LL hE) Pr, Ps.Ok := by
  classical
  have key : ∀ (u : Pr.Word) (P : {P // P ∈ Pr.vT u}),
      ∃ ψ : AddChar (𝓞 (gaussFields ι LL hE).E ⧸ P.1.asIdeal) (CoF ι LL), ψ ≠ 1 := by
    intro u P
    have hfin : Finite (𝓞 (gaussFields ι LL hE).E ⧸ P.1.asIdeal) :=
      Ideal.finiteQuotientOfFreeOfNeBot P.1.asIdeal P.1.ne_bot
    let _ : Field (𝓞 (gaussFields ι LL hE).E ⧸ P.1.asIdeal) := Ideal.Quotient.field P.1.asIdeal
    have hcard : Nat.card (𝓞 (gaussFields ι LL hE).E ⧸ P.1.asIdeal) = Pr.T u := by
      rw [← hPr.vT_norm u P.1 P.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hex : Monoid.exponent (Multiplicative (𝓞 (gaussFields ι LL hE).E ⧸ P.1.asIdeal)) ∣ N := by
      refine dvd_trans ?_ (hd u)
      rw [← hcard]
      exact Group.exponent_dvd_nat_card
    have := hasEnoughRoots ι LL hN hex hLL
    exact exists_addChar_ne
  choose ψ hψ using key
  refine ⟨⟨ψ⟩, hψ, ?_⟩
  intro u P P' a
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.1 ((hPr.vT_card u).trans (gauss_f ι LL hE))
  have h1 : P.1 = Q := Finset.mem_singleton.1 (hQ ▸ P.2)
  have h2 : P'.1 = Q := Finset.mem_singleton.1 (hQ ▸ P'.2)
  obtain rfl : P = P' := Subtype.ext (h1.trans h2.symm)
  rfl
def gaussianPrimesLarge : Primes (gaussFields ι LL hE) where
  cond := 4
  g := ![29, 37]
  piG := ![gz ι LL hE 5 2, gz ι LL hE 6 1]
  Word := Unit
  T := fun _ => 763521676554817
  piT := fun _ => gz ι LL hE 1 27631896
theorem gaussianPrimesLarge_ok : (gaussianPrimesLarge ι LL hE).Ok := by
  have n0 := gz_norm ι LL hE 5 2 29 (by norm_num)
  have n1 := gz_norm ι LL hE 6 1 37 (by norm_num)
  have nT := gz_norm ι LL hE 1 27631896 763521676554817 (by norm_num)
  have p0 : Nat.Prime 29 := by norm_num
  have p1 : Nat.Prime 37 := by norm_num
  have hr := gauss_rank ι LL hE
  have hf := gauss_f ι LL hE
  exact
    { g_prime := Fin.forall_fin_two.2 ⟨p0, p1⟩
      piG_Kq := fun _ => gauss_Kq ι LL hE _
      piG_norm := Fin.forall_fin_two.2 ⟨n0, n1⟩
      piG_cop := Fin.forall_fin_two.2 ⟨gz_cop ι LL hE 5 2 3 (-1) (by norm_num), gz_cop ι LL hE 6 1 (-3) 1 (by norm_num)⟩
      vG_card := Fin.forall_fin_two.2
        ⟨(card_divs_of_norm _ hr p0 (conj_norm _ n0)).trans hf.symm, (card_divs_of_norm _ hr p1 (conj_norm _ n1)).trans hf.symm⟩
      vG_norm := Fin.forall_fin_two.2
        ⟨norm_divs_of_norm _ hr p0 (conj_norm _ n0), norm_divs_of_norm _ hr p1 (conj_norm _ n1)⟩
      g_cong := Fin.forall_fin_two.2 ⟨(by decide : 29 ≡ 1 [MOD 4]), (by decide : 37 ≡ 1 [MOD 4])⟩
      g_ne := (by decide : (29 : ℕ) ≠ 37)
      T_prime := fun _ => prime_seven_hundred_trillion_example
      piT_Kq := fun _ => gauss_Kq ι LL hE _
      piT_norm := fun _ => nT
      piT_cop := fun _ => gz_cop ι LL hE 1 27631896 (-381760838277408) 1 (by norm_num)
      vT_card := fun _ => (card_divs_of_norm _ hr prime_seven_hundred_trillion_example nT).trans hf.symm
      vT_norm := fun _ => norm_divs_of_norm _ hr prime_seven_hundred_trillion_example nT
      piT_cong := fun _ => by
        have e : (gaussianPrimesLarge ι LL hE).cond * ((gaussianPrimesLarge ι LL hE).g 0 * (gaussianPrimesLarge ι LL hE).g 1) ^ 2 = 4605316 := by
          show 4 * (29 * 37) ^ 2 = 4605316
          norm_num
        rw [e]
        refine ⟨gz ι LL hE 0 6, ?_⟩
        show gz ι LL hE 1 27631896 - 1 = _
        unfold gz
        push_cast
        ring
      T_ne_g := fun _ => Fin.forall_fin_two.2
        ⟨(by norm_num : (763521676554817 : ℕ) ≠ 29), (by norm_num : (763521676554817 : ℕ) ≠ 37)⟩ }
end GaussInst
def exampleTopWeights (X : Fields) (Word : Type) : Wts X Word Examples₂.R0 where
  row := fun _ => RowPar.of Examples₂.hc0
  hc := fun _ _ => Examples₂.hc0
  tops := Finset.univ
def ndN : ℕ := 4 * 51613301813429074383
theorem ndN_pos : 0 < ndN := by
  unfold ndN
  norm_num
theorem gaussianRationals_le_cyclotomic_four_mul (M : ℕ) : KQ 1 ≤ cycQ (4 * M) := by
  unfold KQ sqQ cycQ
  apply IntermediateField.adjoin.mono
  intro z hz
  have h : z ^ 2 = -1 := by
    have h1 : z ^ 2 = ((-((1 : ℕ) : ℤ) : ℤ) : Qb) := hz
    rw [h1]; simp
  show z ^ (4 * M) = 1
  rw [show 4 * M = 2 * (2 * M) by ring, pow_mul, h, pow_mul]
  simp
theorem gaussianRationals_le_cyclotomic_level : KQ 1 ≤ cycQ ndN := by
  exact gaussianRationals_le_cyclotomic_four_mul 51613301813429074383
instance fin_cycNd : FiniteDimensional ℚ (cycQ ndN) := fin_adjoin (finite_pow_eq ndN ndN_pos 1)
instance normal_cycNd : Normal ℚ (cycQ ndN) := normal_adjoin fun s x hx => by
  show (s x) ^ ndN = 1
  rw [← map_pow, show x ^ ndN = 1 from hx, map_one]
def ndIota : Qb →+* ℂ :=
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom
def ndX : Fields := gaussFields ndIota (cycQ ndN) gaussianRationals_le_cyclotomic_level
def ndPr : Primes ndX := gaussianPrimesLarge ndIota (cycQ ndN) gaussianRationals_le_cyclotomic_level
def ndW : Wts ndX ndPr.Word Examples₂.R0 := exampleTopWeights _ _
theorem ndPr_ok : ndPr.Ok := gaussianPrimesLarge_ok ndIota (cycQ ndN) gaussianRationals_le_cyclotomic_level
theorem ndCh_exists : ∃ Ch : Chars ndX ndPr Examples₂.R0.m, Ch.Ok :=
  gaussChars_of ndIota (cycQ ndN) gaussianRationals_le_cyclotomic_level _ ndPr_ok ndN_pos
    (Fin.forall_fin_two.2 ⟨(by unfold ndN; norm_num : 29 ∣ ndN), (by unfold ndN; norm_num : 37 ∣ ndN)⟩)
    (Fin.forall_fin_two.2 ⟨(by unfold ndN; norm_num : 29 - 1 ∣ ndN), (by unfold ndN; norm_num : 37 - 1 ∣ ndN)⟩)
    (Fin.forall_fin_two.2 ⟨(by norm_num : (29 : ℕ) ≠ 2), (by norm_num : (37 : ℕ) ≠ 2)⟩)
    (Fin.forall_fin_two.2 ⟨(by decide : (2 : ZMod 29) ^ 2 ≠ 2 ^ 4), (by decide : (2 : ZMod 37) ^ 2 ≠ 2 ^ 4)⟩) le_rfl
theorem ndPs_exists : ∃ Ps : CharT ndX ndPr, Ps.Ok :=
  gaussCharT_of ndIota (cycQ ndN) gaussianRationals_le_cyclotomic_level _ ndPr_ok ndN_pos
    (fun _ => (by unfold ndN; norm_num : 763521676554817 ∣ ndN)) le_rfl
def ndCh : Chars ndX ndPr Examples₂.R0.m := ndCh_exists.choose
def ndPs : CharT ndX ndPr := ndPs_exists.choose
section OfSizes
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end OfSizes
section InstThms
open ComplexOrder
end InstThms
end Formalism.L2.Col


