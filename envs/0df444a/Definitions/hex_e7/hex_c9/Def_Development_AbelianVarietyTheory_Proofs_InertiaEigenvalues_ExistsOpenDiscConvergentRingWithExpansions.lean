-- Prove2me | Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:16:52.865646+00:00
-- url     : https://prove2.me/theorems/e7c95b2c-9d71-5c5f-9e6d-0a08c00394cc
-- title:
--   Exists Open Disc Convergent Ring With Expansions
-- statement:
--   Definitions and structural lemmas for Exists Open Disc Convergent Ring With Expansions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_aa.Thm_GlobalTheory_HWL_Disc_Ev_add
import Theorems.hex_3f.hex_31.Thm_GlobalTheory_HWL_Disc_Ev_mul
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_HWL_Disc_SC_add
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_HWL_Disc_SC_mul
import Theorems.hex_ee.hex_c4.Thm_GlobalTheory_HWL_Disc_ev_coe
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_HWL_Disc_sc_coe
import Theorems.hex_17.hex_67.Thm_GlobalTheory_HWL_conv_expansion
import Theorems.hex_e6.hex_49.Thm_GlobalTheory_HWL_conv_iff_sc
import Theorems.hex_4d.hex_64.Thm_GlobalTheory_HWL_isExp_iff_ev
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_HWL_norm_integer_le_one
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
namespace GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
theorem norm_sub_one_lt {ζ : ↥LL.1} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) : ‖((ζ : Om l)) - 1‖ < 1 := by
  obtain ⟨j, hj⟩ := h
  have hl : l.Prime := Fact.out
  have hint : IsIntegral ℤ_[l] ζ :=
    IsIntegral.of_pow (pow_pos hl.pos j) (by rw [hj.pow_eq_one]; exact isIntegral_one)
  set z : ↥(OL LL) := ⟨ζ, hint⟩ with hz
  obtain ⟨r, hr⟩ : ∃ r : ↥(OL LL), ((z - 1) + 1) ^ l ^ j = (z - 1) ^ l ^ j + 1 ^ l ^ j + (l : ↥(OL LL)) * r := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hl (z - 1) 1 j
    exact ⟨_, by rw [hr, mul_assoc, mul_assoc]⟩
  have h1 := congrArg (algebraMap ↥(OL LL) ↥LL.1) hr
  have hzz : algebraMap ↥(OL LL) ↥LL.1 z = ζ := rfl
  simp only [sub_add_cancel, map_pow, map_add, map_mul, map_sub, map_one, map_natCast, hzz, hj.pow_eq_one,
    one_pow] at h1
  have h2 : (ζ - 1) ^ l ^ j = -((l : ↥LL.1) * algebraMap ↥(OL LL) ↥LL.1 r) := by linear_combination -h1
  have h3 : ‖(l : ↥LL.1)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ↥LL.1), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h4 : ‖ζ - 1‖ ^ l ^ j < 1 := by
    rw [← norm_pow, h2, norm_neg, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h3 (norm_integer_le_one r)
  exact lt_of_pow_lt_pow_left₀ (l ^ j) zero_le_one (by rwa [one_pow])
theorem prim_of_pow {ζ : ↥LL.1} {j : ℕ} (h : ζ ^ l ^ j = 1) : ∃ k : ℕ, IsPrimitiveRoot ζ (l ^ k) := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 (orderOf_dvd_of_pow_eq_one h)
  exact ⟨k, hk ▸ IsPrimitiveRoot.orderOf ζ⟩
theorem prim_one : ∃ k : ℕ, IsPrimitiveRoot (1 : ↥LL.1) (l ^ k) := prim_of_pow (j := 0) (one_pow _)
open Classical in

def pt (ζ : ↥LL.1) : ↥LL.1 := if ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) then ζ else 1
theorem pt_of {ζ : ↥LL.1} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) : pt ζ = ζ := if_pos h
theorem pt_of_not {ζ : ↥LL.1} (h : ¬ ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) : pt ζ = 1 := if_neg h
theorem prim_pt (ζ : ↥LL.1) : ∃ j : ℕ, IsPrimitiveRoot (pt ζ) (l ^ j) := by
  by_cases h : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)
  · rwa [pt_of h]
  · rw [pt_of_not h]; exact prim_one
theorem isExp_unique {ζ : ↥LL.1} {a e f : PowerSeries ↥LL.1} (he : IsExp ζ a e) (hf : IsExp ζ a f) : e = f :=
  PowerSeries.ext fun k => Subtype.ext (tendsto_nhds_unique (he k) (hf k))
theorem conv_coe (p : Polynomial ↥LL.1) : Conv (p : PowerSeries ↥LL.1) := (conv_iff_sc _).2 (GlobalTheory.HWL.Disc.sc_coe p)
theorem conv_C (c : ↥LL.1) : Conv (PowerSeries.C c) := by simpa using conv_coe (Polynomial.C c)
theorem isExp_C {ζ : ↥LL.1} (hζ : ‖((ζ : Om l)) - 1‖ < 1) (c : ↥LL.1) :
    IsExp ζ (PowerSeries.C c) (PowerSeries.C c) := by
  rw [isExp_iff_ev hζ (conv_C c)]
  simpa using GlobalTheory.HWL.Disc.ev_coe (PowerSeries.C ζ * PowerSeries.exp ↥LL.1 - 1) (Polynomial.C c)
def convAlg (LL : FinExt l) (n : ℕ) : Subalgebra ↥LL.1 (LetA ↥LL.1 n) where
  carrier := {a | ∀ i, Conv (a i)}
  mul_mem' ha hb i := (conv_iff_sc _).2 (((conv_iff_sc _).1 (ha i)).mul ((conv_iff_sc _).1 (hb i)))
  add_mem' ha hb i := (conv_iff_sc _).2 (((conv_iff_sc _).1 (ha i)).add ((conv_iff_sc _).1 (hb i)))
  algebraMap_mem' c _ := conv_C c
variable {n : ℕ}
def exFun (i : ZMod n) (ζ : ↥LL.1) (f : ↥(convAlg LL n)) : PowerSeries ↥LL.1 :=
  ((conv_expansion l LL (pt ζ) (norm_sub_one_lt (prim_pt ζ))).1 (f.1 i) (f.2 i)).exists.choose
theorem exFun_spec (i : ZMod n) (ζ : ↥LL.1) (f : ↥(convAlg LL n)) : IsExp (pt ζ) (f.1 i) (exFun i ζ f) :=
  ((conv_expansion l LL (pt ζ) (norm_sub_one_lt (prim_pt ζ))).1 (f.1 i) (f.2 i)).exists.choose_spec
def exAlg (i : ZMod n) (ζ : ↥LL.1) : ↥(convAlg LL n) →ₐ[↥LL.1] PowerSeries ↥LL.1 where
  toFun := exFun i ζ
  map_one' := isExp_unique (exFun_spec i ζ 1) (by simpa using isExp_C (norm_sub_one_lt (prim_pt ζ)) 1)
  map_zero' := isExp_unique (exFun_spec i ζ 0) (by simpa using isExp_C (norm_sub_one_lt (prim_pt ζ)) 0)
  map_mul' a b := isExp_unique (exFun_spec i ζ _)
    ((conv_expansion l LL (pt ζ) (norm_sub_one_lt (prim_pt ζ))).2.1 _ _ _ _ (a.2 i) (b.2 i)
      (exFun_spec i ζ a) (exFun_spec i ζ b)).2.2.2
  map_add' a b := isExp_unique (exFun_spec i ζ _)
    ((conv_expansion l LL (pt ζ) (norm_sub_one_lt (prim_pt ζ))).2.1 _ _ _ _ (a.2 i) (b.2 i)
      (exFun_spec i ζ a) (exFun_spec i ζ b)).2.2.1
  commutes' c := isExp_unique (exFun_spec i ζ _) (isExp_C (norm_sub_one_lt (prim_pt ζ)) c)
def evalAlg {S : Type} [CommRing S] [Algebra ↥LL.1 S] (J : LetA ↥LL.1 n → S)
    (hadd : ∀ a b, (∀ i, Conv (a i)) → (∀ i, Conv (b i)) → J (a + b) = J a + J b)
    (hmul : ∀ a b, (∀ i, Conv (a i)) → (∀ i, Conv (b i)) → J (a * b) = J a * J b)
    (hsmul : ∀ (c : ↥LL.1) a, (∀ i, Conv (a i)) → J (c • a) = c • J a) (hone : J 1 = 1) :
    ↥(convAlg LL n) →ₐ[↥LL.1] S :=
  AlgHom.ofLinearMap
    { toFun := fun a => J a.1
      map_add' := fun a b => hadd _ _ a.2 b.2
      map_smul' := fun c a => hsmul c _ a.2 } hone fun a b => hmul _ _ a.2 b.2
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
abbrev LevExp (R : WSer Γ) : Prop :=
  ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) →
    ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), IsExp ζ (toLL a i) (R.lev i ζ a)
end GlobalTheory.HWL.Cmp.OpenDisc


