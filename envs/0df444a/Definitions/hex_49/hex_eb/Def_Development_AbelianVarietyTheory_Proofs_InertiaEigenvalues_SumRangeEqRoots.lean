-- Prove2me | Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:42:36.473433+00:00
-- url     : https://prove2.me/theorems/49eb544c-14e9-4d89-b045-34e8979d2606
-- title:
--   Sum Range Eq Roots
-- statement:
--   Definitions and structural lemmas for Sum Range Eq Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_e6.Thm_GlobalTheory_FixedMemRange_main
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
abbrev KK (g d : ℕ) [Fact g.Prime] : Type := GaloisField g d
def emb (g d : ℕ) [Fact g.Prime] : KK g d →ₐ[ZMod g] Fbar g := IsAlgClosed.lift
instance (g d : ℕ) [Fact g.Prime] : Fintype (KK g d) := Fintype.ofFinite _
theorem emb_injective (d : ℕ) : Function.Injective (emb g d) := (emb g d).toRingHom.injective
theorem card_KK {d : ℕ} (hd : 0 < d) : Fintype.card (KK g d) = g ^ d := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card g d hd.ne']
theorem N_pos' {d : ℕ} (hd : 0 < d) : 0 < g ^ d - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' hg.out.one_lt)
theorem exists_emb_eq {d : ℕ} (hd : 0 < d) {w : Fbar g} (hw : w ^ g ^ d = w) : ∃ k, emb g d k = w := by
  first
  | exact @_root_.GlobalTheory.FixedMemRange.main
  | exact _root_.GlobalTheory.FixedMemRange.main
  | (apply _root_.GlobalTheory.FixedMemRange.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.FixedMemRange.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FixedMemRange.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FixedMemRange.main ..)
theorem gen_prim (L : LabelDatum g) {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (L.gen d) (g ^ d - 1) :=
  L.gen_order d hd ▸ IsPrimitiveRoot.orderOf _
theorem pow_self_of {d : ℕ} {w : Fbar g} (hw : w ^ (g ^ d - 1) = 1) : w ^ g ^ d = w := by
  have e : g ^ d = g ^ d - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hg.out.pos)).symm
  rw [e, pow_succ, hw, one_mul]
theorem ne_zero_of {d : ℕ} (hd : 0 < d) {w : Fbar g} (hw : w ^ (g ^ d - 1) = 1) : w ≠ 0 := by
  rintro rfl
  rw [zero_pow (N_pos' hd).ne'] at hw
  exact zero_ne_one hw
theorem exists_unit_gen (L : LabelDatum g) {d : ℕ} (hd : 0 < d) :
    ∃ u : (KK g d)ˣ, emb g d u = L.gen d ∧ ∀ k : (KK g d)ˣ, ∃ n : ℕ, k = u ^ n := by
  have hp := gen_prim L hd
  obtain ⟨k0, hk0⟩ := exists_emb_eq hd (pow_self_of (hp.pow_eq_one))
  have hk0' : k0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hk0
    exact ne_zero_of hd hp.pow_eq_one hk0.symm
  refine ⟨Units.mk0 k0 hk0', hk0, fun k => ?_⟩
  haveI : NeZero (g ^ d - 1) := ⟨(N_pos' hd).ne'⟩
  have h1 : (emb g d k) ^ (g ^ d - 1) = 1 := by
    rw [← map_pow, ← card_KK hd, FiniteField.pow_card_sub_one_eq_one _ k.ne_zero, map_one]
  obtain ⟨n, -, hn⟩ := hp.eq_pow_of_pow_eq_one h1
  refine ⟨n, Units.ext ((emb_injective d) ?_)⟩
  have e : ((Units.mk0 k0 hk0' ^ n : (KK g d)ˣ) : KK g d) = k0 ^ n := by simp
  rw [e, map_pow, hk0, hn]
def uu (L : LabelDatum g) {d : ℕ} (hd : 0 < d) : (KK g d)ˣ := (exists_unit_gen L hd).choose
theorem emb_uu (L : LabelDatum g) {d : ℕ} (hd : 0 < d) : emb g d (uu L hd) = L.gen d :=
  (exists_unit_gen L hd).choose_spec.1
theorem uu_pow (L : LabelDatum g) {d : ℕ} (hd : 0 < d) (k : (KK g d)ˣ) : ∃ n : ℕ, k = uu L hd ^ n :=
  (exists_unit_gen L hd).choose_spec.2 k
theorem mem_zpowers_uu (L : LabelDatum g) {d : ℕ} (hd : 0 < d) (k : (KK g d)ˣ) :
    k ∈ Subgroup.zpowers (uu L hd) := by
  obtain ⟨n, rfl⟩ := uu_pow L hd k
  exact Subgroup.npow_mem_zpowers _ n
theorem orderOf_uu (L : LabelDatum g) {d : ℕ} (hd : 0 < d) : orderOf (uu L hd) = g ^ d - 1 := by
  let f : (KK g d)ˣ →* Fbar g := (emb g d).toMonoidHom.comp (Units.coeHom _)
  have hf : Function.Injective f := fun a b h => Units.ext ((emb_injective d) h)
  rw [← orderOf_injective f hf, ← L.gen_order d hd]
  exact congrArg orderOf (emb_uu L hd)
theorem teich_ne (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) :
    L.teich x ≠ 0 := by
  intro h
  have h2 : L.teich (x ^ (g ^ d - 1)) = 0 := by rw [map_pow, h, zero_pow (N_pos' hd).ne']
  rw [hx, map_one] at h2
  exact one_ne_zero h2
def tu (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) : ℂˣ :=
  Units.mk0 (L.teich x) (teich_ne L hd hx)
theorem orderOf_tu_dvd (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) :
    orderOf (tu L hd hx) ∣ orderOf (uu L hd) := by
  rw [orderOf_uu]
  refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, tu, Units.val_mk0, ← map_pow, hx, map_one, Units.val_one]
def theta (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) :
    (KK g d)ˣ →* ℂˣ :=
  monoidHomOfForallMemZpowers (mem_zpowers_uu L hd) (orderOf_tu_dvd L hd hx)
def th (L : LabelDatum g) {d : ℕ} (hd : 0 < d) (x : Fbar g) : (KK g d)ˣ →* ℂˣ :=
  if hx : x ^ (g ^ d - 1) = 1 then theta L hd hx else 1
def rootOf (P : (ZMod g)[X]) : Fbar g := if h : ∃ x, x ∈ rootsBar P then h.choose else 1
end GlobalTheory.GreenBridge


