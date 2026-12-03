-- Prove2me | Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:26:44.991795+00:00
-- url     : https://prove2.me/theorems/078ef466-7128-5310-b9cb-5ee29c0064cb
-- title:
--   Local Prime Galois Action Period T
-- statement:
--   Definitions and structural lemmas for Local Prime Galois Action Period T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LocalPrimeGaloisActionPeriodT.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
namespace GlobalTheory.Pst
section Kummer
variable (l : ℕ) [Fact l.Prime]
def lRoot (m : ℕ) : Om l :=
  Nat.rec (motive := fun _ => Om l) (l : Om l)
    (fun _ x => (IsAlgClosed.exists_pow_nat_eq x (Fact.out : l.Prime).pos).choose) m
@[simp] theorem lRoot_zero : lRoot l 0 = (l : Om l) := rfl
theorem lRoot_succ (m : ℕ) : lRoot l (m + 1) ^ l = lRoot l m :=
  (IsAlgClosed.exists_pow_nat_eq (lRoot l m) (Fact.out : l.Prime).pos).choose_spec
theorem lRoot_pow (m : ℕ) : lRoot l m ^ (l ^ m) = (l : Om l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, lRoot_succ, ih]
theorem lRoot_ne_zero (m : ℕ) : lRoot l m ≠ 0 := by
  intro h0
  have h := lRoot_pow l m
  rw [h0, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)] at h
  exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) h.symm
variable {l} (P : LocPrime l)
theorem isPrimitiveRoot_zeta (m : ℕ) : IsPrimitiveRoot (P.ζQ m) (l ^ m) := by
  have hp : ∀ k, P.ζQ k ^ l ^ k = 1 := by
    intro k
    induction k with
    | zero => simp [P.ζQ_zero]
    | succ k ih => rw [pow_succ', pow_mul, P.ζQ_succ, ih]
  have h1 : ∀ k, P.ζQ (k + 1) ^ l ^ k = P.ζQ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_mul, P.ζQ_succ, ih]
  cases m with
  | zero => simp [P.ζQ_zero]
  | succ m =>
    have h := orderOf_eq_prime_pow (x := P.ζQ (m + 1)) (p := l) (n := m)
      (by rw [h1]; exact P.ζQ_one) (hp _)
    rw [← h]
    exact IsPrimitiveRoot.orderOf _
theorem zeta_pow_eq_iff (m a b : ℕ) :
    P.ζQ m ^ a = P.ζQ m ^ b ↔ (a : ZMod (l ^ m)) = (b : ZMod (l ^ m)) := by
  have hz := isPrimitiveRoot_zeta P m
  have hf : IsOfFinOrder (P.ζQ m) := hz.isOfFinOrder (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  rw [hf.pow_eq_pow_iff_modEq, ← hz.eq_orderOf, ZMod.natCast_eq_natCast_iff]
def IsKummer (g : GQ l) (c : ℤ_[l]) : Prop :=
  ∀ m, g (lRoot l m) = P.ζQ m ^ (PadicInt.toZModPow m c).val * lRoot l m
theorem exists_isKummer (g : GQ l) : ∃ c, IsKummer P g c := by
  have hne : ∀ m, NeZero (l ^ m) := fun m => ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h1 : ∀ m, ∃ a : ℕ, g (lRoot l m) = P.ζQ m ^ a * lRoot l m := by
    intro m
    obtain ⟨a, -, ha⟩ := (isPrimitiveRoot_zeta P m).eq_pow_of_pow_eq_one
      (ξ := g (lRoot l m) / lRoot l m) (by
        rw [div_pow, ← map_pow, lRoot_pow, map_natCast,
          div_self (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)])
    exact ⟨a, by rw [ha, div_mul_cancel₀ _ (lRoot_ne_zero l m)]⟩
  choose a ha using h1
  have hd : ∀ i, (l : ℤ) ^ i ∣ (a (i + 1) : ℤ) - (a i : ℤ) := by
    intro i
    have h2 := congrArg (· ^ l) (ha (i + 1))
    simp only [← map_pow, mul_pow, lRoot_succ] at h2
    rw [← pow_mul, mul_comm (a (i + 1)), pow_mul, P.ζQ_succ, ha i] at h2
    have h3 := (zeta_pow_eq_iff P i _ _).mp (mul_right_cancel₀ (lRoot_ne_zero l i) h2)
    rw [ZMod.natCast_eq_natCast_iff] at h3
    exact_mod_cast h3.dvd
  refine ⟨PadicInt.ofIntSeq (fun i => (a i : ℤ)) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ l hd),
    fun m => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ l hd, ha m]
  congr 1
  rw [zeta_pow_eq_iff]
  simp
theorem IsKummer.unique {P : LocPrime l} {g : GQ l} {c c' : ℤ_[l]} (h : IsKummer P g c)
    (h' : IsKummer P g c') : c = c' := by
  refine PadicInt.ext_of_toZModPow.mp fun m => ?_
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h3 := (zeta_pow_eq_iff P m _ _).mp
    (mul_right_cancel₀ (lRoot_ne_zero l m) ((h m).symm.trans (h' m)))
  simpa using h3
def kummer (g : GQ l) : ℤ_[l] := (exists_isKummer P g).choose
theorem isKummer_kummer (g : GQ l) : IsKummer P g (kummer P g) := (exists_isKummer P g).choose_spec
theorem kummer_eq_zero_iff (g : GQ l) : kummer P g = 0 ↔ ∀ m, g (lRoot l m) = lRoot l m := by
  constructor
  · intro h m
    have := isKummer_kummer P g m
    rw [h] at this
    simpa using this
  · intro h
    exact (isKummer_kummer P g).unique fun m => by simpa using h m
@[simp] theorem kummer_one : kummer P 1 = 0 := (kummer_eq_zero_iff P 1).mpr fun _ => rfl
theorem kummer_mul (g h : GQ l) :
    (kummer P (g * h) : ℚ_[l]) = kummer P g + (P.χQ g : ℚ_[l]) * kummer P h := by
  have hx : ‖(P.χQ g : ℚ_[l])‖ ≤ 1 := by
    obtain ⟨a, ha, -⟩ := P.χQ_cyc g 0 1 (by simp)
    have e : (P.χQ g : ℚ_[l]) = ((P.χQ g : ℚ_[l]) - a) + a := by ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le (by simpa using ha) ?_)
    exact_mod_cast Padic.norm_int_le_one (p := l) (a : ℤ)
  let x : ℤ_[l] := ⟨P.χQ g, hx⟩
  have key : IsKummer P (g * h) (kummer P g + x * kummer P h) := by
    intro m
    have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    obtain ⟨a, ha, hg⟩ := P.χQ_cyc g m (P.ζQ m) (isPrimitiveRoot_zeta P m).pow_eq_one
    have hxa : PadicInt.toZModPow m x = a := by
      rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow m), ← map_sub, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact ha
    rw [AlgEquiv.mul_apply, isKummer_kummer P h m, map_mul, map_pow, hg, isKummer_kummer P g m,
      ← mul_assoc, ← pow_mul, ← pow_add]
    congr 1
    rw [zeta_pow_eq_iff]
    simp [hxa, add_comm]
  rw [(isKummer_kummer P (g * h)).unique key]
  rfl
end Kummer
section Ring
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def botExt (l : ℕ) [Fact l.Prime] : FinExt l := ⟨⊥, inferInstance⟩
theorem mem_GK_botExt (g : GQ l) : g ∈ GK (botExt l) := by
  simp [GK, botExt]
theorem localPrime_galoisAction_periodT (g : GQ l) : P.actQ g P.tB = (P.χQ g : ℚ_[l]) • P.tB := by
  have h := (P.PD (botExt l)).t_act ⟨g, mem_GK_botExt g⟩
  rwa [P.PD_actB, P.period_datum_t_eq, P.PD_χ] at h
abbrev Bst : Type := Polynomial P.R.B
def stHom (f : P.R.B →ₐ[ℚ_[l]] P.R.B) (y : Bst P) : Bst P →ₐ[ℚ_[l]] Bst P :=
  eval₂AlgHom (CAlgHom.comp f) y fun _ => Commute.all _ _
@[simp] theorem stHom_C (f : P.R.B →ₐ[ℚ_[l]] P.R.B) (y : Bst P) (b : P.R.B) :
    stHom P f y (C b) = C (f b) := eval₂_C _ _
@[simp] theorem stHom_X (f : P.R.B →ₐ[ℚ_[l]] P.R.B) (y : Bst P) : stHom P f y X = y := eval₂_X _ _
theorem stHom_ext {F G : Bst P →ₐ[ℚ_[l]] Bst P} (hC : ∀ b, F (C b) = G (C b)) (hX : F X = G X) :
    F = G := algHom_ext' (AlgHom.ext hC) hX
def actSt : GQ l →* (Bst P →ₐ[ℚ_[l]] Bst P) where
  toFun g := stHom P (P.actQ g) (X + C ((kummer P g : ℚ_[l]) • P.tB))
  map_one' := stHom_ext P (fun b => by simp) (by simp)
  map_mul' g h := stHom_ext P (fun b => by simp [AlgHom.mul_apply]) (by
    have e : (P.actQ g : P.R.B →ₐ[ℚ_[l]] P.R.B) P.tB = (P.χQ g : ℚ_[l]) • P.tB := localPrime_galoisAction_periodT P g
    simp only [AlgHom.mul_apply, stHom_X, map_add, stHom_C, map_smul, e,
      kummer_mul, add_smul, smul_smul, add_assoc, mul_comm])
def phiSt : Bst P →ₐ[ℚ_[l]] Bst P := stHom P P.φB ((l : Bst P) * X)
def monSt : Bst P →ₗ[ℚ_[l]] Bst P := -(derivative.restrictScalars ℚ_[l])
example : monSt P X = -1 := by simp [monSt]
end Ring
end GlobalTheory.Pst


