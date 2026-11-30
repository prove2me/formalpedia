-- Prove2me | Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:58.975795+00:00
-- url     : https://prove2.me/theorems/3038149b-b36a-4908-831b-de8070adcec1
-- title:
--   Row Tie Up FBr RP
-- statement:
--   Definitions and structural lemmas for Row Tie Up FBr RP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace UpFBr
open ValuationFitting
section Val
variable {C : Type} [Field C] (V : VF C)
def bb : NNReal := ((V.l : ℕ) : NNReal)⁻¹
theorem bb_pos : 0 < bb V := by
  simp [bb, V.l_prime.pos]
theorem bb_lt : bb V < 1 := by
  have h : (1 : NNReal) < ((V.l : ℕ) : NNReal) := by exact_mod_cast V.l_prime.one_lt
  exact inv_lt_one_of_one_lt₀ h
variable {V}
theorem exists_real {x : C} (hx : x ≠ 0) : ∃ t : ℝ, V.v x = (t : WithTop ℝ) := by
  have h : V.v x ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
  exact ⟨t, ht.symm⟩
variable (V)
def vmFun (x : C) : NNReal := if x = 0 then 0 else bb V ^ ((V.v x).untopD 0)
variable {V}
theorem vmFun_of {x : C} (hx : x ≠ 0) {t : ℝ} (ht : V.v x = (t : WithTop ℝ)) : vmFun V x = bb V ^ t := by
  simp [vmFun, hx, ht]
variable (V)
def vmOf : Valuation C NNReal where
  toFun := vmFun V
  map_zero' := by simp [vmFun]
  map_one' := by
    rw [vmFun_of one_ne_zero (t := 0) (by rw [V.v.map_one]; rfl), NNReal.rpow_zero]
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    · simp [vmFun, hx]
    by_cases hy : y = 0
    · simp [vmFun, hy]
    obtain ⟨t, ht⟩ := exists_real (V := V) hx
    obtain ⟨s, hs⟩ := exists_real (V := V) hy
    rw [vmFun_of hx ht, vmFun_of hy hs, vmFun_of (mul_ne_zero hx hy) (t := t + s)
      (by rw [V.v.map_mul, ht, hs]; rfl), NNReal.rpow_add (bb_pos V).ne']
  map_add_le_max' := by
    intro x y
    by_cases hxy : x + y = 0
    · simp [vmFun, hxy]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨t, ht⟩ := exists_real (V := V) hx
    obtain ⟨s, hs⟩ := exists_real (V := V) hy
    obtain ⟨r, hr⟩ := exists_real (V := V) hxy
    rw [vmFun_of hx ht, vmFun_of hy hs, vmFun_of hxy hr]
    rcases V.v.map_add' x y with h | h
    · rw [ht, hr] at h
      exact le_max_of_le_left (NNReal.rpow_le_rpow_of_exponent_ge (bb_pos V) (bb_lt V).le (WithTop.coe_le_coe.mp h))
    · rw [hs, hr] at h
      exact le_max_of_le_right (NNReal.rpow_le_rpow_of_exponent_ge (bb_pos V) (bb_lt V).le (WithTop.coe_le_coe.mp h))
variable {V}
end Val
section Zl
variable (l : ℕ) [Fact l.Prime] (S : Type) [CommRing S]
theorem ringChar_dvd_pow (n : ℕ) : ringChar (S ⧸ Ideal.span {(l : S)} ^ n) ∣ l ^ n := by
  apply ringChar.dvd
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (l : S)) n : (l : S) ^ n ∈ Ideal.span {(l : S)} ^ n)
  simpa using h
def zlStep (n : ℕ) : ℤ_[l] →+* S ⧸ Ideal.span {(l : S)} ^ n :=
  (ZMod.castHom (ringChar_dvd_pow l S n) (S ⧸ Ideal.span {(l : S)} ^ n)).comp (PadicInt.toZModPow n)
theorem zlStep_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(l : S)}) hle).comp (zlStep l S n) = zlStep l S m := by
  unfold zlStep
  rw [← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  exact Subsingleton.elim _ _
def zlHom [IsAdicComplete (Ideal.span {(l : S)}) S] : ℤ_[l] →+* S :=
  IsAdicComplete.liftRingHom (Ideal.span {(l : S)}) (zlStep l S) (fun hle => zlStep_compat l S hle)
end Zl
end UpFBr
end Formalism.L2.FormalSeriesBounds


