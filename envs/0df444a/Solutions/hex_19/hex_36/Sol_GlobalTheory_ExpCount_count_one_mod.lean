-- Prove2me | solution 1 for GlobalTheory.ExpCount.count_one_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:19.257146+00:00
-- url     : https://prove2.me/submissions/d71ca82f-bf64-4c52-a86f-ecae0300a09b

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd
import Theorems.hex_9a.hex_42.Thm_GlobalTheory_ExpCount_eq_zero_of_modEq
import Theorems.hex_1f.hex_33.Thm_GlobalTheory_ExpCount_pow_val_add_natCast
import Theorems.hex_d0.hex_a3.Thm_GlobalTheory_ExpCount_fixed_eq
import Theorems.hex_dd.hex_c7.Thm_GlobalTheory_ExpCount_fixed_sum
import Theorems.hex_c5.hex_fe.Thm_GlobalTheory_ExpCount_card_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount
namespace GlobalTheory.ExpCount
theorem _root_.solution : ∀ q l m k : ℕ, 2 ≤ q → l.Prime → 0 < m → ¬ l ∣ m → Reg q m k →
    (Finset.univ.filter fun a : Fin l → Fin m => k * ∑ i ∈ Finset.range l, q ^ (m * i) ≡
      ∑ j : Fin l, k * q ^ (j : ℕ) * (q ^ l) ^ (a j : ℕ) [MOD (q ^ l) ^ m - 1]).card ≡ 1 [MOD l] := by
  intro q l m k hq hl hm hlm hreg
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by have := hl.one_lt; omega⟩
  rw [card_eq q l' m k hm]
  haveI : Fact (l' + 1).Prime := ⟨hl⟩
  haveI : NeZero ((l' + 1) * m) := ⟨by positivity⟩
  have hm0 : (m : ZMod (l' + 1)) ≠ 0 := fun h0 => hlm ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have hQ : (q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ ((l' + 1) * m) = 1 := by
    have h0 : ((q ^ ((l' + 1) * m) - 1 : ℕ) : ZMod (q ^ ((l' + 1) * m) - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  generalize hMdef : q ^ ((l' + 1) * m) - 1 = M at hQ ⊢
  have hSQ : (q : ZMod M) ^ m * ∑ i ∈ Finset.range (l' + 1), (q : ZMod M) ^ (m * i)
      = ∑ i ∈ Finset.range (l' + 1), (q : ZMod M) ^ (m * i) := by
    have h1 := Finset.sum_range_succ' (fun i => (q : ZMod M) ^ (m * i)) (l' + 1)
    have h2 := Finset.sum_range_succ (fun i => (q : ZMod M) ^ (m * i)) (l' + 1)
    beta_reduce at h1 h2
    have h3 : (q : ZMod M) ^ (m * (l' + 1)) = (q : ZMod M) ^ (m * 0) := by
      rw [mul_comm m, hQ, mul_zero, pow_zero]
    rw [h3] at h2
    rw [Finset.mul_sum]
    have h4 : ∀ i ∈ Finset.range (l' + 1),
        (q : ZMod M) ^ m * (q : ZMod M) ^ (m * i) = (q : ZMod M) ^ (m * (i + 1)) := fun i _ => by
      rw [← pow_add]; congr 1; ring
    rw [Finset.sum_congr rfl h4]
    exact add_right_cancel (h1.symm.trans h2)
  let P : (ZMod (l' + 1) → ZMod ((l' + 1) * m)) → Prop := fun g =>
    (∀ r, ZMod.castHom (dvd_mul_right (l' + 1) m) (ZMod (l' + 1)) (g r) = r) ∧
      ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod M) = ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g r).val
  have hpres : ∀ g, P g → P (fun r => g (r - m) + m) := by
    intro g hg
    refine ⟨fun r => ?_, ?_⟩
    · rw [map_add, hg.1, map_natCast]; ring
    · have e : ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g (r - m) + m).val
          = ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g r + m).val :=
        Equiv.sum_comp (Equiv.subRight (m : ZMod (l' + 1))) (fun r => (k : ZMod M) * (q : ZMod M) ^ (g r + m).val)
      show _ = ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g (r - m) + m).val
      rw [e]
      calc ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod M)
          = (q : ZMod M) ^ m * ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod M) := by
            push_cast; rw [mul_left_comm, hSQ]
        _ = (q : ZMod M) ^ m * ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g r).val := by rw [hg.2]
        _ = ∑ r, (k : ZMod M) * (q : ZMod M) ^ (g r + m).val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [pow_val_add_natCast _ hQ]; ring
  let X := {g : ZMod (l' + 1) → ZMod ((l' + 1) * m) // P g}
  let σ : Function.End X := fun g => ⟨fun r => g.1 (r - m) + m, hpres g.1 g.2⟩
  have hpow : ∀ n : ℕ, ∀ g : X, ((σ ^ n) g).1 =
      fun r => g.1 (r - (n : ZMod (l' + 1)) * m) + ((n * m : ℕ) : ZMod ((l' + 1) * m)) := by
    intro n
    induction n with
    | zero => intro g; funext r; rw [pow_zero]; show g.1 r = _; simp
    | succ n ih =>
      intro g; funext r
      rw [pow_succ]
      show ((σ ^ n) (σ g)).1 r = _
      rw [ih]
      show g.1 (r - (n : ZMod (l' + 1)) * m - m) + m + ((n * m : ℕ) : ZMod ((l' + 1) * m)) = _
      rw [add_assoc]
      congr 1
      · congr 1; push_cast; ring_nf
      · push_cast; ring
  have hσ : σ ^ (l' + 1) ^ 1 = 1 := by
    rw [pow_one]
    refine funext fun g => Subtype.ext ?_
    rw [hpow]
    funext r
    show _ = g.1 r
    rw [ZMod.natCast_self, ZMod.natCast_self, zero_mul, sub_zero, add_zero]
  have hcard := Equiv.Perm.card_fixedPoints_modEq (p := l' + 1) (n := 1) hσ
  let gs : ZMod (l' + 1) → ZMod ((l' + 1) * m) :=
    fun r => (((r * (m : ZMod (l' + 1))⁻¹).val * m : ℕ) : ZMod ((l' + 1) * m))
  have hgs_fix : ∀ r, gs (r - m) + m = gs r := by
    intro r
    show ((((r - m) * (m : ZMod (l' + 1))⁻¹).val * m : ℕ) : ZMod ((l' + 1) * m)) + m
      = (((r * (m : ZMod (l' + 1))⁻¹).val * m : ℕ) : ZMod ((l' + 1) * m))
    have e : (r - m) * (m : ZMod (l' + 1))⁻¹ = r * (m : ZMod (l' + 1))⁻¹ - 1 := by
      rw [sub_mul, mul_inv_cancel₀ hm0]
    rw [e]
    have h1 : (r * (m : ZMod (l' + 1))⁻¹ - 1).val + 1 ≡ (r * (m : ZMod (l' + 1))⁻¹).val [MOD l' + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.mul_right' m h1)
    rw [← h2]; push_cast; ring
  have hgs0 : gs 0 = 0 := by simp [gs]
  have hgsP : P gs := by
    refine ⟨fun r => ?_, ?_⟩
    · show ZMod.castHom _ (ZMod (l' + 1)) (((r * (m : ZMod (l' + 1))⁻¹).val * m : ℕ) : ZMod ((l' + 1) * m)) = r
      rw [map_natCast]; push_cast
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    · show _ = ∑ r, (k : ZMod M) * (q : ZMod M) ^ (gs r).val
      rw [← Finset.mul_sum, fixed_sum M l' m _ hl hlm hm hQ gs hgs_fix, hgs0, ZMod.val_zero, pow_zero, one_mul]
      push_cast; rfl
  have huniq : ∀ g, P g → (∀ r, g (r - m) + m = g r) → g = gs := by
    intro g hg hfix
    have hs := fixed_sum M l' m (q : ZMod M) hl hlm hm hQ g hfix
    have hlc : l' + 1 ∣ (g 0).val := by
      have h := hg.1 0
      rw [ZMod.castHom_apply, ← ZMod.natCast_val] at h
      exact (ZMod.natCast_eq_zero_iff _ _).1 h
    have hmodeq : k * (∑ i ∈ Finset.range (l' + 1), q ^ (m * i)) * q ^ (g 0).val
        ≡ k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) [MOD q ^ ((l' + 1) * m) - 1] := by
      rw [hMdef, ← ZMod.natCast_eq_natCast_iff]
      have h2 := hg.2
      rw [← Finset.mul_sum, hs] at h2
      push_cast at h2 ⊢
      linear_combination h2.symm
    have hc := eq_zero_of_modEq q (l' + 1) m k (g 0).val hq hl hm hlm hreg (ZMod.val_lt _) hlc hmodeq
    have h0 : g 0 = 0 := (ZMod.val_eq_zero _).1 hc
    funext r
    rw [fixed_eq l' m hl hlm g hfix r, h0, zero_add]
  have hfp : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨gs, hgsP⟩, ?_⟩, ?_⟩
    · show σ ⟨gs, hgsP⟩ = ⟨gs, hgsP⟩
      exact Subtype.ext (funext hgs_fix)
    · rintro ⟨⟨g, hg⟩, hfx⟩
      have hfx' : σ ⟨g, hg⟩ = ⟨g, hg⟩ := hfx
      have hfix : ∀ r, g (r - m) + m = g r := fun r => congrFun (congrArg Subtype.val hfx') r
      exact Subtype.ext (Subtype.ext (huniq g hg hfix))
  change Nat.card X ≡ 1 [MOD l' + 1]
  rw [Nat.card_eq_fintype_card]
  exact hcard.trans (by rw [hfp])
end GlobalTheory.ExpCount
