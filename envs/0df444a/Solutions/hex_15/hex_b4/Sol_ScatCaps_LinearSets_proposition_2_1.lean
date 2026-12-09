-- Prove2me | solution 1 for ScatCaps.LinearSets.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:46:01.185788+00:00
-- url     : https://prove2.me/submissions/a3ee35c3-d189-4a1e-a383-c2af5becf648

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

namespace ScatCapsAux

open Polynomial in
lemma card_fixed (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (hQ : 2 ≤ Q)
    (hdvd : Q - 1 ∣ Fintype.card E - 1) :
    (Finset.univ.filter (fun x : E => x ^ Q = x)).card = Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim : IsPrimitiveRoot (g : E) (Fintype.card E - 1) := by
    rw [← hord, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
  have hk : (Fintype.card E - 1) / (Q - 1) ≠ 0 := by
    have : 0 < Fintype.card E - 1 := by
      have := Fintype.one_lt_card (α := E); omega
    exact (Nat.div_pos (Nat.le_of_dvd this hdvd) (by omega)).ne'
  have hprim' := hprim.pow_of_dvd hk (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := E); omega)] at hprim'
  have hc := hprim'.card_nthRootsFinset
  have heq : Finset.univ.filter (fun x : E => x ^ Q = x) =
      insert 0 (nthRootsFinset (Q - 1) (1 : E)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · left; exact h0
      · right
        have : x ^ (Q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
        exact mul_right_cancel₀ h0 this
    · rintro (rfl | hx)
      · exact zero_pow (by omega)
      · rw [show Q = Q - 1 + 1 by omega, pow_succ, hx, one_mul]
  rw [heq, Finset.card_insert_of_notMem, hc]
  · omega
  · rw [mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    rw [zero_pow (by omega)]; exact zero_ne_one

lemma mem_sub (E : Type*) [Field E] (p h q d : ℕ) [ExpChar E p] (hq : q = p ^ h) (x : E) :
    x ∈ ScatCaps.LinearSets.subfieldOf E p h d ↔ x ^ q ^ d = x := by
  unfold ScatCaps.LinearSets.subfieldOf
  rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hq, ← pow_mul]
  rfl

lemma card_sub (E : Type*) [Field E] [Fintype E] (p h q d m : ℕ) [ExpChar E p] (hq : q = p ^ h)
    (hq2 : 2 ≤ q) (hd : 0 < d) (hdm : d ∣ m) (hcard : Fintype.card E = q ^ m) :
    Nat.card (ScatCaps.LinearSets.subfieldOf E p h d) = q ^ d := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_sub E p h q d hq)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply card_fixed E (q ^ d)
  · calc 2 ≤ q := hq2
      _ ≤ q ^ d := Nat.le_self_pow hd.ne' q
  · rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q hdm

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

lemma sub_le (E : Type*) [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (d : ℕ) (x : E)
    (hx : x ∈ subfieldOf E p h 1) : x ∈ subfieldOf E p h d := by
  rw [mem_sub E p h q 1 hq, pow_one] at hx
  rw [mem_sub E p h q d hq]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_mul, ih, hx]

/-- The core of Proposition 2.1, reusable. -/
lemma core (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (f : E → E)
    (hf : IsLinearOn (subfieldOf E p h 1) (subfieldOf E p h (3 * n)) f)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    ∀ x ∈ subfieldOf E p h (3 * n), x ≠ 0 → f x + x * ω ≠ 0 := by
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs
  intro x hx hx0 he
  apply hω.2
  have hwx : ω = -(f x) / x := by field_simp; linear_combination he
  have hw3 : ω ∈ subfieldOf E p h (3 * n) := by
    rw [hwx]; exact div_mem (neg_mem (hf.2.1 x hx)) hx
  have h2 := (mem_sub E p h q _ hq ω).mp hω.1
  have h3 := (mem_sub E p h q _ hq ω).mp hw3
  rw [mem_sub E p h q _ hq]
  rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul, h2] at h3
  exact h3

end ScatCapsAux

open ScatCaps.LinearSets

theorem solution (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (f : E → E)
    (hf : IsLinearOn (subfieldOf E p h 1) (subfieldOf E p h (3 * n)) f)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) (3 * n) ∧
    (IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
        (sec2Set (subfieldOf E p h (3 * n)) f ω) ↔
      quotientSet (subfieldOf E p h (3 * n)) f ω ∩
          (subfieldOf E p h (2 * n) : Set E) =
        (subfieldOf E p h 1 : Set E)) := by
  classical
  have hne := ScatCapsAux.core E p h q n hs f hf ω hω
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  obtain ⟨hf0, hfF, hfadd, hfsmul⟩ := hf
  have hsub : ∀ x y : E, x ∈ subfieldOf E p h (3 * n) → y ∈ subfieldOf E p h (3 * n) →
      f (x - y) = f x - f y := by
    intro x y hx hy
    have := hfadd (x - y) y (sub_mem hx hy) hy
    rw [sub_add_cancel] at this; rw [this]; ring
  have hinj : ∀ x y : E, x ∈ subfieldOf E p h (3 * n) → y ∈ subfieldOf E p h (3 * n) →
      f x + x * ω = f y + y * ω → x = y := by
    intro x y hx hy he
    by_contra hxy
    apply hne (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy)
    rw [hsub x y hx hy]; linear_combination he
  refine ⟨⟨⟨0, zero_mem _, by rw [hf0]; ring⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, by rw [hfadd x y hx hy]; ring⟩
  · rintro a u ⟨x, hx, rfl⟩
    refine ⟨(a : E) * x, mul_mem (ScatCapsAux.sub_le E p h q hq _ _ a.2) hx, ?_⟩
    rw [smul_eq_mul, hfsmul a x hx]; ring
  · -- rank
    unfold HasRank
    rw [ScatCapsAux.card_sub E p h q 1 (6 * n) hq hq2 one_pos (one_dvd _) hcard, pow_one]
    have : Nat.card (sec2Set (subfieldOf E p h (3 * n)) f ω) =
        Nat.card (subfieldOf E p h (3 * n)) := by
      symm
      apply Nat.card_congr
      refine Equiv.ofBijective (fun x => ⟨f x + x * ω, x, x.2, rfl⟩) ⟨?_, ?_⟩
      · intro x y hxy
        exact Subtype.ext (hinj x y x.2 y.2 (congrArg Subtype.val hxy))
      · rintro ⟨u, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [this, ScatCapsAux.card_sub E p h q (3 * n) (6 * n) hq hq2 (by omega)
      ⟨2, by ring⟩ hcard, pow_mul]
  · constructor
    · intro hsc
      ext z
      simp only [Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨x, y, hx, hy, hy0, rfl⟩, hz⟩
        have hd := hne y hy hy0
        apply hsc (f y + y * ω) ⟨y, hy, rfl⟩ hd ⟨_, hz⟩
        refine ⟨x, hx, ?_⟩
        simp only [smul_eq_mul]
        exact div_mul_cancel₀ _ hd
      · intro hz
        have h1 : (1 : E) ∈ subfieldOf E p h (3 * n) := one_mem _
        have hd := hne 1 h1 one_ne_zero
        refine ⟨⟨z, 1, ScatCapsAux.sub_le E p h q hq _ _ hz, h1, one_ne_zero, ?_⟩,
          ScatCapsAux.sub_le E p h q hq _ _ hz⟩
        have := hfsmul ⟨z, hz⟩ 1 h1
        simp only [mul_one] at this
        rw [this, eq_div_iff hd]; ring
    · intro hQ u hu hu0 c hcu
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨x, hx, hx'⟩ := hcu
      have hy0 : y ≠ 0 := by rintro rfl; apply hu0; rw [hf0]; ring
      have hd := hne y hy hy0
      have hcz : (c : E) ∈ quotientSet (subfieldOf E p h (3 * n)) f ω ∩
          (subfieldOf E p h (2 * n) : Set E) := by
        refine ⟨⟨x, y, hx, hy, hy0, ?_⟩, c.2⟩
        rw [← hx', smul_eq_mul, mul_div_cancel_right₀ _ hd]
      rw [hQ] at hcz
      exact hcz
