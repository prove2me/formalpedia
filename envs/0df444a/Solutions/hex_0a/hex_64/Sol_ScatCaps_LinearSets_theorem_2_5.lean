-- Prove2me | solution 1 for ScatCaps.LinearSets.theorem_2_5
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T17:12:11.526378+00:00
-- url     : https://prove2.me/submissions/2fc4e44e-a955-4006-b9ad-f7681d435040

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

/-- Trace from `𝔽_{q^m}` to `𝔽_q`, as a function on the ambient field. -/
def tr {E : Type*} [Field E] (q m : ℕ) (w : E) : E := ∑ j ∈ Finset.range m, w ^ q ^ j

lemma frob_add {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ)
    (x y : E) : (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k := by
  rw [hq, ← pow_mul]; exact add_pow_expChar_pow x y p (h * k)

lemma tr_add {E : Type*} [Field E] (q m : ℕ) (x y : E) (hadd : ∀ k, (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k) :
    tr q m (x + y) = tr q m x + tr q m y := by
  unfold tr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hadd j)

lemma tr_frob1 {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) :
    tr q m (w ^ q) = tr q m w := by
  unfold tr
  have e1 := Finset.sum_range_succ (fun j => w ^ q ^ j) m
  have e2 := Finset.sum_range_succ' (fun j => w ^ q ^ j) m
  simp only [pow_zero, pow_one] at e1 e2
  have : ∑ j ∈ Finset.range m, (w ^ q) ^ q ^ j = ∑ j ∈ Finset.range m, w ^ q ^ (j + 1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul, pow_succ, mul_comm]
  rw [this]
  rw [hw] at e1
  linear_combination e2.symm.trans e1

lemma frob_eq {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ) (x : E) :
    iterateFrobenius E p (h * k) x = x ^ q ^ k := by
  rw [iterateFrobenius_def, hq, ← pow_mul]

lemma tr_frob {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) (k : ℕ) :
    tr q m (w ^ q ^ k) = tr q m w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (w ^ q ^ k) ^ q ^ m = w ^ q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hw]
    rw [pow_succ, pow_mul, tr_frob1 q m _ hk, ih]

lemma tr_zero {E : Type*} [Field E] (q m : ℕ) (hq : q ≠ 0) : tr q m (0 : E) = 0 := by
  unfold tr; exact Finset.sum_eq_zero (fun j _ => zero_pow (pow_ne_zero _ hq))

open Polynomial in
lemma tr_ne {E : Type*} [Field E] [Fintype E] [DecidableEq E] (q m : ℕ) (hq2 : 2 ≤ q) (hm : 0 < m)
    (hcardK : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).card = q ^ m) :
    ∃ u : E, u ^ q ^ m = u ∧ tr q m u ≠ 0 := by
  by_contra H
  push Not at H
  set P : E[X] := ∑ j ∈ Finset.range m, X ^ q ^ j with hP
  have hc1 : P.coeff 1 = 1 := by
    rw [hP, finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [coeff_X_pow]
      have : 1 ≠ q ^ j := by
        have : q ^ 1 ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_one] at this; omega
      simp [this]
    · intro h0; exact absurd (Finset.mem_range.mpr hm) h0
  have hP0 : P ≠ 0 := by intro h0; rw [h0, coeff_zero] at hc1; exact zero_ne_one hc1
  have hdeg : P.natDegree ≤ q ^ (m - 1) := by
    rw [hP]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp at hj; omega)
  have hsub : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).val ⊆ P.roots := by
    intro z hz
    have hz' : z ^ q ^ m = z := by simpa using hz
    rw [mem_roots hP0, IsRoot.def]
    have := H z hz'
    unfold ScatCapsAux.tr at this
    rw [hP, eval_finsetSum]
    simpa using this
  have := card_le_degree_of_subset_roots hsub
  rw [hcardK] at this
  have hlt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Abstract adjoint argument. -/
lemma dir {E : Type*} [Field E] (K : Subfield E) [Finite K] (t : E → E) (T S : E → E)
    (hT : ∀ x ∈ K, T x ∈ K) (hTsub : ∀ x ∈ K, ∀ y ∈ K, T (x - y) = T x - T y)
    (hid : ∀ x ∈ K, ∀ y ∈ K, t (T x * y) = t (x * S y)) (ht0 : t 0 = 0)
    (hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0)
    (hinj : ∀ x ∈ K, T x = 0 → x = 0) : ∀ y ∈ K, S y = 0 → y = 0 := by
  intro y hy hSy
  by_contra hy0
  obtain ⟨w, hw, htw⟩ := hnd y hy hy0
  let g : K → K := fun x => ⟨T x, hT x x.2⟩
  have hg : Function.Injective g := by
    intro x x' hxx
    have : T x = T x' := congrArg Subtype.val hxx
    have h0 : T (x - x') = 0 := by rw [hTsub x x.2 x' x'.2, this, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (hinj _ (sub_mem x.2 x'.2) h0))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hg) ⟨w, hw⟩
  have hTx : T x = w := congrArg Subtype.val hx
  apply htw
  rw [← hTx, hid x x.2 y hy, hSy, mul_zero, ht0]

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

/-- product version of the norm on the ambient field -/
lemma nm_def {E : Type*} [Field E] (q m : ℕ) (x : E) :
    relNorm q m 1 x = ∏ j ∈ Finset.range m, x ^ q ^ j := by
  unfold relNorm; simp

lemma prod_frob1 {E : Type*} [Field E] (q m : ℕ) (hq : q ≠ 0) (w : E) (hw : w ^ q ^ m = w) :
    (∏ j ∈ Finset.range m, w ^ q ^ j) ^ q = ∏ j ∈ Finset.range m, w ^ q ^ j := by
  rw [← Finset.prod_pow]
  have e1 := Finset.prod_range_succ (fun j => w ^ q ^ j) m
  have e2 := Finset.prod_range_succ' (fun j => w ^ q ^ j) m
  simp only [pow_zero, pow_one] at e1 e2
  have : ∏ j ∈ Finset.range m, (w ^ q ^ j) ^ q = ∏ j ∈ Finset.range m, w ^ q ^ (j + 1) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← pow_mul, pow_succ]
  rw [this]
  rw [hw] at e1
  have h := e2.symm.trans e1
  by_cases hw0 : w = 0
  · subst hw0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp [hq]),
        Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp [hq])]
  · exact mul_right_cancel₀ hw0 h

lemma prod_frobk {E : Type*} [Field E] (q m : ℕ) (hq : q ≠ 0) (w : E) (hw : w ^ q ^ m = w) (k : ℕ) :
    (∏ j ∈ Finset.range m, w ^ q ^ j) ^ q ^ k = ∏ j ∈ Finset.range m, w ^ q ^ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, prod_frob1 q m hq w hw]

lemma prod_mul' {E : Type*} [Field E] (q m : ℕ) (x y : E) :
    ∏ j ∈ Finset.range m, (x * y) ^ q ^ j =
      (∏ j ∈ Finset.range m, x ^ q ^ j) * ∏ j ∈ Finset.range m, y ^ q ^ j := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => mul_pow _ _ _)

lemma prod_pow' {E : Type*} [Field E] (q m e : ℕ) (x : E) :
    ∏ j ∈ Finset.range m, (x ^ e) ^ q ^ j = (∏ j ∈ Finset.range m, x ^ q ^ j) ^ e := by
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl (fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm])

lemma prod_split3 {E : Type*} [Field E] (q n : ℕ) (A : E) (hA : A ^ q ^ n = A) :
    ∏ j ∈ Finset.range (3 * n), A ^ q ^ j = (∏ j ∈ Finset.range n, A ^ q ^ j) ^ 3 := by
  rw [show 3 * n = n + n + n by ring, Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∀ j, A ^ q ^ (n + j) = A ^ q ^ j := by
    intro j; rw [pow_add, pow_mul, hA]
  have h2 : ∀ j, A ^ q ^ (n + n + j) = A ^ q ^ j := by
    intro j; rw [show n + n + j = n + (n + j) by ring, h1, h1]
  simp only [h1, h2]
  ring

/-- If `y ∈ K*` then the norm of `y^(q^i - 1)` is `1`. -/
lemma prod_pow_sub_one {E : Type*} [Field E] (q m i : ℕ) (hq : 1 ≤ q) (y : E) (hy : y ^ q ^ m = y)
    (hy0 : y ≠ 0) : ∏ j ∈ Finset.range m, (y ^ (q ^ i - 1)) ^ q ^ j = 1 := by
  rw [prod_pow']
  have hP := prod_frobk q m (by omega) y hy i
  have hP0 : ∏ j ∈ Finset.range m, y ^ q ^ j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hy0)
  have : (∏ j ∈ Finset.range m, y ^ q ^ j) ^ (q ^ i - 1) * (∏ j ∈ Finset.range m, y ^ q ^ j)
      = 1 * ∏ j ∈ Finset.range m, y ^ q ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), hP, one_mul]
  exact mul_right_cancel₀ hP0 this

lemma pow_q_sub_one {E : Type*} [Field E] (q : ℕ) (hq : 1 ≤ q) (w : E) (hw : w ^ q = w) (hw0 : w ≠ 0) :
    w ^ (q - 1) = 1 := by
  have : w ^ (q - 1) * w = 1 * w := by rw [← pow_succ, Nat.sub_add_cancel hq, hw, one_mul]
  exact mul_right_cancel₀ hw0 this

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

theorem ScatCapsAux.prop21 (E : Type*) [Field E] [Fintype E]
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

open ScatCaps.LinearSets

theorem ScatCapsAux.thm23 (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (hn3 : n % 3 ≠ 0) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 3 * n - 1)
    (hgi : Nat.gcd i (2 * n) = 1 ∧ Nat.gcd i (3 * n) = 3)
    (a : E) (ha : a ∈ subfieldOf E p h (3 * n) ∧ a ≠ 0)
    (hNa : relNorm q (3 * n) 3 a ∉ subfieldOf E p h 1)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) (3 * n) ∧
    IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) := by
  classical
  have hs' := hs
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs'
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  set K := subfieldOf E p h (3 * n) with hK
  have hmK : ∀ u, u ∈ K ↔ u ^ q ^ (3 * n) = u := ScatCapsAux.mem_sub E p h q (3 * n) hq
  have hm2 : ∀ u, u ∈ subfieldOf E p h (2 * n) ↔ u ^ q ^ (2 * n) = u :=
    ScatCapsAux.mem_sub E p h q (2 * n) hq
  have hm1 : ∀ u, u ∈ subfieldOf E p h n ↔ u ^ q ^ n = u := ScatCapsAux.mem_sub E p h q n hq
  have hm0 : ∀ u, u ∈ subfieldOf E p h 1 ↔ u ^ q = u := by
    intro u; rw [ScatCapsAux.mem_sub E p h q 1 hq, pow_one]
  have hfix : ∀ (w : E) (e : ℕ), w ^ e = w → ∀ v, w ^ e ^ v = w := by
    intro w e hw v; induction v with
    | zero => simp
    | succ v ih => rw [pow_succ, pow_mul, ih, hw]
  set φ1 := iterateFrobenius E p (h * n) with hφ1
  set φ2 := iterateFrobenius E p (h * (2 * n)) with hφ2
  set ψ := iterateFrobenius E p (h * i) with hψ
  have d1 : ∀ u, φ1 u = u ^ q ^ n := ScatCapsAux.frob_eq p h q hq n
  have d2 : ∀ u, φ2 u = u ^ q ^ (2 * n) := ScatCapsAux.frob_eq p h q hq (2 * n)
  have dψ : ∀ u, ψ u = u ^ q ^ i := ScatCapsAux.frob_eq p h q hq i
  have r11 : ∀ u, φ1 (φ1 u) = φ2 u := by
    intro u; rw [d1, d1, d2, ← pow_mul, ← pow_add, two_mul]
  have r12 : ∀ u ∈ K, φ1 (φ2 u) = u := by
    intro u hu; rw [d1, d2, ← pow_mul, ← pow_add, show 2 * n + n = 3 * n by ring, (hmK u).mp hu]
  have cψ : ∀ u, φ2 (ψ u) = ψ (φ2 u) := by
    intro u; rw [d2, dψ, dψ, d2, ← pow_mul, ← pow_mul, mul_comm]
  have φ2K : ∀ u ∈ K, φ2 u ∈ K := fun u hu => by rw [d2]; exact pow_mem hu _
  have F1K : ∀ u, u ∈ subfieldOf E p h n → u ∈ K := by
    intro u hu; rw [hm1] at hu; rw [hmK, show 3 * n = n + n + n by ring, pow_add, pow_add,
      pow_mul, pow_mul, hu, hu, hu]
  set f := monom q i a with hfdef
  have hf : ∀ u, f u = a * ψ u := fun u => by rw [hfdef, monom, dψ]
  have fK : ∀ u ∈ K, f u ∈ K := fun u hu => by
    rw [hf, dψ]; exact mul_mem ha.1 (pow_mem hu _)
  have hlin : IsLinearOn (subfieldOf E p h 1) K f := by
    refine ⟨by rw [hf, map_zero, mul_zero], fK, fun x y _ _ => by rw [hf, hf, hf, map_add]; ring,
      fun c x _ => ?_⟩
    have hc : ψ c = c := by rw [dψ]; exact hfix _ q ((hm0 c).mp c.2) i
    rw [hf, hf, map_mul, hc]; ring
  have hR := ScatCapsAux.core E p h q n hs f hlin ω hω
  have P := ScatCapsAux.prop21 E p h q n hs f hlin ω hω
  -- norm facts (norm to 𝔽_{q^3})
  have hfixc : ∀ (w : E) (e1 e2 : ℕ), Nat.Coprime e1 e2 → 1 < e2 → w ^ q ^ e1 = w →
      w ^ q ^ e2 = w → w ^ q = w := by
    intro w e1 e2 hcop he2 h1 h2
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop he2
    have e1' : w ^ (q ^ e1) ^ u = w := hfix w _ h1 u
    have e2' : w ^ (q ^ e2) ^ (e1 * u / e2) = w := hfix w _ h2 _
    have hdiv := Nat.div_add_mod (e1 * u) e2
    rw [hu] at hdiv
    rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, pow_mul, e2'] at e1'
    exact e1'
  have h3i : 3 ∣ i := hgi.2 ▸ Nat.gcd_dvd_left i (3 * n)
  have hcop3 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  set Q3 := q ^ 3 with hQ3
  set Nm : E → E := fun x => ∏ j ∈ Finset.range n, x ^ Q3 ^ j with hNm
  have hNmul : ∀ x y, Nm (x * y) = Nm x * Nm y := fun x y => ScatCapsAux.prod_mul' Q3 n x y
  have hMa : relNorm q (3 * n) 3 a = Nm a := by
    unfold relNorm
    rw [show 3 * n / 3 = n by omega]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [hQ3, ← pow_mul]
  have hK3 : ∀ u ∈ K, u ^ Q3 ^ n = u := by
    intro u hu; rw [hQ3, ← pow_mul]; exact (hmK u).mp hu
  set M := Nm a with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ ha.2)
  have hMq3 : M ^ q ^ 3 = M := ScatCapsAux.prod_frob1 Q3 n (by positivity) a (hK3 a ha.1)
  have hMnot : M ^ q ≠ M := by
    intro hc; apply hNa; rw [hMa, hm0]; exact hc
  have hNpow : ∀ y ∈ K, y ≠ 0 → Nm (y ^ (q ^ i - 1)) = 1 := by
    intro y hy hy0
    have := ScatCapsAux.prod_pow_sub_one Q3 n (i / 3) (Nat.one_le_pow _ _ (by omega)) y
      (hK3 y hy) hy0
    rwa [hQ3, ← pow_mul, Nat.mul_div_cancel' h3i] at this
  -- norms of 𝔽_{q^n}-elements lie in 𝔽_q
  have Fn_norm : ∀ w : E, w ^ q ^ n = w → (Nm w) ^ q = Nm w := by
    intro w hw
    have hw3 : w ^ Q3 ^ n = w := by
      rw [hQ3, ← pow_mul, show 3 * n = n + n + n by ring, pow_add, pow_add, pow_mul, pow_mul,
        hw, hw, hw]
    have h1 : (Nm w) ^ q ^ 3 = Nm w := ScatCapsAux.prod_frob1 Q3 n (by positivity) w hw3
    have h2 : (Nm w) ^ q ^ n = Nm w := by
      show (∏ j ∈ Finset.range n, w ^ Q3 ^ j) ^ q ^ n = _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [← pow_mul, mul_comm, pow_mul, hw]
    exact hfixc _ 3 n hcop3 (by omega) h1 h2
  -- ω data
  have hω2 : φ2 ω = ω := by rw [d2]; exact (hm2 ω).mp hω.1
  have hω0 : ω ≠ 0 := by
    intro h0; apply hω.2; rw [h0]; exact zero_mem _
  set B := ω + φ1 ω with hB
  set A := -(ω * φ1 ω) with hA
  have hωq : ω ^ 2 = B * ω + A := by rw [hB, hA]; ring
  have hA1 : φ1 A = A := by rw [hA, map_neg, map_mul, r11, hω2]; ring
  have hB1 : φ1 B = B := by rw [hB, map_add, r11, hω2]; ring
  have hAn : A ^ q ^ n = A := by rw [← d1]; exact hA1
  have hAK : A ∈ K := F1K A ((hm1 A).mpr hAn)
  have hBK : B ∈ K := F1K B ((hm1 B).mpr (by rw [← d1]; exact hB1))
  have hA0 : A ≠ 0 := by
    rw [hA]; exact neg_ne_zero.mpr (mul_ne_zero hω0 (by rw [d1]; exact pow_ne_zero _ hω0))
  have indep : ∀ u v : E, u ∈ K → v ∈ K → u + v * ω = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv huv
    by_cases hv0 : v = 0
    · subst hv0; simp at huv; exact ⟨huv, rfl⟩
    · exfalso; apply hω.2
      have hwK : ω ∈ K := by
        have : ω = -u / v := by field_simp; linear_combination huv
        rw [this]; exact div_mem (neg_mem hu) hv
      rw [hm1]
      have h3 := (hmK ω).mp hwK
      rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul, (hm2 ω).mp hω.1] at h3
      exact h3
  -- main claim
  have claim : ∀ x y z : E, x ∈ K → y ∈ K → y ≠ 0 → z ∈ subfieldOf E p h (2 * n) →
      f x + x * ω = z * (f y + y * ω) → z ∈ subfieldOf E p h 1 := by
    intro x y z hx hy hy0 hz hP
    have hRy := hR y hy hy0
    have e : φ2 (f x + x * ω) * (f y + y * ω) = (f x + x * ω) * φ2 (f y + y * ω) := by
      rw [hP, map_mul, show φ2 z = z by rw [d2]; exact (hm2 z).mp hz]; ring
    rw [map_add, map_mul, hω2, map_add, map_mul, hω2] at e
    have e' : (φ2 (f x) * f y + A * (φ2 x * y) - (f x * φ2 (f y) + A * (x * φ2 y))) +
        (φ2 (f x) * y + φ2 x * f y + B * (φ2 x * y) - (f x * φ2 y + x * φ2 (f y) + B * (x * φ2 y))) * ω
        = 0 := by
      linear_combination e + (φ2 x * y - x * φ2 y) * hωq
    obtain ⟨e5, e6⟩ := indep _ _
      (sub_mem (add_mem (mul_mem (φ2K _ (fK x hx)) (fK y hy)) (mul_mem hAK (mul_mem (φ2K x hx) hy)))
        (add_mem (mul_mem (fK x hx) (φ2K _ (fK y hy))) (mul_mem hAK (mul_mem hx (φ2K y hy)))))
      (sub_mem (add_mem (add_mem (mul_mem (φ2K _ (fK x hx)) hy) (mul_mem (φ2K x hx) (fK y hy)))
          (mul_mem hBK (mul_mem (φ2K x hx) hy)))
        (add_mem (add_mem (mul_mem (fK x hx) (φ2K y hy)) (mul_mem hx (φ2K _ (fK y hy))))
          (mul_mem hBK (mul_mem hx (φ2K y hy))))) e'
    have e5' := sub_eq_zero.mp e5
    have e6' := sub_eq_zero.mp e6
    set s := x * φ2 y - y * φ2 x with hs
    have sK : s ∈ K := sub_mem (mul_mem hx (φ2K y hy)) (mul_mem hy (φ2K x hx))
    have hψs : ψ s = ψ x * ψ (φ2 y) - ψ y * ψ (φ2 x) := by rw [hs, map_sub, map_mul, map_mul]
    have E5 : a * φ2 a * ψ s = -(A * s) := by
      rw [hf, hf, map_mul, map_mul, cψ, cψ] at e5'
      rw [hψs, hs]; linear_combination -e5'
    have hs0 : s = 0 := by
      by_contra hsn
      have hsq : ψ s = s ^ (q ^ i - 1) * s := by
        rw [dψ, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
      have hc : a * φ2 a * s ^ (q ^ i - 1) = -A := by
        apply mul_right_cancel₀ hsn
        rw [mul_assoc (a * φ2 a), ← hsq, E5]; ring
      have hN1 : Nm (s ^ (q ^ i - 1)) = 1 := hNpow s sK hsn
      have hNa2 : Nm (φ2 a) = M ^ q ^ (2 * n) := by
        show ∏ j ∈ Finset.range n, (φ2 a) ^ Q3 ^ j = M
          ^ q ^ (2 * n)
        rw [d2, ScatCapsAux.prod_pow']
      have key := congrArg Nm hc
      rw [hNmul, hNmul, hN1, hNa2, show -A = (-1) * A by ring, hNmul, mul_one] at key
      -- the right side lies in 𝔽_q
      have hm1q : (Nm (-1)) ^ q = Nm (-1) := by
        apply Fn_norm; rw [← d1, map_neg, map_one]
      have hAq : (Nm A) ^ q = Nm A := Fn_norm A hAn
      set c := Nm (-1) * Nm A with hcdef
      have hcq : c ^ q = c := by rw [hcdef, mul_pow, hm1q, hAq]
      -- M * M^(q^(2n)) = c with c ∈ 𝔽_q and M ∈ 𝔽_{q^3}
      have hred : ∀ k, M ^ q ^ (3 * k) = M := by
        intro k; rw [pow_mul]; exact hfix M _ hMq3 k
      have hMq0 : M ^ q ≠ 0 := pow_ne_zero _ hM0
      apply hMnot
      rcases (by omega : (2 * n) % 3 = 1 ∨ (2 * n) % 3 = 2) with h1 | h2
      · have e : M ^ q ^ (2 * n) = M ^ q := by
          rw [← Nat.div_add_mod (2 * n) 3, h1, pow_add, pow_mul, pow_one, hred]
        rw [e] at key
        -- M * M^q = c, so M^q * M^(q^2) = c
        have key2 : M ^ q * M ^ q ^ 2 = c := by
          have := congrArg (· ^ q) key
          rw [mul_pow, hcq, ← pow_mul, ← pow_two q] at this
          exact this
        have hM2 : M ^ q ^ 2 = M := by
          apply mul_left_cancel₀ hMq0; rw [key2, ← key, mul_comm]
        have := congrArg (· ^ q) hM2
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hMq3] at this
        exact this.symm
      · have e : M ^ q ^ (2 * n) = M ^ q ^ 2 := by
          rw [← Nat.div_add_mod (2 * n) 3, h2, pow_add, pow_mul, hred]
        rw [e] at key
        have key2 : M ^ q * M = c := by
          have := congrArg (· ^ q) key
          rw [mul_pow, hcq, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hMq3] at this
          exact this
        -- M^q = M^(q^2)
        have hq12 : M ^ q = M ^ q ^ 2 := by
          apply mul_right_cancel₀ hM0; rw [key2, mul_comm, key]
        have := congrArg (· ^ q ^ 2) hq12
        rw [← pow_mul, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hMq3,
          show q ^ 2 * q ^ 2 = q ^ 3 * q by ring, pow_mul, hMq3] at this
        exact this.symm
    -- s = 0
    have hy2 : φ2 y ≠ 0 := by rw [d2]; exact pow_ne_zero _ hy0
    set α := x / y with hα
    have αK : α ∈ K := div_mem hx hy
    have hα2 : φ2 α = α := by
      rw [hα, map_div₀, div_eq_div_iff hy2 hy0]
      have := sub_eq_zero.mp hs0; linear_combination -this
    have hα1 : φ1 α = α := by have := r12 α αK; rwa [hα2] at this
    have hxα : x = α * y := by rw [hα]; field_simp
    have hfx : f x = ψ α * f y := by rw [hf, hf, hxα, map_mul]; ring
    have hψα2 : φ2 (ψ α) = ψ α := by rw [cψ, hα2]
    have hFx : φ2 (f x) = ψ α * φ2 (f y) := by rw [hfx, map_mul, hψα2]
    have hx2 : φ2 x = α * φ2 y := by rw [hxα, map_mul, hα2]
    rw [hFx, hx2, hfx, hxα] at e6'
    have key6 : (ψ α - α) * (φ2 (f y) * y - f y * φ2 y) = 0 := by linear_combination e6'
    have hψαα : ψ α = α := by
      by_contra hne
      have hfixy : φ2 (f y) * y = f y * φ2 y := by
        have := (mul_eq_zero.mp key6).resolve_left (sub_ne_zero.mpr hne)
        exact sub_eq_zero.mp this
      set β := f y / y with hβ
      have hβK : β ∈ K := div_mem (fK y hy) hy
      have hβ2 : φ2 β = β := by
        rw [hβ, map_div₀, div_eq_div_iff hy2 hy0]; linear_combination hfixy
      have hβ1 : β ^ q ^ n = β := by rw [← d1]; have := r12 β hβK; rwa [hβ2] at this
      have hβ0 : β ≠ 0 := by
        rw [hβ, hf, dψ]; exact div_ne_zero (mul_ne_zero ha.2 (pow_ne_zero _ hy0)) hy0
      have hyβ : y ^ (q ^ i - 1) = β / a := by
        rw [eq_div_iff ha.2, hβ, eq_div_iff hy0, hf, dψ]
        rw [show a * y ^ q ^ i = a * (y ^ (q ^ i - 1) * y) by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]]
        ring
      have hN1 : Nm (β / a) = 1 := by
        rw [← hyβ]; exact hNpow y hy hy0
      apply hMnot
      have : Nm β = Nm (β / a) * Nm a := by rw [← hNmul, div_mul_cancel₀ _ ha.2]
      rw [hN1, one_mul] at this
      rw [hM, ← this]; exact Fn_norm β hβ1
    -- α ∈ F_q
    have hαq : α ^ q = α := by
      have hcop : Nat.Coprime i n :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_left n 2) hgi.1
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
      have hαi : α ^ q ^ i = α := by rw [← dψ]; exact hψαα
      have hαn : α ^ q ^ n = α := by rw [← d1]; exact hα1
      have e1 : α ^ (q ^ i) ^ u = α := hfix α _ hαi u
      have e2 : α ^ (q ^ n) ^ (i * u / n) = α := hfix α _ hαn _
      have hdiv := Nat.div_add_mod (i * u) n
      rw [hu] at hdiv
      rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, pow_mul] at e1
      rw [e2] at e1
      exact e1
    rw [hm0]
    have hzα : z = α := by
      apply mul_right_cancel₀ hRy
      rw [← hP, hfx, hψαα, hxα]; ring
    rw [hzα, hαq]
  refine ⟨P.1, P.2.1, P.2.2.mpr ?_⟩
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, y, hx, hy, hy0, rfl⟩, hz⟩
    exact claim x y _ hx hy hy0 hz (div_mul_cancel₀ _ (hR y hy hy0)).symm
  · intro hz
    have h1 : (1 : E) ∈ K := one_mem _
    have hd := hR 1 h1 one_ne_zero
    refine ⟨⟨z, 1, ScatCapsAux.sub_le E p h q hq _ _ hz, h1, one_ne_zero, ?_⟩,
      ScatCapsAux.sub_le E p h q hq _ _ hz⟩
    have := hlin.2.2.2 ⟨z, hz⟩ 1 h1
    simp only [mul_one] at this
    rw [this, eq_div_iff hd]; ring

open ScatCaps.LinearSets

theorem ScatCapsAux.thm24 (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (hq3 : q % 3 = 1) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 3 * n - 1)
    (hgi : Nat.gcd i (2 * n) = 1 ∧ Nat.gcd i (3 * n) = 1)
    (a : E) (ha : a ∈ subfieldOf E p h (3 * n) ∧ a ≠ 0)
    (hNa : (relNorm q (3 * n) 1 a) ^ ((q - 1) / 3) ≠ 1)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) (3 * n) ∧
    IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
      (sec2Set (subfieldOf E p h (3 * n)) (monom q i a) ω) := by
  classical
  have hs' := hs
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs'
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  set K := subfieldOf E p h (3 * n) with hK
  have hmK : ∀ u, u ∈ K ↔ u ^ q ^ (3 * n) = u := ScatCapsAux.mem_sub E p h q (3 * n) hq
  have hm2 : ∀ u, u ∈ subfieldOf E p h (2 * n) ↔ u ^ q ^ (2 * n) = u :=
    ScatCapsAux.mem_sub E p h q (2 * n) hq
  have hm1 : ∀ u, u ∈ subfieldOf E p h n ↔ u ^ q ^ n = u := ScatCapsAux.mem_sub E p h q n hq
  have hm0 : ∀ u, u ∈ subfieldOf E p h 1 ↔ u ^ q = u := by
    intro u; rw [ScatCapsAux.mem_sub E p h q 1 hq, pow_one]
  have hfix : ∀ (w : E) (e : ℕ), w ^ e = w → ∀ v, w ^ e ^ v = w := by
    intro w e hw v; induction v with
    | zero => simp
    | succ v ih => rw [pow_succ, pow_mul, ih, hw]
  set φ1 := iterateFrobenius E p (h * n) with hφ1
  set φ2 := iterateFrobenius E p (h * (2 * n)) with hφ2
  set ψ := iterateFrobenius E p (h * i) with hψ
  have d1 : ∀ u, φ1 u = u ^ q ^ n := ScatCapsAux.frob_eq p h q hq n
  have d2 : ∀ u, φ2 u = u ^ q ^ (2 * n) := ScatCapsAux.frob_eq p h q hq (2 * n)
  have dψ : ∀ u, ψ u = u ^ q ^ i := ScatCapsAux.frob_eq p h q hq i
  have r11 : ∀ u, φ1 (φ1 u) = φ2 u := by
    intro u; rw [d1, d1, d2, ← pow_mul, ← pow_add, two_mul]
  have r12 : ∀ u ∈ K, φ1 (φ2 u) = u := by
    intro u hu; rw [d1, d2, ← pow_mul, ← pow_add, show 2 * n + n = 3 * n by ring, (hmK u).mp hu]
  have cψ : ∀ u, φ2 (ψ u) = ψ (φ2 u) := by
    intro u; rw [d2, dψ, dψ, d2, ← pow_mul, ← pow_mul, mul_comm]
  have φ2K : ∀ u ∈ K, φ2 u ∈ K := fun u hu => by rw [d2]; exact pow_mem hu _
  have F1K : ∀ u, u ∈ subfieldOf E p h n → u ∈ K := by
    intro u hu; rw [hm1] at hu; rw [hmK, show 3 * n = n + n + n by ring, pow_add, pow_add,
      pow_mul, pow_mul, hu, hu, hu]
  set f := monom q i a with hfdef
  have hf : ∀ u, f u = a * ψ u := fun u => by rw [hfdef, monom, dψ]
  have fK : ∀ u ∈ K, f u ∈ K := fun u hu => by
    rw [hf, dψ]; exact mul_mem ha.1 (pow_mem hu _)
  have hlin : IsLinearOn (subfieldOf E p h 1) K f := by
    refine ⟨by rw [hf, map_zero, mul_zero], fK, fun x y _ _ => by rw [hf, hf, hf, map_add]; ring,
      fun c x _ => ?_⟩
    have hc : ψ c = c := by rw [dψ]; exact hfix _ q ((hm0 c).mp c.2) i
    rw [hf, hf, map_mul, hc]; ring
  have hR := ScatCapsAux.core E p h q n hs f hlin ω hω
  have P := ScatCapsAux.prop21 E p h q n hs f hlin ω hω
  -- norm facts
  set Nm : E → E := fun x => ∏ j ∈ Finset.range (3 * n), x ^ q ^ j with hNm
  have hNmul : ∀ x y, Nm (x * y) = Nm x * Nm y := fun x y => ScatCapsAux.prod_mul' q (3 * n) x y
  have hMa : relNorm q (3 * n) 1 a = Nm a := ScatCapsAux.nm_def q (3 * n) a
  set M := Nm a with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ ha.2)
  have hMq : M ^ (q - 1) = 1 :=
    ScatCapsAux.pow_q_sub_one q (by omega) M (ScatCapsAux.prod_frob1 q _ (by omega) a ((hmK a).mp ha.1)) hM0
  set k := (q - 1) / 3 with hk
  have hk3 : 3 * k = q - 1 := by omega
  have hMk : M ^ k ≠ 1 := by rw [← hMa]; exact hNa
  -- F_n elements: norm is a cube of something with (q-1)-th power 1
  have cube : ∀ w : E, w ≠ 0 → w ^ q ^ n = w → M = Nm w → False := by
    intro w hw0 hw hMw
    have h3 := ScatCapsAux.prod_split3 q n w hw
    set T := ∏ j ∈ Finset.range n, w ^ q ^ j with hT
    have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hw0)
    have hTq : T ^ (q - 1) = 1 :=
      ScatCapsAux.pow_q_sub_one q (by omega) T (ScatCapsAux.prod_frob1 q n (by omega) w hw) hT0
    apply hMk
    rw [hMw, show Nm w = T ^ 3 from h3, ← pow_mul, hk3, hTq]
  -- ω data
  have hω2 : φ2 ω = ω := by rw [d2]; exact (hm2 ω).mp hω.1
  have hω0 : ω ≠ 0 := by
    intro h0; apply hω.2; rw [h0]; exact zero_mem _
  set B := ω + φ1 ω with hB
  set A := -(ω * φ1 ω) with hA
  have hωq : ω ^ 2 = B * ω + A := by rw [hB, hA]; ring
  have hA1 : φ1 A = A := by rw [hA, map_neg, map_mul, r11, hω2]; ring
  have hB1 : φ1 B = B := by rw [hB, map_add, r11, hω2]; ring
  have hAn : A ^ q ^ n = A := by rw [← d1]; exact hA1
  have hAK : A ∈ K := F1K A ((hm1 A).mpr hAn)
  have hBK : B ∈ K := F1K B ((hm1 B).mpr (by rw [← d1]; exact hB1))
  have hA0 : A ≠ 0 := by
    rw [hA]; exact neg_ne_zero.mpr (mul_ne_zero hω0 (by rw [d1]; exact pow_ne_zero _ hω0))
  have indep : ∀ u v : E, u ∈ K → v ∈ K → u + v * ω = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv huv
    by_cases hv0 : v = 0
    · subst hv0; simp at huv; exact ⟨huv, rfl⟩
    · exfalso; apply hω.2
      have hwK : ω ∈ K := by
        have : ω = -u / v := by field_simp; linear_combination huv
        rw [this]; exact div_mem (neg_mem hu) hv
      rw [hm1]
      have h3 := (hmK ω).mp hwK
      rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul, (hm2 ω).mp hω.1] at h3
      exact h3
  -- main claim
  have claim : ∀ x y z : E, x ∈ K → y ∈ K → y ≠ 0 → z ∈ subfieldOf E p h (2 * n) →
      f x + x * ω = z * (f y + y * ω) → z ∈ subfieldOf E p h 1 := by
    intro x y z hx hy hy0 hz hP
    have hRy := hR y hy hy0
    have e : φ2 (f x + x * ω) * (f y + y * ω) = (f x + x * ω) * φ2 (f y + y * ω) := by
      rw [hP, map_mul, show φ2 z = z by rw [d2]; exact (hm2 z).mp hz]; ring
    rw [map_add, map_mul, hω2, map_add, map_mul, hω2] at e
    have e' : (φ2 (f x) * f y + A * (φ2 x * y) - (f x * φ2 (f y) + A * (x * φ2 y))) +
        (φ2 (f x) * y + φ2 x * f y + B * (φ2 x * y) - (f x * φ2 y + x * φ2 (f y) + B * (x * φ2 y))) * ω
        = 0 := by
      linear_combination e + (φ2 x * y - x * φ2 y) * hωq
    obtain ⟨e5, e6⟩ := indep _ _
      (sub_mem (add_mem (mul_mem (φ2K _ (fK x hx)) (fK y hy)) (mul_mem hAK (mul_mem (φ2K x hx) hy)))
        (add_mem (mul_mem (fK x hx) (φ2K _ (fK y hy))) (mul_mem hAK (mul_mem hx (φ2K y hy)))))
      (sub_mem (add_mem (add_mem (mul_mem (φ2K _ (fK x hx)) hy) (mul_mem (φ2K x hx) (fK y hy)))
          (mul_mem hBK (mul_mem (φ2K x hx) hy)))
        (add_mem (add_mem (mul_mem (fK x hx) (φ2K y hy)) (mul_mem hx (φ2K _ (fK y hy))))
          (mul_mem hBK (mul_mem hx (φ2K y hy))))) e'
    have e5' := sub_eq_zero.mp e5
    have e6' := sub_eq_zero.mp e6
    set s := x * φ2 y - y * φ2 x with hs
    have sK : s ∈ K := sub_mem (mul_mem hx (φ2K y hy)) (mul_mem hy (φ2K x hx))
    have hψs : ψ s = ψ x * ψ (φ2 y) - ψ y * ψ (φ2 x) := by rw [hs, map_sub, map_mul, map_mul]
    have E5 : a * φ2 a * ψ s = -(A * s) := by
      rw [hf, hf, map_mul, map_mul, cψ, cψ] at e5'
      rw [hψs, hs]; linear_combination -e5'
    have hs0 : s = 0 := by
      by_contra hsn
      have hsq : ψ s = s ^ (q ^ i - 1) * s := by
        rw [dψ, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
      have hc : a * φ2 a * s ^ (q ^ i - 1) = -A := by
        apply mul_right_cancel₀ hsn
        rw [mul_assoc (a * φ2 a), ← hsq, E5]; ring
      have hN1 : Nm (s ^ (q ^ i - 1)) = 1 :=
        ScatCapsAux.prod_pow_sub_one q (3 * n) i (by omega) s ((hmK s).mp sK) hsn
      have hNa2 : Nm (φ2 a) = M := by
        show ∏ j ∈ Finset.range (3 * n), (φ2 a) ^ q ^ j = M
        rw [d2, ScatCapsAux.prod_pow', ScatCapsAux.prod_frobk q _ (by omega) a ((hmK a).mp ha.1)]
      have key := congrArg Nm hc
      rw [hNmul, hNmul, hN1, hNa2, show -A = (-1) * A by ring, hNmul] at key
      have hNA := ScatCapsAux.prod_split3 q n A hAn
      set T := ∏ j ∈ Finset.range n, A ^ q ^ j with hT
      have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hA0)
      have hTq : T ^ (q - 1) = 1 :=
        ScatCapsAux.pow_q_sub_one q (by omega) T (ScatCapsAux.prod_frob1 q n (by omega) A hAn) hT0
      have hm1sq : Nm (-1) ^ 2 = 1 := by
        rw [sq, ← hNmul]; norm_num
        show ∏ j ∈ Finset.range (3 * n), (1 : E) ^ q ^ j = 1
        simp
      have hNA' : Nm A = T ^ 3 := hNA
      rw [hNA'] at key
      have h4 : M ^ 4 = T ^ 6 := by
        have : (M * M * 1) ^ 2 = (Nm (-1) * T ^ 3) ^ 2 := by rw [key]
        rw [mul_pow (Nm (-1)), hm1sq] at this
        linear_combination this
      apply hMk
      have e4 : M ^ (4 * k) = 1 := by
        rw [pow_mul, h4, ← pow_mul, show 6 * k = 3 * k * 2 by ring, pow_mul, hk3, hTq, one_pow]
      have e3 : M ^ (3 * k) = 1 := by rw [hk3, hMq]
      have : M ^ (4 * k) = M ^ (3 * k) * M ^ k := by rw [← pow_add]; ring_nf
      rw [e4, e3, one_mul] at this
      exact this.symm
    -- s = 0
    have hy2 : φ2 y ≠ 0 := by rw [d2]; exact pow_ne_zero _ hy0
    set α := x / y with hα
    have αK : α ∈ K := div_mem hx hy
    have hα2 : φ2 α = α := by
      rw [hα, map_div₀, div_eq_div_iff hy2 hy0]
      have := sub_eq_zero.mp hs0; linear_combination -this
    have hα1 : φ1 α = α := by have := r12 α αK; rwa [hα2] at this
    have hxα : x = α * y := by rw [hα]; field_simp
    have hfx : f x = ψ α * f y := by rw [hf, hf, hxα, map_mul]; ring
    have hψα2 : φ2 (ψ α) = ψ α := by rw [cψ, hα2]
    have hFx : φ2 (f x) = ψ α * φ2 (f y) := by rw [hfx, map_mul, hψα2]
    have hx2 : φ2 x = α * φ2 y := by rw [hxα, map_mul, hα2]
    rw [hFx, hx2, hfx, hxα] at e6'
    have key6 : (ψ α - α) * (φ2 (f y) * y - f y * φ2 y) = 0 := by linear_combination e6'
    have hψαα : ψ α = α := by
      by_contra hne
      have hfixy : φ2 (f y) * y = f y * φ2 y := by
        have := (mul_eq_zero.mp key6).resolve_left (sub_ne_zero.mpr hne)
        exact sub_eq_zero.mp this
      set β := f y / y with hβ
      have hβK : β ∈ K := div_mem (fK y hy) hy
      have hβ2 : φ2 β = β := by
        rw [hβ, map_div₀, div_eq_div_iff hy2 hy0]; linear_combination hfixy
      have hβ1 : β ^ q ^ n = β := by rw [← d1]; have := r12 β hβK; rwa [hβ2] at this
      have hβ0 : β ≠ 0 := by
        rw [hβ, hf, dψ]; exact div_ne_zero (mul_ne_zero ha.2 (pow_ne_zero _ hy0)) hy0
      have hyβ : y ^ (q ^ i - 1) = β / a := by
        rw [eq_div_iff ha.2, hβ, eq_div_iff hy0, hf, dψ]
        rw [show a * y ^ q ^ i = a * (y ^ (q ^ i - 1) * y) by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]]
        ring
      have hN1 : Nm (β / a) = 1 := by
        rw [← hyβ]; exact ScatCapsAux.prod_pow_sub_one q (3 * n) i (by omega) y ((hmK y).mp hy) hy0
      apply cube β hβ0 hβ1
      have : Nm β = Nm (β / a) * Nm a := by rw [← hNmul, div_mul_cancel₀ _ ha.2]
      rw [this, hN1, one_mul]
    -- α ∈ F_q
    have hαq : α ^ q = α := by
      have hcop : Nat.Coprime i n :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_left n 2) hgi.1
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
      have hαi : α ^ q ^ i = α := by rw [← dψ]; exact hψαα
      have hαn : α ^ q ^ n = α := by rw [← d1]; exact hα1
      have e1 : α ^ (q ^ i) ^ u = α := hfix α _ hαi u
      have e2 : α ^ (q ^ n) ^ (i * u / n) = α := hfix α _ hαn _
      have hdiv := Nat.div_add_mod (i * u) n
      rw [hu] at hdiv
      rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, pow_mul] at e1
      rw [e2] at e1
      exact e1
    rw [hm0]
    have hzα : z = α := by
      apply mul_right_cancel₀ hRy
      rw [← hP, hfx, hψαα, hxα]; ring
    rw [hzα, hαq]
  refine ⟨P.1, P.2.1, P.2.2.mpr ?_⟩
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, y, hx, hy, hy0, rfl⟩, hz⟩
    exact claim x y _ hx hy hy0 hz (div_mul_cancel₀ _ (hR y hy hy0)).symm
  · intro hz
    have h1 : (1 : E) ∈ K := one_mem _
    have hd := hR 1 h1 one_ne_zero
    refine ⟨⟨z, 1, ScatCapsAux.sub_le E p h q hq _ _ hz, h1, one_ne_zero, ?_⟩,
      ScatCapsAux.sub_le E p h q hq _ _ hz⟩
    have := hlin.2.2.2 ⟨z, hz⟩ 1 h1
    simp only [mul_one] at this
    rw [this, eq_div_iff hd]; ring

open ScatCaps.LinearSets

lemma ScatCapsAux.gen_pow (E : Type*) [Field E] [Fintype E] (K : Subfield E) (N : ℕ)
    (hK : Nat.card K = N) :
    ∃ b : E, b ∈ K ∧ b ≠ 0 ∧ ∀ m, 0 < m → m < N - 1 → b ^ m ≠ 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = N - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hK]
  refine ⟨((g : K) : E), (g : K).2, ?_, ?_⟩
  · intro h0; exact g.ne_zero (Subtype.ext h0)
  · intro m hm hmN hb
    have hgm : g ^ m = 1 := by
      apply Units.ext; apply Subtype.ext
      simpa using hb
    have hd := orderOf_dvd_of_pow_eq_one hgm
    rw [hord] at hd
    exact absurd (Nat.le_of_dvd hm hd) (by omega)

lemma ScatCapsAux.exists_omega (E : Type*) [Field E] [Fintype E] (p h q n : ℕ) [ExpChar E p]
    (hq : q = p ^ h) (hq2 : 2 ≤ q) (hn : 1 ≤ n) (hcard : Fintype.card E = q ^ (6 * n)) :
    ∃ ω : E, ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n := by
  by_contra hne
  push_neg at hne
  have hsub : ((subfieldOf E p h (2 * n) : Subfield E) : Set E) ⊆ (subfieldOf E p h n : Set E) :=
    fun x hx => hne x hx
  have c2 := ScatCapsAux.card_sub E p h q (2 * n) (6 * n) hq hq2 (by omega) ⟨3, by ring⟩ hcard
  have c1 := ScatCapsAux.card_sub E p h q n (6 * n) hq hq2 (by omega) ⟨6, by ring⟩ hcard
  have hle := Nat.card_mono (Set.toFinite _) hsub
  simp only [SetLike.coe_sort_coe] at hle
  rw [c1, c2] at hle
  have := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : n < 2 * n)
  omega

lemma ScatCapsAux.geo (Q n : ℕ) (hQ : 1 ≤ Q) :
    (∑ j ∈ Finset.range n, Q ^ j) * (Q - 1) + 1 = Q ^ n := by
  have := geom_sum_mul_add (Q - 1) n
  rwa [Nat.sub_add_cancel hQ] at this

theorem solution (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (hcase : n % 3 ≠ 0 ∨ (n % 3 = 0 ∧ q % 3 = 1)) :
    ∃ U : Set E, IsFqSubspace (subfieldOf E p h 1) U ∧
      HasRank (subfieldOf E p h 1) U (3 * n) ∧
      IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n)) U := by
  classical
  obtain ⟨hp, hh, hq, hn, hcard⟩ := id hs
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  obtain ⟨ω, hω⟩ := ScatCapsAux.exists_omega E p h q n hq hq2 (by omega) hcard
  have hK := ScatCapsAux.card_sub E p h q (3 * n) (6 * n) hq hq2 (by omega) ⟨2, by ring⟩ hcard
  obtain ⟨b, hbK, hb0, hbm⟩ := ScatCapsAux.gen_pow E _ _ hK
  have hm0 : ∀ u : E, u ∈ subfieldOf E p h 1 ↔ u ^ q = u := by
    intro u; rw [ScatCapsAux.mem_sub E p h q 1 hq, pow_one]
  rcases hcase with h3 | ⟨h3, hq3⟩
  · refine ⟨_, ScatCapsAux.thm23 E p h q n hs h3 3 ⟨by omega, by omega⟩
      ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega),
        Nat.gcd_eq_left (dvd_mul_right 3 n)⟩ b ⟨hbK, hb0⟩ ?_ ω hω⟩
    intro hmem
    rw [hm0] at hmem
    unfold relNorm at hmem
    rw [show 3 * n / 3 = n by omega, Finset.prod_pow_eq_pow_sum, ← pow_mul] at hmem
    set S := ∑ j ∈ Finset.range n, q ^ (3 * j) with hS
    have hgeo : S * (q ^ 3 - 1) + 1 = q ^ (3 * n) := by
      have := ScatCapsAux.geo (q ^ 3) n (Nat.one_le_pow _ _ (by omega))
      rw [← pow_mul] at this
      rw [hS]; convert this using 3
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← pow_mul]
    have hSpos : 0 < S := by
      rw [hS]; exact Finset.sum_pos (fun j _ => by positivity) ⟨0, by simp; omega⟩
    have hlt : q - 1 < q ^ 3 - 1 := by
      have : q < q ^ 3 := by
        calc q = q ^ 1 := (pow_one q).symm
          _ < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      omega
    have h1 : S * (q - 1) < S * (q ^ 3 - 1) := Nat.mul_lt_mul_of_pos_left hlt hSpos
    have h2 : 0 < S * (q - 1) := Nat.mul_pos hSpos (by omega)
    have hb1 : b ^ (S * (q - 1)) = 1 := by
      have hS0 : b ^ S ≠ 0 := pow_ne_zero _ hb0
      apply mul_left_cancel₀ hS0
      rw [← pow_add, mul_one, show S + S * (q - 1) = S * q by
        conv_rhs => rw [show q = (q - 1) + 1 by omega]
        ring]
      exact hmem
    generalize S * (q - 1) = X at h1 h2 hb1
    generalize S * (q ^ 3 - 1) = Y at h1 hgeo
    exact hbm X h2 (by omega) hb1
  · refine ⟨_, ScatCapsAux.thm24 E p h q n hs hq3 1 ⟨le_refl 1, by omega⟩
      ⟨Nat.gcd_one_left _, Nat.gcd_one_left _⟩ b ⟨hbK, hb0⟩ ?_ ω hω⟩
    unfold relNorm
    rw [Nat.div_one]
    simp only [one_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    set S := ∑ j ∈ Finset.range (3 * n), q ^ j with hS
    have hgeo : S * (q - 1) + 1 = q ^ (3 * n) := ScatCapsAux.geo q (3 * n) (by omega)
    have hSpos : 0 < S := by
      rw [hS]; exact Finset.sum_pos (fun j _ => by positivity) ⟨0, by simp; omega⟩
    have hk1 : 1 ≤ (q - 1) / 3 := by omega
    have hk2 : (q - 1) / 3 < q - 1 := by omega
    have h1 : S * ((q - 1) / 3) < S * (q - 1) := Nat.mul_lt_mul_of_pos_left hk2 hSpos
    have h2 : 0 < S * ((q - 1) / 3) := Nat.mul_pos hSpos hk1
    generalize S * ((q - 1) / 3) = X at h1 h2 ⊢
    generalize S * (q - 1) = Y at h1 hgeo
    exact hbm X h2 (by omega)
