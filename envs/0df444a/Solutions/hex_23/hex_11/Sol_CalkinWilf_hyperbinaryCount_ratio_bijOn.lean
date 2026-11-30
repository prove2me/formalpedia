-- Prove2me | solution 1 for CalkinWilf.hyperbinaryCount_ratio_bijOn
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T22:31:04.245851+00:00
-- url     : https://prove2.me/submissions/68fa4b79-b294-443a-ae8b-3d8ee3f4168f

import Mathlib
import Definitions.hex_50.hex_03.Def_CalkinWilf_hyperbinaryCount

/-! Proof outline (Calkin–Wilf 2000, p.362).
A representation `c` of `n` splits as its lowest digit `c 0` and the shifted `sh c`, with
`n = c 0 + 2 * ws (sh c)`. For `n = 2m+1` the digit is 1, so reps of `2m+1` match reps of `m`;
for `n = 2m+2` the digit is 2 (reps of `m`) or 0 (reps of `m+1`). Finiteness follows by strong
induction along the same equivalences; `b 0 = 1` because a zero weighted sum forces `c = 0`. -/

/-! BijOn: `b > 0`; equal reduced ratios give equal pairs `(b n, b(n+1))`, and the pair
determines `n` (odd `n` has `b n < b(n+1)`, even `n ≥ 2` has `>`, `n = 0` has `=`); every reduced
`(r, s)` is a pair by strong induction on `r + s` via the parent `(r, s-r)` or `(r-s, s)`. -/


namespace CalkinWilfAux

open CalkinWilf Finsupp

/-- Weighted sum `∑ c i * 2 ^ i`. -/
def ws (c : ℕ →₀ ℕ) : ℕ := c.sum fun i k => k * 2 ^ i

/-- Shift down: `sh c i = c (i + 1)`. -/
noncomputable def sh (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c.comapDomain Nat.succ Nat.succ_injective.injOn

/-- Put `a` at `0` and `d` shifted up by one. -/
noncomputable def un (a : ℕ) (d : ℕ →₀ ℕ) : ℕ →₀ ℕ := single 0 a + mapDomain Nat.succ d

lemma sh_apply (c : ℕ →₀ ℕ) (i : ℕ) : sh c i = c (i + 1) := by
  simp [sh, comapDomain_apply]

lemma un_zero (a : ℕ) (d : ℕ →₀ ℕ) : un a d 0 = a := by
  simp [un, mapDomain_of_notMem_range]

lemma un_succ (a : ℕ) (d : ℕ →₀ ℕ) (j : ℕ) : un a d (j + 1) = d j := by
  simp only [un, coe_add, Pi.add_apply]
  rw [single_eq_of_ne (by omega), zero_add]
  exact mapDomain_apply Nat.succ_injective d j

lemma sh_un (a : ℕ) (d : ℕ →₀ ℕ) : sh (un a d) = d := by
  ext j; rw [sh_apply, un_succ]

lemma un_sh (c : ℕ →₀ ℕ) : un (c 0) (sh c) = c := by
  ext i; rcases i with _ | j
  · exact un_zero _ _
  · rw [un_succ, sh_apply]

lemma ws_un (a : ℕ) (d : ℕ →₀ ℕ) : ws (un a d) = a + 2 * ws d := by
  unfold ws un
  rw [sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), sum_single_index (by simp),
    sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  apply Finsupp.sum_congr
  intro i _; ring

lemma ws_eq (c : ℕ →₀ ℕ) : ws c = c 0 + 2 * ws (sh c) := by
  conv_lhs => rw [← un_sh c]
  exact ws_un _ _

lemma rep_iff (n : ℕ) (c : ℕ →₀ ℕ) :
    IsHyperbinaryRep n c ↔ (c 0 ≤ 2 ∧ ∀ i, sh c i ≤ 2) ∧ c 0 + 2 * ws (sh c) = n := by
  unfold IsHyperbinaryRep
  rw [show (c.sum fun i k => k * 2 ^ i) = ws c from rfl, ws_eq]
  simp only [sh_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 0, fun i => h1 _⟩, h2⟩
  · rintro ⟨⟨h1, h1'⟩, h2⟩
    refine ⟨fun i => ?_, h2⟩
    rcases i with _ | i
    · exact h1
    · exact h1' i

/-- Representations of `n = a + 2m` with lowest digit `a` match representations of `m`. -/
noncomputable def eqv (n a m : ℕ) (ha : a ≤ 2) (hn : n = a + 2 * m) :
    {c // IsHyperbinaryRep n c ∧ c 0 = a} ≃ {d // IsHyperbinaryRep m d} where
  toFun x := ⟨sh x.1, by
    obtain ⟨c, hc, h0⟩ := x
    rw [rep_iff] at hc
    refine ⟨hc.1.2, ?_⟩
    show ws (sh c) = m
    omega⟩
  invFun y := ⟨un a y.1, by
    obtain ⟨d, hd⟩ := y
    refine ⟨?_, un_zero _ _⟩
    rw [rep_iff, sh_un, un_zero]
    exact ⟨⟨ha, hd.1⟩, by rw [hn, show ws d = m from hd.2]⟩⟩
  left_inv x := by
    obtain ⟨c, hc, h0⟩ := x
    subst h0
    exact Subtype.ext (un_sh c)
  right_inv y := Subtype.ext (sh_un _ _)

noncomputable def eOdd (m : ℕ) :
    {c // IsHyperbinaryRep (2 * m + 1) c} ≃ {d // IsHyperbinaryRep m d} :=
  (Equiv.subtypeEquivRight fun c => by
    constructor
    · intro h
      refine ⟨h, ?_⟩
      have := (rep_iff _ c).1 h
      omega
    · exact fun h => h.1).trans (eqv (2 * m + 1) 1 m (by norm_num) (by ring))

noncomputable def eEven (m : ℕ) :
    {c // IsHyperbinaryRep (2 * m + 2) c} ≃
      {d // IsHyperbinaryRep m d} ⊕ {d // IsHyperbinaryRep (m + 1) d} := by
  classical
  refine (Equiv.subtypeEquivRight (q := fun c =>
      (IsHyperbinaryRep (2 * m + 2) c ∧ c 0 = 2) ∨ (IsHyperbinaryRep (2 * m + 2) c ∧ c 0 = 0))
      fun c => ?_).trans ((subtypeOrEquiv _ _ ?_).trans
      (Equiv.sumCongr (eqv _ 2 m (by norm_num) (by ring)) (eqv _ 0 (m + 1) (by norm_num) (by ring))))
  · constructor
    · intro h
      have := (rep_iff _ c).1 h
      by_cases h2 : c 0 = 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (h | h) <;> exact h.1
  · intro r hp hq c hrc
    have h1 := (hp c hrc).2
    have h2 := (hq c hrc).2
    rw [h1] at h2
    exact absurd h2 (by norm_num)

lemma card_zero : hyperbinaryCount 0 = 1 := by
  unfold hyperbinaryCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨0, by simp [IsHyperbinaryRep]⟩⟩⟩
  have key : ∀ x : {c // IsHyperbinaryRep 0 c}, x.1 = 0 := by
    rintro ⟨c, -, hc⟩
    ext i
    by_contra h
    have hi : i ∈ c.support := mem_support_iff.2 h
    rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hc
    have := hc i hi
    simp only [mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
      or_false] at this
    exact h this
  rw [key x, key y]

lemma finite_rep (n : ℕ) : Finite {c // IsHyperbinaryRep n c} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | j
    · apply Nat.finite_of_card_ne_zero
      have := card_zero
      unfold hyperbinaryCount at this
      rw [this]; norm_num
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      have := ih j (by omega)
      have := ih (j + 1) (by omega)
      exact Finite.of_equiv _ (eEven j).symm
  · have := ih j (by omega)
    exact Finite.of_equiv _ (eOdd j).symm

lemma recurrence : hyperbinaryCount 0 = 1 ∧
      ∀ n : ℕ, hyperbinaryCount (2 * n + 1) = hyperbinaryCount n ∧
        hyperbinaryCount (2 * n + 2) = hyperbinaryCount n + hyperbinaryCount (n + 1) := by
  refine ⟨card_zero, fun n => ⟨Nat.card_congr (eOdd n), ?_⟩⟩
  have := finite_rep n
  have := finite_rep (n + 1)
  unfold hyperbinaryCount
  rw [Nat.card_congr (eEven n), Nat.card_sum]

/-! Everything below uses only the recurrence. -/

section abstract

variable (b : ℕ → ℕ) (h0 : b 0 = 1)
  (h : ∀ n : ℕ, b (2 * n + 1) = b n ∧ b (2 * n + 2) = b n + b (n + 1))
include h0 h

lemma shape (n : ℕ) : (n = 0 ∧ b n = 1 ∧ b (n + 1) = 1) ∨
    (∃ j, n = 2 * j + 1 ∧ b n = b j ∧ b (n + 1) = b j + b (j + 1)) ∨
    (∃ j, n = 2 * j + 2 ∧ b n = b j + b (j + 1) ∧ b (n + 1) = b (j + 1)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | j
    · left; have := (h 0).1; simp only [mul_zero, zero_add] at this; simp [h0, this]
    · right; right
      refine ⟨j, by ring, ?_, ?_⟩
      · rw [show 2 * (j + 1) = 2 * j + 2 by ring, (h j).2]
      · rw [show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 by ring, (h (j + 1)).1]
  · right; left
    exact ⟨j, rfl, (h j).1, by rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, (h j).2]⟩

lemma pos (n : ℕ) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases shape b h0 h n with ⟨-, h1, -⟩ | ⟨j, rfl, h1, -⟩ | ⟨j, rfl, h1, -⟩
  · omega
  · rw [h1]; exact ih j (by omega)
  · rw [h1]; have := ih j (by omega); omega

lemma coprime (n : ℕ) : Nat.Coprime (b n) (b (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases shape b h0 h n with ⟨-, h1, -⟩ | ⟨j, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩
  · rw [h1]; exact Nat.coprime_one_left _
  · rw [h1, h2, Nat.coprime_self_add_right]; exact ih j (by omega)
  · rw [h1, h2, Nat.coprime_add_self_left]; exact ih j (by omega)

lemma pair_inj (n : ℕ) : ∀ m, b n = b m → b (n + 1) = b (m + 1) → n = m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m e1 e2
  have P := pos b h0 h
  rcases shape b h0 h n with ⟨rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩ <;>
  rcases shape b h0 h m with ⟨rfl, h3, h4⟩ | ⟨k, rfl, h3, h4⟩ | ⟨k, rfl, h3, h4⟩
  · rfl
  · have := P (k + 1); omega
  · have := P k; omega
  · have := P (j + 1); omega
  · have := ih j (by omega) k (by omega) (by omega); omega
  · have := P k; have := P (j + 1); omega
  · have := P j; omega
  · have := P j; have := P (k + 1); omega
  · have := ih j (by omega) k (by omega) (by omega); omega

lemma surj : ∀ r s, 0 < r → 0 < s → Nat.Coprime r s → ∃ n, b n = r ∧ b (n + 1) = s := by
  intro r s
  induction hk : r + s using Nat.strong_induction_on generalizing r s with
  | _ k ih =>
  intro hr hs hc
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · obtain ⟨n, h1, h2⟩ := ih (r + (s - r)) (by omega) r (s - r) rfl hr (by omega)
      ((Nat.coprime_sub_self_right hlt.le).2 hc)
    refine ⟨2 * n + 1, by rw [(h n).1, h1], ?_⟩
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, (h n).2, h1, h2]; omega
  · have : r = 1 := (Nat.coprime_self r).1 hc
    subst this
    refine ⟨0, h0, ?_⟩
    have := (h 0).1; simp only [mul_zero, zero_add] at this; rw [this, h0]
  · obtain ⟨n, h1, h2⟩ := ih (r - s + s) (by omega) (r - s) s rfl (by omega) hs
      ((Nat.coprime_sub_self_left hgt.le).2 hc)
    refine ⟨2 * n + 2, by rw [(h n).2, h1, h2]; omega, ?_⟩
    rw [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, (h (n + 1)).1, h2]

lemma bij : Set.BijOn (fun n : ℕ => (b n : ℚ) / b (n + 1)) Set.univ {q : ℚ | 0 < q} := by
  have P := pos b h0 h
  have C := coprime b h0 h
  refine ⟨fun n _ => ?_, fun n _ m _ hnm => ?_, fun q hq => ?_⟩
  · have := P n; have := P (n + 1)
    show (0 : ℚ) < (b n : ℚ) / b (n + 1)
    positivity
  · have := P (n + 1); have := P (m + 1)
    simp only at hnm
    rw [div_eq_div_iff (by positivity) (by positivity)] at hnm
    norm_cast at hnm
    have d1 : b n ∣ b m := (C n).dvd_of_dvd_mul_right ⟨b (m + 1), by rw [hnm]⟩
    have d2 : b m ∣ b n := (C m).dvd_of_dvd_mul_right ⟨b (n + 1), by rw [← hnm]⟩
    have e1 := Nat.dvd_antisymm d1 d2
    rw [e1] at hnm
    have e2 := Nat.eq_of_mul_eq_mul_left (P m) hnm
    exact pair_inj b h0 h n m e1 e2.symm
  · have hq' : (0 : ℚ) < q := hq
    have hnum : 0 < q.num := Rat.num_pos.2 hq'
    obtain ⟨n, h1, h2⟩ := surj b h0 h q.num.natAbs q.den (Int.natAbs_pos.2 hnum.ne') q.den_pos
      q.reduced
    refine ⟨n, Set.mem_univ _, ?_⟩
    show (b n : ℚ) / b (n + 1) = q
    rw [h1, h2]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    rw [this]; exact Rat.num_div_den q

end abstract

end CalkinWilfAux

open CalkinWilf in
theorem solution :
    Set.BijOn (fun n : ℕ => (hyperbinaryCount n : ℚ) / hyperbinaryCount (n + 1))
      Set.univ {q : ℚ | 0 < q} :=
  CalkinWilfAux.bij _ CalkinWilfAux.recurrence.1 CalkinWilfAux.recurrence.2
