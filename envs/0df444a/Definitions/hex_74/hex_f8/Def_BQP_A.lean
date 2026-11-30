-- Prove2me | Definitions.hex_74.hex_f8.Def_BQP_A
-- name    : BQP_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:56.78394+00:00
-- url     : https://prove2.me/theorems/74f8dc12-ffb8-55e7-9673-3aa1800d5a56
-- title:
--   Basic lemmas: release vectors, reuse rule, sorting, bit lengths
-- statement:
--   Basic lemmas used throughout the formal proof of Theorem 1.1.
--
--   1. Release vectors: the minimum of a release vector, and domination up to a relabeling of machines, $r'\preceq r$ iff $r'_k\le r_{\sigma(k)}$ for a permutation $\sigma$. Replacing the minimum entries of two dominated vectors by values $x'\le x$ preserves domination.
--   2. Unfolding of the Bellman values $V$ and $V_{\mathrm{ord}}$, and existence of a class-first job.
--   3. Lemma 4.1 (the reuse rule): for $p>0$, $K\ge1$ and $g=p/K$, the map $R_p(s)=g(\lceil s/g\rceil+K)$ satisfies $s+p\le R_p(s)<s+(1+1/K)p$ and is non-decreasing.
--   4. Sorted release lists: inserting into the tail of a sorted vector equals sorting the vector with its minimum entry replaced.
--   5. Elementary bounds on binary lengths of natural numbers and reduced fractions under $+,-,\times,\div$ and ceiling.
--
--   These facts are shared by the value-function, dynamic-programming and running-time parts of the proof.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_ad.hex_b9.Def_BQP_Basic
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

theorem rmin_le [NeZero m] (r : Fin m → ℝ) (k : Fin m) : rmin r ≤ r k :=
  (Finset.univ.exists_min_image r Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ _)

theorem qmin_le [NeZero m] (A : Fin m → ℚ) (k : Fin m) : qmin A ≤ A k :=
  (Finset.univ.exists_min_image A Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ _)

theorem PermLE.refl (r : Fin m → ℝ) : PermLE r r := ⟨Equiv.refl _, fun _ => le_refl _⟩

theorem PermLE.trans {r₁ r₂ r₃ : Fin m → ℝ} (h₁ : PermLE r₁ r₂) (h₂ : PermLE r₂ r₃) :
    PermLE r₁ r₃ := by
  obtain ⟨σ, hσ⟩ := h₁
  obtain ⟨τ, hτ⟩ := h₂
  exact ⟨σ.trans τ, fun k => (hσ k).trans (hτ (σ k))⟩

theorem PermLE.of_le {r' r : Fin m → ℝ} (h : ∀ k, r' k ≤ r k) : PermLE r' r :=
  ⟨Equiv.refl _, h⟩

theorem PermLE.update_min {r' r : Fin m → ℝ} (h : PermLE r' r) {i' i : Fin m}
    (hi' : ∀ k, r' i' ≤ r' k) (hi : ∀ k, r i ≤ r k) {x' x : ℝ} (hx : x' ≤ x) :
    PermLE (Function.update r' i' x') (Function.update r i x) := by
  obtain ⟨σ, hσ⟩ := h
  set k0 := σ.symm i with hk0
  have hσk0 : σ k0 = i := by simp [hk0]
  refine ⟨(Equiv.swap i' k0).trans σ, fun k => ?_⟩
  simp only [Equiv.trans_apply]
  by_cases hk : k = i'
  · subst hk
    rw [Equiv.swap_apply_left, hσk0]
    simp [hx]
  · by_cases hk2 : k = k0
    · subst hk2
      rw [Equiv.swap_apply_right]
      have hne : σ i' ≠ i := by
        intro h; apply hk; rw [← hσk0] at h; exact (σ.injective h).symm
      rw [Function.update_of_ne hk, Function.update_of_ne hne]
      calc r' (σ.symm i) ≤ r (σ (σ.symm i)) := hσ _
        _ = r i := by simp
        _ ≤ r (σ i') := hi _
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk2]
      have hne : σ k ≠ i := by
        intro h; apply hk2; rw [← hσk0] at h; exact σ.injective h
      rw [Function.update_of_ne hk, Function.update_of_ne hne]
      exact hσ k

theorem PermLE.rmin_le [NeZero m] {r' r : Fin m → ℝ} (h : PermLE r' r) : rmin r' ≤ rmin r := by
  obtain ⟨σ, hσ⟩ := h
  calc rmin r' ≤ r' (σ.symm (rarg r)) := QP.rmin_le _ _
    _ ≤ r (σ (σ.symm (rarg r))) := hσ _
    _ = rmin r := by simp [rmin]

theorem V_eq [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) :
    V I r U = if h : U.Nonempty then U.inf' h (fun j =>
      rmin r + mu I j + (1 - pr I j) * V I r (U.erase j) +
        pr I j * V I (rsucc r (sz I j)) (U.erase j)) else 0 := by
  unfold V
  by_cases hU : U.Nonempty
  · rw [dif_pos hU]
    obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by
      have := hU.card_pos; omega⟩
    rw [hn, Vgen, dif_pos hU]
    apply Finset.inf'_congr _ rfl
    intro j hj
    rw [Finset.card_erase_of_mem hj, hn]
    rfl
  · rw [dif_neg hU]
    rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    rfl

theorem Vord_eq [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) :
    Vord I r U = if h : (cf I U).Nonempty then (cf I U).inf' h (fun j =>
      rmin r + mu I j + (1 - pr I j) * Vord I r (U.erase j) +
        pr I j * Vord I (rsucc r (sz I j)) (U.erase j)) else 0 := by
  unfold Vord
  have hsub : cf I U ⊆ U := by
    classical
    intro j hj; unfold cf at hj; exact (Finset.mem_filter.mp hj).1
  by_cases hU : U.Nonempty
  · obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by
      have := hU.card_pos; omega⟩
    rw [hn, Vgen]
    by_cases hc : (cf I U).Nonempty
    · rw [dif_pos hc, dif_pos hc]
      apply Finset.inf'_congr _ rfl
      intro j hj
      rw [Finset.card_erase_of_mem (hsub hj), hn]
      rfl
    · rw [dif_neg hc, dif_neg hc]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    have : ¬ (cf I ∅).Nonempty := by
      intro h; obtain ⟨x, hx⟩ := h; exact absurd (hsub hx) (Finset.notMem_empty _)
    rw [dif_neg this]
    rfl

theorem mem_cf {I : Instance N m} {U : Finset (Fin N)} {j : Fin N} :
    j ∈ cf I U ↔ ClassFirst I U j := by
  classical
  unfold cf
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1, h⟩

theorem exists_cf (I : Instance N m) (U : Finset (Fin N)) (x : Fin N) (hx : x ∈ U) :
    ∃ a ∈ cf I U, I.size a = I.size x ∧ (I.probability a < I.probability x ∨
      (I.probability a = I.probability x ∧ a.val ≤ x.val)) := by
  classical
  set S := U.filter (fun j => I.size j = I.size x)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, rfl⟩
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun j => toLex (I.probability j, j.val)) ⟨x, hxS⟩
  have haU : a ∈ U := (Finset.mem_filter.mp haS).1
  have hsa : I.size a = I.size x := (Finset.mem_filter.mp haS).2
  have key : ∀ i ∈ S, I.probability a < I.probability i ∨
      (I.probability a = I.probability i ∧ a.val ≤ i.val) := by
    intro i hi
    have := hmin i hi
    rw [Prod.Lex.toLex_le_toLex] at this
    exact this
  refine ⟨a, mem_cf.mpr ⟨haU, fun i hi hsi => ?_⟩, hsa, key x hxS⟩
  exact key i (Finset.mem_filter.mpr ⟨hi, hsi.trans hsa⟩)

theorem reuseReal_ge (p : ℝ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) (s : ℝ) :
    s + p ≤ reuseReal p K s := by
  unfold reuseReal
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : 0 < p / K := div_pos hp hKr
  have h1 : s / (p / K) ≤ (⌈s / (p / K)⌉ : ℝ) := Int.le_ceil _
  calc s + p = p / K * (s / (p / K) + K) := by field_simp
    _ ≤ p / K * ((⌈s / (p / K)⌉ : ℤ) + (K : ℝ)) := by gcongr

theorem reuseReal_lt (p : ℝ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) (s : ℝ) :
    reuseReal p K s < s + (1 + 1 / (K : ℝ)) * p := by
  unfold reuseReal
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : 0 < p / K := div_pos hp hKr
  have h1 : (⌈s / (p / K)⌉ : ℝ) < s / (p / K) + 1 := Int.ceil_lt_add_one _
  calc p / K * ((⌈s / (p / K)⌉ : ℤ) + (K : ℝ)) < p / K * (s / (p / K) + 1 + K) := by gcongr
    _ = s + (1 + 1 / (K : ℝ)) * p := by field_simp; ring

theorem reuseReal_mono (p : ℝ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) {s t : ℝ} (h : s ≤ t) :
    reuseReal p K s ≤ reuseReal p K t := by
  unfold reuseReal
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : 0 < p / K := div_pos hp hKr
  have : ⌈s / (p / K)⌉ ≤ ⌈t / (p / K)⌉ := Int.ceil_mono (by gcongr)
  have : ((⌈s / (p / K)⌉ : ℤ) : ℝ) ≤ ((⌈t / (p / K)⌉ : ℤ) : ℝ) := by exact_mod_cast this
  gcongr

theorem reuseRat_cast (p : ℚ) (K : ℕ) (s : ℚ) :
    ((reuseRat p K s : ℚ) : ℝ) = reuseReal (p : ℝ) K (s : ℝ) := by
  unfold reuseRat reuseReal
  have : ((s / (p / K) : ℚ) : ℝ) = (s : ℝ) / ((p : ℝ) / K) := by push_cast; rfl
  rw [← this, Rat.ceil_cast]
  push_cast
  rfl

theorem insertSorted_val (x : ℚ) (l : List ℚ) :
    (insertSorted x l).val = l.orderedInsert (· ≤ ·) x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.orderedInsert_cons]
    by_cases h : x ≤ y
    · rw [if_pos h]
      show (insertSorted x (y :: ys)).val = _
      simp only [insertSorted]
      simp [bind, qLe, h, pure]
    · rw [if_neg h, ← ih]
      simp only [insertSorted]
      simp [bind, qLe, h, pure]

namespace A

theorem sortedReleases_perm (xs : List ℚ) : (sortedReleases xs).Perm xs :=
  List.mergeSort_perm _ _

theorem sortedReleases_pairwise (xs : List ℚ) : (sortedReleases xs).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : ℚ => decide (x ≤ y))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by
      rcases le_total a b with h | h <;> simp [h]) xs
  exact h.imp (fun h => by simpa using h)

theorem eq_of_perm_sorted {l₁ l₂ : List ℚ} (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h₁ h₂ hp

theorem map_finRange_coe (A : Fin m → ℚ) :
    (((List.finRange m).map A : List ℚ) : Multiset ℚ) = (Finset.univ : Finset (Fin m)).val.map A := by
  rw [← Multiset.map_coe]
  congr 1

end A

theorem sortL_length (A : Fin m → ℚ) : (sortL A).length = m := by
  unfold sortL sortedReleases
  simp

theorem sortL_mem (A : Fin m → ℚ) (x : ℚ) : x ∈ sortL A ↔ ∃ i, A i = x := by
  unfold sortL sortedReleases
  simp

theorem sortL_sorted (A : Fin m → ℚ) : (sortL A).Pairwise (· ≤ ·) :=
  QP.A.sortedReleases_pairwise _

theorem sortL_headD [NeZero m] (A : Fin m → ℚ) (i : Fin m) (hi : ∀ k, A i ≤ A k) :
    (sortL A).headD 0 = A i := by
  have hlen := sortL_length A
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨a, l, hal⟩ : ∃ a l, sortL A = a :: l := by
    cases h : sortL A with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons a l => exact ⟨a, l, rfl⟩
  rw [hal]
  simp only [List.headD_cons]
  have hsorted := sortL_sorted A
  rw [hal, List.pairwise_cons] at hsorted
  have ha : a ∈ sortL A := by rw [hal]; exact List.mem_cons_self
  obtain ⟨j, hj⟩ := (sortL_mem A a).mp ha
  have hAi : A i ∈ sortL A := (sortL_mem A (A i)).mpr ⟨i, rfl⟩
  rw [hal] at hAi
  rcases List.mem_cons.mp hAi with h | h
  · exact h.symm
  · exact le_antisymm (hj ▸ hi j |>.trans' (le_refl _) |> fun _ => hsorted.1 _ h) (hj ▸ hi j)

theorem sortL_update_min [NeZero m] (A : Fin m → ℚ) (i : Fin m) (hi : ∀ k, A i ≤ A k) (x : ℚ) :
    (insertSorted x (sortL A).tail).val = sortL (Function.update A i x) := by
  rw [insertSorted_val]
  have hlen := sortL_length A
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨a, l, hal⟩ : ∃ a l, sortL A = a :: l := by
    cases h : sortL A with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons a l => exact ⟨a, l, rfl⟩
  have hhead := sortL_headD A i hi
  rw [hal] at hhead
  simp only [List.headD_cons] at hhead
  rw [hal, List.tail_cons]
  have hsorted := sortL_sorted A
  rw [hal, List.pairwise_cons] at hsorted
  apply QP.A.eq_of_perm_sorted (hsorted.2.orderedInsert _ _) (sortL_sorted _)

  rw [← Multiset.coe_eq_coe]
  have p1 : ((l.orderedInsert (· ≤ ·) x : List ℚ) : Multiset ℚ) = x ::ₘ (l : Multiset ℚ) := by
    rw [Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ _ _)]; rfl
  have p2 : ((sortL (Function.update A i x) : List ℚ) : Multiset ℚ) =
      (Finset.univ : Finset (Fin m)).val.map (Function.update A i x) := by
    unfold sortL
    rw [Multiset.coe_eq_coe.mpr (QP.A.sortedReleases_perm _), QP.A.map_finRange_coe]
  have p3 : ((sortL A : List ℚ) : Multiset ℚ) = (Finset.univ : Finset (Fin m)).val.map A := by
    unfold sortL
    rw [Multiset.coe_eq_coe.mpr (QP.A.sortedReleases_perm _), QP.A.map_finRange_coe]
  rw [p1, p2]
  have huniv : (Finset.univ : Finset (Fin m)).val = i ::ₘ ((Finset.univ : Finset (Fin m)).erase i).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i)]
  rw [hal, huniv, Multiset.map_cons] at p3
  rw [huniv, Multiset.map_cons, Function.update_self]
  have hrest : ((Finset.univ : Finset (Fin m)).erase i).val.map (Function.update A i x) =
      ((Finset.univ : Finset (Fin m)).erase i).val.map A := by
    apply Multiset.map_congr rfl
    intro k hk
    have : k ≠ i := by
      have := Finset.mem_erase.mp (Finset.mem_val.mp hk); exact this.1
    exact Function.update_of_ne this _ _
  rw [hrest]
  congr 1
  have : (a ::ₘ (l : Multiset ℚ)) = A i ::ₘ ((Finset.univ : Finset (Fin m)).erase i).val.map A := by
    rw [← p3]; rfl
  rw [hhead] at this
  exact (Multiset.cons_inj_right _).mp this

theorem sortL_const (c : ℚ) : sortL (fun _ : Fin m => c) = List.replicate m c := by
  apply QP.A.eq_of_perm_sorted (sortL_sorted _)
  · exact List.pairwise_replicate.mpr (Or.inr (le_refl c))
  · unfold sortL
    refine (QP.A.sortedReleases_perm _).trans ?_
    rw [List.map_const', List.length_finRange]

theorem firstMachine_spec [NeZero m] (F : Fin m → ℚ) (R : Finset (Fin N)) :
    ∃ i, firstMachine (⟨F, R⟩ : PhysicalDPState N m) = some i ∧ ∀ k, F i ≤ F k := by
  unfold firstMachine
  simp only
  set le : Fin m → Fin m → Bool := fun i j => decide (F i < F j ∨ (F i = F j ∧ i.val ≤ j.val))
  have htrans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at *
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · left; exact h1.trans h2
    · left; rw [← h2]; exact h1
    · left; rw [h1]; exact h2
    · right; exact ⟨h1.trans h2, h1'.trans h2'⟩
  have htot : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (F a) (F b) with h | h | h
    · left; left; exact h
    · rcases le_total a.val b.val with h' | h'
      · left; right; exact ⟨h, h'⟩
      · right; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hp := List.pairwise_mergeSort htrans htot (List.finRange m)
  have hperm := List.mergeSort_perm (List.finRange m) le
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  cases h : (List.finRange m).mergeSort le with
  | nil =>
    rw [h] at hperm
    have := hperm.length_eq; simp at this; omega
  | cons a l =>
    refine ⟨a, rfl, fun k => ?_⟩
    rw [h, List.pairwise_cons] at hp
    have hk : k ∈ a :: l := by rw [← h]; exact hperm.symm.subset (List.mem_finRange k)
    rcases List.mem_cons.mp hk with hk | hk
    · rw [hk]
    · have := hp.1 k hk
      simp only [le, decide_eq_true_eq] at this
      rcases this with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

namespace A

theorem lt_two_pow_natBits (n : ℕ) : n < 2 ^ natBits n := Nat.lt_log2_self

theorem natBits_le_of_lt {n e : ℕ} (he : 1 ≤ e) (h : n < 2 ^ e) : natBits n ≤ e := by
  unfold natBits
  by_cases hn : n = 0
  · subst hn; simp; omega
  · have := (Nat.log2_lt hn).mpr h; omega

end A

theorem natBits_pos (a : ℕ) : 1 ≤ natBits a := by unfold natBits; omega

theorem A.natBits_one : natBits 1 = 1 := by
  have := (Nat.log2_lt (n := 1) one_ne_zero (k := 1)).mpr (by norm_num)
  unfold natBits; omega

theorem natBits_mul_le (a b : ℕ) : natBits (a * b) ≤ natBits a + natBits b := by
  apply A.natBits_le_of_lt (by have := natBits_pos a; omega)
  rw [pow_add]
  calc a * b ≤ a * b := le_refl _
    _ < 2 ^ natBits a * 2 ^ natBits b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; simp
      · calc a * b < 2 ^ natBits a * b :=
              Nat.mul_lt_mul_of_pos_right (A.lt_two_pow_natBits a) hb
          _ ≤ 2 ^ natBits a * 2 ^ natBits b :=
              Nat.mul_le_mul_left _ (A.lt_two_pow_natBits b).le

theorem natBits_mono {a b : ℕ} (h : a ≤ b) : natBits a ≤ natBits b :=
  A.natBits_le_of_lt (natBits_pos b) (lt_of_le_of_lt h (A.lt_two_pow_natBits b))

theorem natBits_le_self (a : ℕ) : natBits a ≤ a + 1 :=
  A.natBits_le_of_lt (by omega) (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (Nat.le_succ a)))

namespace A

theorem natBits_add_le (a b : ℕ) : natBits (a + b) ≤ natBits a + natBits b := by
  apply natBits_le_of_lt (by have := natBits_pos a; omega)
  have ha := lt_two_pow_natBits a
  have hb := lt_two_pow_natBits b
  have h1 : 2 ≤ 2 ^ natBits a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ natBits a := Nat.pow_le_pow_right (by norm_num) (natBits_pos a)
  have h2 : 2 ≤ 2 ^ natBits b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ natBits b := Nat.pow_le_pow_right (by norm_num) (natBits_pos b)
  rw [pow_add]
  nlinarith

theorem num_den_div (z : ℤ) (D : ℕ) (hD : 0 < D) :
    ((z : ℚ) / D).num.natAbs ≤ z.natAbs ∧ ((z : ℚ) / D).den ≤ D := by
  have hq : ((z : ℚ) / D) = Rat.divInt z D := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hq]
  constructor
  · have h := Rat.num_dvd z (b := (D : ℤ)) (by exact_mod_cast hD.ne')
    rcases Nat.eq_zero_or_pos z.natAbs with hz | hz
    · have : z = 0 := by omega
      subst this; simp
    · exact Nat.le_of_dvd hz (Int.natAbs_dvd_natAbs.mpr h)
  · have h := Rat.den_dvd z (D : ℤ)
    have : (Rat.divInt z D).den ∣ D := by exact_mod_cast h
    exact Nat.le_of_dvd hD this

theorem ratBits_le_of_eq (x : ℚ) (z : ℤ) (D : ℕ) (hD : 0 < D) (h : x = z / D) :
    ratBits x ≤ natBits z.natAbs + natBits D := by
  obtain ⟨h1, h2⟩ := num_den_div z D hD
  rw [h]; unfold ratBits
  exact Nat.add_le_add (natBits_mono h1) (natBits_mono h2)

end A

theorem ratBits_neg (a : ℚ) : ratBits (-a) = ratBits a := by
  unfold ratBits; simp

theorem two_le_ratBits (a : ℚ) : 2 ≤ ratBits a := by
  unfold ratBits; have := natBits_pos a.num.natAbs; have := natBits_pos a.den; omega

theorem ratBits_natCast (n : ℕ) : ratBits (n : ℚ) = natBits n + 1 := by
  unfold ratBits; simp [A.natBits_one]

theorem ratBits_intCast (z : ℤ) : ratBits (z : ℚ) = natBits z.natAbs + 1 := by
  unfold ratBits; simp [A.natBits_one]

theorem ratBits_add_le (a b : ℚ) : ratBits (a + b) ≤ 2 * (ratBits a + ratBits b) := by
  have hda : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hdb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have heq : a + b = ((a.num * b.den + b.num * a.den : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
    push_cast
    rw [eq_div_iff (by positivity)]
    nth_rewrite 1 [← Rat.num_div_den a]
    nth_rewrite 1 [← Rat.num_div_den b]
    field_simp
  have h := A.ratBits_le_of_eq _ _ _ (Nat.mul_pos a.den_pos b.den_pos) heq
  have h1 : (a.num * b.den + b.num * a.den : ℤ).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    calc (a.num * b.den + b.num * a.den : ℤ).natAbs
        ≤ (a.num * b.den : ℤ).natAbs + (b.num * a.den : ℤ).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; simp
  have h2 := natBits_mono h1
  have h3 := A.natBits_add_le (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h4 := natBits_mul_le a.num.natAbs b.den
  have h5 := natBits_mul_le b.num.natAbs a.den
  have h6 := natBits_mul_le a.den b.den
  unfold ratBits at *
  omega

theorem ratBits_sub_le (a b : ℚ) : ratBits (a - b) ≤ 2 * (ratBits a + ratBits b) := by
  rw [sub_eq_add_neg]
  have := ratBits_add_le a (-b)
  rw [ratBits_neg] at this
  exact this

theorem ratBits_mul_le (a b : ℚ) : ratBits (a * b) ≤ ratBits a + ratBits b := by
  have heq : a * b = ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
    push_cast
    nth_rewrite 1 [← Rat.num_div_den a]
    nth_rewrite 1 [← Rat.num_div_den b]
    field_simp
  have h := A.ratBits_le_of_eq _ _ _ (Nat.mul_pos a.den_pos b.den_pos) heq
  rw [Int.natAbs_mul] at h
  have h4 := natBits_mul_le a.num.natAbs b.num.natAbs
  have h6 := natBits_mul_le a.den b.den
  unfold ratBits at *
  omega

namespace A
theorem ratBits_inv_le (b : ℚ) : ratBits b⁻¹ ≤ ratBits b := by
  rcases lt_trichotomy b.num 0 with h | h | h
  · have heq : b⁻¹ = ((-(b.den : ℤ) : ℤ) : ℚ) / ((b.num.natAbs : ℕ) : ℚ) := by
      have e1 : ((b.num.natAbs : ℕ) : ℚ) = -(b.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [e1]
      nth_rewrite 1 [← Rat.num_div_den b]
      have : (b.num : ℚ) ≠ 0 := by exact_mod_cast h.ne
      have : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
      push_cast
      field_simp
    have := ratBits_le_of_eq _ _ _ (by omega) heq
    unfold ratBits at *
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this
    omega
  · have : b = 0 := Rat.zero_iff_num_zero.mpr h
    subst this; simp
  · have heq : b⁻¹ = (((b.den : ℤ) : ℤ) : ℚ) / ((b.num.natAbs : ℕ) : ℚ) := by
      have e1 : ((b.num.natAbs : ℕ) : ℚ) = (b.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
      rw [e1]
      nth_rewrite 1 [← Rat.num_div_den b]
      have : (b.num : ℚ) ≠ 0 := by exact_mod_cast h.ne'
      have : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
      push_cast
      field_simp
    have := ratBits_le_of_eq _ _ _ (by omega) heq
    unfold ratBits at *
    simp only [Int.natAbs_natCast] at this
    omega
end A

theorem ratBits_div_le (a b : ℚ) : ratBits (a / b) ≤ ratBits a + ratBits b := by
  rw [div_eq_mul_inv]
  exact (ratBits_mul_le a b⁻¹).trans (by have := A.ratBits_inv_le b; omega)

theorem ratBits_ceil_le (a : ℚ) : ratBits ((⌈a⌉ : ℤ) : ℚ) ≤ ratBits a + 2 := by
  rw [ratBits_intCast]
  have h1 : (⌈a⌉).natAbs ≤ a.num.natAbs + 1 := by
    have hc1 : a ≤ ⌈a⌉ := Int.le_ceil a
    have hc2 : (⌈a⌉ : ℚ) < a + 1 := Int.ceil_lt_add_one a
    have hnum : |a| ≤ (a.num.natAbs : ℚ) := by
      have e : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
      have e2 : ((a.num.natAbs : ℕ) : ℚ) = |(a.num : ℚ)| := by
        rw [Nat.cast_natAbs]; push_cast; rfl
      have hd : (1 : ℚ) ≤ a.den := by exact_mod_cast a.den_pos
      rw [e2, e, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < a.den)]
      nlinarith [abs_nonneg a]
    have : |((⌈a⌉ : ℤ) : ℚ)| ≤ (a.num.natAbs : ℚ) + 1 := by
      rw [abs_le]; constructor
      · have := neg_abs_le a; linarith
      · have := le_abs_self a; linarith
    have : ((⌈a⌉).natAbs : ℚ) ≤ (a.num.natAbs : ℚ) + 1 := by
      rw [Nat.cast_natAbs]; push_cast; exact this
    exact_mod_cast this
  have h2 := natBits_mono h1
  have h3 := A.natBits_add_le a.num.natAbs 1
  have h4 : natBits 1 = 1 := A.natBits_one
  unfold ratBits
  have := natBits_pos a.den
  omega

theorem ratBits_le_of_mul (x : ℚ) (D M : ℕ) (hD : 0 < D) (hint : ∃ z : ℤ, x * D = z)
    (hM : |x| ≤ M) : ratBits x ≤ natBits (M * D) + natBits D := by
  obtain ⟨z, hz⟩ := hint
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have heq : x = z / D := by rw [eq_div_iff hDq.ne']; exact hz
  have h := A.ratBits_le_of_eq x z D hD heq
  have hzM : z.natAbs ≤ M * D := by
    have : |(z : ℚ)| ≤ M * D := by
      rw [← hz, abs_mul, abs_of_pos hDq]
      exact mul_le_mul_of_nonneg_right hM hDq.le
    have : ((z.natAbs : ℕ) : ℚ) ≤ ((M * D : ℕ) : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact_mod_cast this
    exact_mod_cast this
  have := natBits_mono hzM
  omega

end QP
end BernoulliQPTAS.Scheduling

end


