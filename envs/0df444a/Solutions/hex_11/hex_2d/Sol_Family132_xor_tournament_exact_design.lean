-- Prove2me | solution 1 for Family132.xor_tournament_exact_design
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-16T00:51:08.311405+00:00
-- url     : https://prove2.me/submissions/46e97560-ce28-4b5a-8fc5-0da9b1fcc726

import Mathlib

/-
Copyright (c) 2026 Alexander Richard Towell. Released under the MIT license.
Formalized with substantial OpenAI Codex assistance from the written
Towell/Claude dyadic proof; Pico independently checked finite instances.
-/

namespace Family132

/-- Python's `bit_length(x XOR y)`, including label zero on the diagonal. -/
def label (x y : ℕ) : ℕ := Nat.size (x ^^^ y)

/-- Only the induced orientation on the chosen set is relevant. -/
def TournamentOn (S : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  (∀ x ∈ S, ¬ R x x) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, R x y → ¬ R y x)

/-- Every vertex has a single label on all of its incoming edges in S.
Vertices with no incoming edges impose no condition. -/
def Bad (S : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x z → R y z → label x z = label y z

theorem label_self (x : ℕ) : label x x = 0 := by simp [label]

theorem label_comm (x y : ℕ) : label x y = label y x := by
  simp [label, Nat.xor_comm]

theorem label_le_of_same_bit {x y h : ℕ} (bound : label x y ≤ h + 1)
    (same : x.testBit h = y.testBit h) : label x y ≤ h := by
  apply Nat.size_le.mpr
  by_contra hn
  have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (Nat.le_of_not_gt hn) (Nat.size_le.mp bound)
  simp [Nat.testBit_xor, same] at ht

theorem label_eq_of_different_bit {x y h : ℕ} (bound : label x y ≤ h + 1)
    (diff : x.testBit h ≠ y.testBit h) : label x y = h + 1 := by
  have ht : (x ^^^ y).testBit h = true := by
    simp only [Nat.testBit_xor]
    cases hx : x.testBit h <;> cases hy : y.testBit h <;> simp_all
  have hl : h < label x y := Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit ht)
  omega

theorem tournament_mono {S T : Finset ℕ} {R : ℕ → ℕ → Prop}
    (h : TournamentOn S R) (sub : T ⊆ S) : TournamentOn T R := by
  exact ⟨fun x hx => h.1 x (sub hx),
    fun x hx y hy hxy => h.2.1 x (sub hx) y (sub hy) hxy,
    fun x hx y hy hxy => h.2.2 x (sub hx) y (sub hy) hxy⟩

theorem bad_mono {S T : Finset ℕ} {R : ℕ → ℕ → Prop}
    (h : Bad S R) (sub : T ⊆ S) : Bad T R := by
  exact fun x hx y hy z hz => h x (sub hx) y (sub hy) z (sub hz)

theorem exists_internal_edge {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (t : TournamentOn S R) (hc : 1 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, R x y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
  rcases t.2.1 x hx y hy hxy with he | he
  · exact ⟨x, hx, y, hy, he⟩
  · exact ⟨y, hy, x, hx, he⟩

/-- Two separated label clusters cannot both contain an internal edge. -/
theorem one_part_small {S A B : Finset ℕ} {R : ℕ → ℕ → Prop} {h : ℕ}
    (t : TournamentOn S R) (bad : Bad S R)
    (ha : A ⊆ S) (hb : B ⊆ S) (disj : Disjoint A B)
    (la : ∀ x ∈ A, ∀ y ∈ A, label x y ≤ h)
    (lb : ∀ x ∈ B, ∀ y ∈ B, label x y ≤ h)
    (cross : ∀ x ∈ A, ∀ y ∈ B, label x y = h + 1) :
    A.card ≤ 1 ∨ B.card ≤ 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨a, haA, u, huA, hau⟩ := exists_internal_edge (tournament_mono t ha) hn.1
  obtain ⟨b, hbB, v, hvB, hbv⟩ := exists_internal_edge (tournament_mono t hb) hn.2
  have huv : u ≠ v := by
    intro he
    exact Finset.disjoint_left.mp disj huA (he ▸ hvB)
  rcases t.2.1 u (ha huA) v (hb hvB) huv with huv | hvu
  · have eq := bad b (hb hbB) u (ha huA) v (hb hvB) hbv huv
    have small := lb b hbB v hvB
    rw [cross u huA v hvB] at eq
    omega
  · have eq := bad a (ha haA) v (hb hvB) u (ha huA) hau hvu
    have small := la a haA u huA
    rw [label_comm v u, cross u huA v hvB] at eq
    omega

/-- The arbitrary-size dyadic bad-set bound. The pairwise formulation also
covers sets inside a translated binary prefix block. -/
theorem bad_card_le {h : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (t : TournamentOn S R) (bad : Bad S R)
    (bound : ∀ x ∈ S, ∀ y ∈ S, label x y ≤ h) : S.card ≤ h + 1 := by
  classical
  induction h generalizing S with
  | zero =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hz : x ^^^ y = 0 := Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero (bound x hx y hy))
    have he := congrArg (fun z => x ^^^ z) hz
    simpa [← Nat.xor_assoc] using he.symm
  | succ h ih =>
    let A := S.filter (fun x => x.testBit h = true)
    let B := S.filter (fun x => ¬ x.testBit h = true)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.filter_subset _ _
    have la : ∀ x ∈ A, ∀ y ∈ A, label x y ≤ h := by
      intro x hx y hy
      exact label_le_of_same_bit (bound x (ha hx) y (ha hy))
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have lb : ∀ x ∈ B, ∀ y ∈ B, label x y ≤ h := by
      intro x hx y hy
      apply label_le_of_same_bit (bound x (hb hx) y (hb hy))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      cases ex : x.testBit h <;> cases ey : y.testBit h <;> simp_all
    have cross : ∀ x ∈ A, ∀ y ∈ B, label x y = h + 1 := by
      intro x hx y hy
      apply label_eq_of_different_bit (bound x (ha hx) y (hb hy))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      intro eq
      exact hy' (eq ▸ hx')
    have disj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    have ac := ih (tournament_mono t ha) (bad_mono bad ha) la
    have bc := ih (tournament_mono t hb) (bad_mono bad hb) lb
    have sum : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    rcases one_part_small t bad ha hb disj la lb cross with small | small <;> omega

/-- Concrete form of Lemma A: any bad set of h-bit natural-number vertices
has at most h+1 elements, independently of the tournament orientation. -/
theorem bad_card_le_of_lt_two_pow {h : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (t : TournamentOn S R) (bad : Bad S R)
    (vertices : ∀ x ∈ S, x < 2 ^ h) : S.card ≤ h + 1 := by
  exact bad_card_le t bad (fun x hx y hy =>
    Nat.size_le.mpr (Nat.xor_lt_two_pow (vertices x hx) (vertices y hy)))

/-- Equivalence to unrestricted incoming-label choices. To require m_j in a
palette [r], additionally require r>0 and that all edge labels lie in [r].
Vertices with indegree zero impose no condition in `Bad`. -/
theorem bad_iff_incoming_label {S : Finset ℕ} {R : ℕ → ℕ → Prop} :
    Bad S R ↔ ∀ z ∈ S, ∃ m : ℕ, ∀ x ∈ S, R x z → label x z = m := by
  classical
  constructor
  · intro hb z hz
    by_cases hi : ∃ x ∈ S, R x z
    · obtain ⟨x, hx, hxz⟩ := hi
      exact ⟨label x z, fun y hy hyz => hb y hy x hx z hz hyz hxz⟩
    · exact ⟨0, fun x hx hxz => False.elim (hi ⟨x, hx, hxz⟩)⟩
  · intro hm x hx y hy z hz hxz hyz
    obtain ⟨m, he⟩ := hm z hz
    exact (he x hx hxz).trans (he y hy hyz).symm

/-- For k vertices indexed 0,...,k-1, `size (k-1)` is the exact integer
ceiling of log₂ k when k>0; the k=0 case is covered as well. -/
theorem bad_card_le_on_range {k : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (t : TournamentOn S R) (bad : Bad S R)
    (vertices : ∀ x ∈ S, x < k) : S.card ≤ Nat.size (k - 1) + 1 := by
  apply bad_card_le_of_lt_two_pow t bad
  intro x hx
  have hk := vertices x hx
  exact lt_of_le_of_lt (by omega : x ≤ k - 1) (Nat.lt_size_self (k - 1))


/-- The source's one-based vertices and explicit incoming-label witnesses.
No shift of the actual XOR formula is left to an informal identification. -/
theorem source_bad_card_le {k : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (t : TournamentOn S R)
    (vertices : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k)
    (bad : ∀ j ∈ S, ∃ m : ℕ, ∀ i ∈ S, R i j → label (i - 1) (j - 1) = m) :
    S.card ≤ Nat.size (k - 1) + 1 := by
  classical
  let T := S.image (fun i => i - 1)
  let R' := fun x y => R (x + 1) (y + 1)
  have restore : ∀ i ∈ S, i - 1 + 1 = i := fun i hi =>
    Nat.sub_add_cancel (vertices i hi).1
  have tt : TournamentOn T R' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simpa only [R', restore i hi] using t.1 i hi
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun he => hxy (congrArg (fun n => n - 1) he)
      simpa only [R', restore i hi, restore j hj] using t.2.1 i hi j hj hij
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      simpa only [R', restore i hi, restore j hj] using t.2.2 i hi j hj
  have bt : Bad T R' := by
    apply bad_iff_incoming_label.mpr
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm⟩ := bad j hj
    refine ⟨m, ?_⟩
    intro x hx hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    apply hm i hi
    simpa only [R', restore i hi, restore j hj] using hxy
  have vt : ∀ x ∈ T, x < k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hv := vertices i hi
    omega
  have ct : T.card = S.card := Finset.card_image_of_injOn (by
    intro i hi j hj he
    have hi' := vertices i hi
    have hj' := vertices j hj
    change i - 1 = j - 1 at he
    omega)
  rw [← ct]
  exact bad_card_le_on_range tt bt vt


end Family132

/-
MIT License

Copyright (c) 2026 Alexander Richard Towell

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Files under source/ retain OpenAI's Apache-2.0 license, included there.

-/

theorem Family132.xor_incoming_label_card_bound {k : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (tournament :
      (∀ i ∈ S, ¬ R i i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧
      (∀ i ∈ S, ∀ j ∈ S, R i j → ¬ R j i))
    (vertices : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k)
    (incoming : ∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, R i j →
      Nat.size ((i - 1) ^^^ (j - 1)) = a) :
    S.card ≤ Nat.size (k - 1) + 1 :=
  Family132.source_bad_card_le tournament vertices incoming

/-
MIT License

Copyright (c) 2026 Alexander Richard Towell

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The verbatim OpenAI manuscript and Lean files under source/ are licensed separately
under Apache-2.0, reproduced in source/LICENSE-Apache-2.0.txt. The MIT grant
above covers only this contribution's original code and prose.

-/

set_option autoImplicit false

namespace Family132Parameters

def height (M : ℕ) : ℕ := Nat.log2 (2 * M ^ 2) + 1

/-- The least natural square root rounded upward, for positive inputs. -/
def ceilingRoot (M : ℕ) : ℕ := Nat.sqrt (M - 1) + 1

private theorem dyadic_bounds (M : ℕ) (hM : 0 < M) :
    let m := Nat.log 2 M
    2 ^ m ≤ M ∧ height M ≤ 2 * m + 3 := by
  let m := Nat.log 2 M
  have hlo : 2 ^ m ≤ M := Nat.pow_log_le_self 2 hM.ne'
  have hhi : M < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hs : M ^ 2 < (2 ^ (m + 1)) ^ 2 := Nat.pow_lt_pow_left hhi (by decide)
  have hp : 2 * (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 3) := by
    calc
      2 * (2 ^ (m + 1)) ^ 2 = (2 : ℕ) ^ 1 * 2 ^ ((m + 1) * 2) := by rw [pow_mul]; rfl
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
  have hlt : 2 * M ^ 2 < 2 ^ (2 * m + 3) :=
    hp ▸ Nat.mul_lt_mul_of_pos_left hs (by decide)
  have hne : 2 * M ^ 2 ≠ 0 := by positivity
  rw [height, Nat.log2_eq_log_two]
  exact ⟨hlo, Nat.log_lt_of_lt_pow hne hlt⟩

private theorem budget_dyadic (m : ℕ) (hm : 7 ≤ m) : (2 * m + 5) ^ 2 ≤ 4 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (2 * (m + 1) + 5) ^ 2 ≤ 2 * (2 * m + 5) ^ 2 := by
      calc
        (2 * (m + 1) + 5) ^ 2 ≤ (2 * (m + 1) + 5) ^ 2 + (4 * m ^ 2 + 12 * m + 1) :=
          Nat.le_add_right _ _
        _ = 2 * (2 * m + 5) ^ 2 := by ring
    calc
      (2 * (m + 1) + 5) ^ 2 ≤ 2 * (2 * m + 5) ^ 2 := hstep
      _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring

private theorem label_dyadic (m : ℕ) (hm : 9 ≤ m) : (2 * m + 2) ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (2 * (m + 1) + 2) ^ 2 ≤ 2 * (2 * m + 2) ^ 2 := by
      have hs : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hh : (2 * (m + 1) + 2) ^ 2 + 8 ≤ 2 * (2 * m + 2) ^ 2 + 8 := by
        calc
          (2 * (m + 1) + 2) ^ 2 + 8 ≤ (2 * (m + 1) + 2) ^ 2 + 4 * m ^ 2 := by omega
          _ = 2 * (2 * m + 2) ^ 2 + 8 := by ring
      exact Nat.le_of_add_le_add_right hh
    calc
      (2 * (m + 1) + 2) ^ 2 ≤ 2 * (2 * m + 2) ^ 2 := hstep
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private theorem small_parameters : ∀ i : Fin 512,
    ((height i.val + 2) ^ 2 ≤ 4 * i.val ↔ 57 ≤ i.val) ∧
    (81 ≤ i.val → ((height i.val ≤ ceilingRoot i.val) ↔ 290 ≤ i.val)) := by
  decide +kernel

theorem exact_budget (M : ℕ) : (height M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M := by
  by_cases hm : M < 512
  · exact (small_parameters ⟨M, hm⟩).1
  have hm0 : 0 < M := by omega
  let m := Nat.log 2 M
  have hm7 : 7 ≤ m := Nat.le_log_of_pow_le (by decide) (show 2 ^ 7 ≤ M by omega)
  obtain ⟨hlo,hhi⟩ := dyadic_bounds M hm0
  have hsq : (height M + 2) ^ 2 ≤ (2 * m + 5) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hp := (hsq.trans (budget_dyadic m hm7)).trans (Nat.mul_le_mul_left 4 hlo)
  exact iff_of_true hp (by omega)

theorem labels_fit_iff (M : ℕ) (hm81 : 81 ≤ M) : height M ≤ ceilingRoot M ↔ 290 ≤ M := by
  by_cases hm : M < 512
  · exact (small_parameters ⟨M, hm⟩).2 hm81
  let m := Nat.log 2 M
  have hm9 : 9 ≤ m := Nat.le_log_of_pow_le (by decide) (show 2 ^ 9 ≤ M by omega)
  obtain ⟨hlo,hhi⟩ := dyadic_bounds M (by omega)
  have hlog : Nat.log2 (2 * M ^ 2) ≤ 2 * m + 2 := by unfold height at hhi; omega
  have hsq : (Nat.log2 (2 * M ^ 2)) ^ 2 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.pow_le_pow_left hlog 2) (label_dyadic m hm9)) hlo
  have hsqrt : Nat.log2 (2 * M ^ 2) ≤ Nat.sqrt (M - 1) :=
    Nat.le_sqrt'.2 (by omega)
  exact iff_of_true (Nat.add_le_add_right hsqrt 1) (by omega)

theorem ceilingRoot_spec (M : ℕ) (hM : 0 < M) :
    M ≤ ceilingRoot M ^ 2 ∧ ∀ r : ℕ, M ≤ r ^ 2 → ceilingRoot M ≤ r := by
  unfold ceilingRoot
  have hi : M - 1 < (Nat.sqrt (M - 1) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  refine ⟨by omega, ?_⟩
  intro r hr
  have hh : M - 1 < r ^ 2 := by omega
  exact (Nat.sqrt_lt'.2 hh)

theorem widened_label_budget (M : ℕ) (hM : 57 ≤ M) :
    (max (ceilingRoot M) (height M)) ^ 2 ≤ 4 * M := by
  have hs : 1 ≤ Nat.sqrt M := Nat.le_sqrt'.2 (by omega)
  have hm := Nat.sqrt_le_sqrt (Nat.sub_le M 1)
  have hc : ceilingRoot M ≤ 2 * Nat.sqrt M := by unfold ceilingRoot; omega
  have hr : ceilingRoot M ^ 2 ≤ 4 * M := by
    calc
      ceilingRoot M ^ 2 ≤ (2 * Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hc 2
      _ = 4 * Nat.sqrt M ^ 2 := by ring
      _ ≤ 4 * M := Nat.mul_le_mul_left _ (Nat.sqrt_le' M)
  have ht := (exact_budget M).2 hM
  have hh : height M ^ 2 ≤ 4 * M :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2).trans ht
  rcases le_total (ceilingRoot M) (height M) with h | h
  · simpa only [max_eq_right h] using hh
  · simpa only [max_eq_left h] using hr

end Family132Parameters

theorem family132_parameter_substitution_exact_cutoffs :
    let h := fun M : ℕ => Nat.log2 (2 * M ^ 2) + 1
    let r := fun M : ℕ => Nat.sqrt (M - 1) + 1
    (∀ M : ℕ, (h M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M) ∧
    (∀ M : ℕ, 81 ≤ M → (h M ≤ r M ↔ 290 ≤ M)) ∧
    (∀ M : ℕ, 0 < M → M ≤ r M ^ 2 ∧ ∀ z : ℕ, M ≤ z ^ 2 → r M ≤ z) ∧
    (∀ M : ℕ, 57 ≤ M → (max (r M) (h M)) ^ 2 ≤ 4 * M) := by
  exact ⟨Family132Parameters.exact_budget, Family132Parameters.labels_fit_iff,
    Family132Parameters.ceilingRoot_spec, Family132Parameters.widened_label_budget⟩

/- The preceding proofs were accepted on Prove2Me as 4a69b9e8-2aae-4cb1-864c-0849352288c9 and a136a479-6a0b-432e-bae3-355cf53fe704. The transitive example is from the written supplement, section 2. The proof of sharpness and its combination with the substitution are new here. -/
namespace Family132

/-- One vertex per bit length. The last of these vertices is k itself. -/
theorem transitive_witness (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) ∧
      (∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, i < j →
        Nat.size ((i - 1) ^^^ (j - 1)) = a) ∧ S.card = Nat.size (k - 1) + 1 := by
  let h := Nat.size (k-1)
  let x := fun n : ℕ => min k (2^n)
  let I := Finset.range (h+1)
  have xpos (n : ℕ) : 0 < x n := lt_min hk (by positivity)
  have xle (n : ℕ) : x n ≤ 2^n := min_le_right _ _
  have xtop (n : ℕ) (hn : n+1 ≤ h) : 2^n ≤ x (n+1) - 1 := by
    have hlt : n < Nat.size (k-1) := hn
    have h₁ := Nat.lt_size.mp hlt
    have h₂ : 2^n < (2:ℕ)^(n+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^n := by positivity
      omega
    unfold x
    omega
  have sized (n : ℕ) (hn : n ∈ I) : Nat.size (x n - 1) = n := by
    apply le_antisymm
    · exact Nat.size_le.mpr (by have := xpos n; have := xle n; omega)
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.lt_size.mpr (xtop n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have hinj : Set.InjOn x (I : Set ℕ) := by
    intro i hi j hj hij
    exact (sized i hi).symm.trans ((congrArg (fun z => Nat.size (z-1)) hij).trans (sized j hj))
  refine ⟨I.image x, ?_, ?_, by rw [Finset.card_image_of_injOn hinj, Finset.card_range]⟩
  · intro i hi
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨xpos n,min_le_left _ _⟩
  intro j hj
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  refine ⟨b, ?_⟩
  intro i hi hij
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  have hab : a < b := by
    by_contra! he
    exact hij.not_ge (min_le_min_left k (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he))
  cases b with
  | zero => omega
  | succ b =>
    have h1 : x a - 1 < 2 ^ b := by
      have hx : x a ≤ 2 ^ b := (xle a).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have := xpos a
      omega
    have h2 := Nat.size_le.mp (sized (b+1) hb).le
    have h3 := xtop b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
    apply label_eq_of_different_bit
    · exact Nat.size_le.mpr (Nat.xor_lt_two_pow (by omega) h2)
    · rw [Nat.testBit_eq_false_of_lt h1,
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h3 h2]
      decide

end Family132

theorem solution (k : ℕ) (hk : 0 < k) :
    let h := Nat.size (k - 1)
    let lab := fun i j : ℕ => Nat.size ((i - 1) ^^^ (j - 1))
    let inc := fun (S : Finset ℕ) (R : ℕ → ℕ → Prop) =>
      ∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, R i j → lab i j = a
    let fits := fun r t : ℕ =>
      (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j →
        1 ≤ lab i j ∧ lab i j ≤ r) ∧
      (∀ (S : Finset ℕ) (R : ℕ → ℕ → Prop),
        (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) →
        ((∀ i ∈ S, ¬ R i i) ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧
          (∀ i ∈ S, ∀ j ∈ S, R i j → ¬ R j i)) →
        inc S R → S.card < t)
    (∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) ∧
      inc S (· < ·) ∧ S.card = h + 1) ∧
    (∀ r t : ℕ, fits r t ↔ h ≤ r ∧ h + 2 ≤ t) ∧
    (∀ M : ℕ, 0 < M → k = 2 * M ^ 2 + 1 →
      let c := Nat.sqrt (M - 1) + 1
      let good := fun r : ℕ => fits r (h + 2) ∧ (max r (h + 2)) ^ 2 ≤ 4 * M
      (good (max c h) ↔ 57 ≤ M) ∧
      (81 ≤ M → (good c ↔ 290 ≤ M))) := by
  let h := Nat.size (k - 1)
  let lab := fun i j : ℕ => Nat.size ((i - 1) ^^^ (j - 1))
  let inc := fun (S : Finset ℕ) (R : ℕ → ℕ → Prop) =>
    ∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, R i j → lab i j = a
  let fits := fun r t : ℕ =>
    (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j →
      1 ≤ lab i j ∧ lab i j ≤ r) ∧
    (∀ (S : Finset ℕ) (R : ℕ → ℕ → Prop),
      (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) →
      ((∀ i ∈ S, ¬ R i i) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧
        (∀ i ∈ S, ∀ j ∈ S, R i j → ¬ R j i)) →
      inc S R → S.card < t)
  have att := Family132.transitive_witness k hk
  have exactFit (r t : ℕ) : fits r t ↔ h ≤ r ∧ h + 2 ≤ t := by
    constructor
    · intro hf
      constructor
      · by_cases he : 1 = k
        · subst k
          change Nat.size (1-1) ≤ r
          simp
        have h₀ : lab 1 k ≤ r := (hf.1 1 k le_rfl hk hk le_rfl he).2
        simpa only [lab, Nat.sub_self, Nat.zero_xor] using h₀
      · obtain ⟨S,hv,hbad,hcard⟩ := att
        have hcard' : S.card = h+1 := hcard
        have htt : Family132.TournamentOn S (· < ·) :=
          ⟨fun x _ => lt_irrefl x, fun _ _ _ _ he => lt_or_gt_of_ne he,
            fun _ _ _ _ he => he.not_gt⟩
        have hst := hf.2 S (· < ·) hv htt hbad
        omega
    · rintro ⟨hr,ht⟩
      constructor
      · intro i j hi hi' hj hj' hij
        have limit := Nat.lt_size_self (k-1)
        have hx : i - 1 < 2 ^ h := lt_of_le_of_lt (Nat.sub_le_sub_right hi' 1) limit
        have hy : j - 1 < 2 ^ h := lt_of_le_of_lt (Nat.sub_le_sub_right hj' 1) limit
        refine ⟨?_,(Nat.size_le.mpr (Nat.xor_lt_two_pow hx hy)).trans hr⟩
        by_contra! hn
        have hz : (i-1) ^^^ (j-1) = 0 := Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn))
        exact hij (by have := Nat.xor_eq_zero_iff.mp hz; omega)
      · intro S R hv hR hb
        have hs : S.card ≤ h + 1 := Family132.xor_incoming_label_card_bound hR hv hb
        omega
  refine ⟨att,exactFit,?_⟩
  intro M hpos hM
  have hval : h = Nat.log2 (2 * M ^ 2) + 1 := by
    have hn : 2 * M ^ 2 ≠ 0 := by positivity
    unfold h
    rw [hM, Nat.add_sub_cancel]
    exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le hn))
  let c := Nat.sqrt (M - 1) + 1
  have ht : (h + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M := by
    rw [hval]
    exact family132_parameter_substitution_exact_cutoffs.1 M
  have hw (hm : 57 ≤ M) : max (max c h) (h + 2) ^ 2 ≤ 4 * M := by
    rcases le_total (max c h) (h+2) with hle|hle
    · rw [max_eq_right hle]; exact ht.mpr hm
    · rw [max_eq_left hle,hval]
      exact family132_parameter_substitution_exact_cutoffs.2.2.2 M hm
  constructor
  · constructor
    · rintro ⟨_,hb⟩
      exact ht.mp ((Nat.pow_le_pow_left (le_max_right _ _) 2).trans hb)
    · intro hm
      exact ⟨(exactFit _ _).mpr ⟨le_max_right _ _,le_rfl⟩,hw hm⟩
  intro hm
  have old : h ≤ c ↔ 290 ≤ M := by
    rw [hval]
    exact family132_parameter_substitution_exact_cutoffs.2.1 M hm
  constructor
  · rintro ⟨hf,_⟩
    exact old.mp ((exactFit _ _).mp hf).1
  · intro hb
    have hc := old.mpr hb
    have ha := hw (by omega)
    rw [max_eq_left hc] at ha
    exact ⟨(exactFit _ _).mpr ⟨hc,le_rfl⟩,ha⟩
