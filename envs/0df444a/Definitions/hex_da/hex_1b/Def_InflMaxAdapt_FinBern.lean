-- Prove2me | Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
-- name    : InflMaxAdapt_FinBern
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T12:53:48.20851+00:00
-- url     : https://prove2.me/theorems/da1bb365-317c-5954-bb11-cc02def1bd29
-- title:
--   Finite Bernoulli families and stopping sets
-- statement:
--   Finite independent Bernoulli families and stopping sets.
--
--   Let $\iota$ be a finite index set and $r:\iota\to[0,1]$. A random subset $A\subseteq\iota$ contains each index $i$ independently with probability $r_i$; its law is
--   $$\mathrm{pw}_r(A)=\prod_{i\in A} r_i\prod_{i\notin A}(1-r_i).$$
--   Both the live arc set and the live edge set of an influence-maximization instance have laws of this form (`arcWeight p = pw (fun a => p a.1 a.2)`, `edgeWeight q = pw q` definitionally).
--
--   A map $S$ from subsets to subsets is a **stopping set** if $S(A)$ is determined by the states $A\cap S(A)$ of the indices it contains: whenever $A\cap S(A)=A'\cap S(A)$ we have $S(A')=S(A)$. Explorations that query indices one at a time and decide what to query next from the answers so far produce stopping sets. The **splice** $\mathrm{splice}(S,A,B)=(A\cap S)\cup(B\setminus S)$ agrees with $A$ on $S$ and with $B$ off $S$.
--
--   The file proves:
--   1. $\mathrm{pw}_r\ge 0$ and $\sum_A\mathrm{pw}_r(A)=1$;
--   2. the **strong Markov property** (`resample`): if $S$ is a stopping set and $F(A,X)$ depends on $A$ only through $A\cap S(A)$ and on $X$ only through $X\setminus S(A)$, then
--   $$\sum_A \mathrm{pw}_r(A)\,F(A,A)=\sum_A\mathrm{pw}_r(A)\sum_B\mathrm{pw}_r(B)\,F(A,B);$$
--   the proof uses that $(A,B)\mapsto(\mathrm{splice}(S(A),A,B),\mathrm{splice}(S(A),B,A))$ is a weight-preserving involution;
--   3. marginalization (`sum_pw_inter`): the law of $A\cap P$ is the Bernoulli law with the indices outside $P$ switched off;
--   4. independence of quantities depending on disjoint fixed sets of indices.
--
--   These facts are the probabilistic backbone of exploration arguments in finite percolation: conditionally on what an exploration has revealed, the unrevealed edges are fresh.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization (STOC 2027 submission), Section 2 (exploration arguments behind footnote 3, eq. (1) and Lemma 5); standard spatial Markov property of product measures

import Mathlib

/-!
# Finite independent Bernoulli families and stopping sets

A random subset `A` of a finite index type `ι` contains each `i` independently with probability
`r i`; its law is `pw r A = ∏_{i ∈ A} r i · ∏_{i ∉ A} (1 - r i)`.  A *stopping set* is a map
`S : Finset ι → Finset ι` such that `S A` is determined by the states `A ∩ S A` of the indices it
contains (an exploration that reveals only the indices it queries).  The main lemma `resample`
is the strong Markov property of such explorations: conditionally on what the exploration
revealed, the unrevealed indices are fresh.
-/

namespace InflMaxAdapt
namespace FinBern

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product Bernoulli weight of a subset. -/
def pw (r : ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ a ∈ A, r a) * ∏ a ∈ Finset.univ \ A, (1 - r a)

/-- `S` is a stopping set: it is determined by the states of its own indices. -/
def IsStopping (S : Finset ι → Finset ι) : Prop :=
  ∀ A A', A ∩ S A = A' ∩ S A → S A' = S A

/-- The configuration equal to `A` on `S` and to `B` off `S`. -/
def splice (S A B : Finset ι) : Finset ι := A ∩ S ∪ B \ S

theorem pw_nonneg {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (A : Finset ι) : 0 ≤ pw r A := by
  unfold pw
  exact mul_nonneg (Finset.prod_nonneg fun i _ => (hr i).1)
    (Finset.prod_nonneg fun i _ => by linarith [(hr i).2])

theorem sum_pw (r : ι → ℝ) : ∑ A : Finset ι, pw r A = 1 := by
  have h := Finset.prod_add r (fun i => 1 - r i) (Finset.univ : Finset ι)
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  unfold pw
  exact h.symm

/-- `pw` as a product over all indices. -/
theorem pw_eq_prod (r : ι → ℝ) (A : Finset ι) :
    pw r A = ∏ i, if i ∈ A then r i else 1 - r i := by
  unfold pw
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  congr 1
  ext i; simp

theorem splice_inter (S A B : Finset ι) : splice S A B ∩ S = A ∩ S := by
  unfold splice; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem splice_sdiff (S A B : Finset ι) : splice S A B \ S = B \ S := by
  unfold splice; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem splice_self (S A : Finset ι) : splice S A A = A := by
  unfold splice; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem pw_splice (r : ι → ℝ) (S A B : Finset ι) :
    pw r (splice S A B) * pw r (splice S B A) = pw r A * pw r B := by
  simp only [pw_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold splice
  by_cases hS : i ∈ S <;> by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [hS, hA, hB, mul_comm]

/-- **Strong Markov property of stopping sets.**  If `F A X` depends on `A` only through the
revealed states `A ∩ S A` and on `X` only through the unrevealed states `X \ S A`, then the
expectation of `F A A` equals the expectation of `F A B` for an independent copy `B`. -/
theorem resample {r : ι → ℝ} {S : Finset ι → Finset ι} (hS : IsStopping S)
    (F : Finset ι → Finset ι → ℝ)
    (h1 : ∀ A A' X, A ∩ S A = A' ∩ S A → F A' X = F A X)
    (h2 : ∀ A X X', X \ S A = X' \ S A → F A X = F A X') :
    ∑ A, pw r A * F A A = ∑ A, pw r A * ∑ B, pw r B * F A B := by
  -- the swap involution
  let φ : Finset ι × Finset ι → Finset ι × Finset ι :=
    fun x => (splice (S x.1) x.1 x.2, splice (S x.1) x.2 x.1)
  have hSφ : ∀ x : Finset ι × Finset ι, S (φ x).1 = S x.1 := by
    intro x
    exact hS x.1 _ (by simp only [φ]; rw [splice_inter])
  have hinv : Function.Involutive φ := by
    intro x
    obtain ⟨A, B⟩ := x
    have h := hSφ (A, B)
    simp only [φ] at h ⊢
    rw [h]
    ext i <;> simp only [splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] <;> tauto
  have key : ∀ x : Finset ι × Finset ι, F x.1 x.2 = F (φ x).1 (φ x).1 := by
    intro x
    obtain ⟨A, B⟩ := x
    simp only [φ]
    have e1 : F (splice (S A) A B) (splice (S A) A B) = F A (splice (S A) A B) :=
      h1 A _ _ (by rw [splice_inter])
    rw [e1]
    exact h2 A B _ (by rw [splice_sdiff])
  calc ∑ A, pw r A * F A A
      = ∑ A, ∑ B, pw r A * pw r B * F A A := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_pw, mul_one]
    _ = ∑ x : Finset ι × Finset ι, pw r x.1 * pw r x.2 * F x.1 x.1 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ x : Finset ι × Finset ι, pw r (φ x).1 * pw r (φ x).2 * F (φ x).1 (φ x).1 :=
        (Fintype.sum_bijective φ hinv.bijective _ _ (fun _ => rfl)).symm
    _ = ∑ x : Finset ι × Finset ι, pw r x.1 * pw r x.2 * F x.1 x.2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← key x]
        congr 1
        exact pw_splice r (S x.1) x.1 x.2
    _ = ∑ A, pw r A * ∑ B, pw r B * F A B := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        ring

/-- Intersecting with a fixed set `P` turns the law into the law with the indices outside `P`
switched off. -/
theorem sum_prod_mem (φ : ι → Bool → ℝ) :
    ∑ A : Finset ι, ∏ i, φ i (decide (i ∈ A)) = ∏ i, (φ i true + φ i false) := by
  rw [Finset.prod_add (fun i => φ i true) (fun i => φ i false) Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · rw [Finset.compl_eq_univ_sdiff]
    exact Finset.prod_congr rfl fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi; simp [hi]

/-- Bernoulli factor of index `i` in state `x`. -/
def fac (r : ι → ℝ) (i : ι) (x : Bool) : ℝ := if x then r i else 1 - r i

/-- Indicator factor forcing the state of `i ∈ P` to agree with membership in `B`. -/
def indf (P B : Finset ι) (i : ι) (x : Bool) : ℝ :=
  if i ∈ P then (if x = decide (i ∈ B) then 1 else 0) else 1

theorem pw_eq_prod_fac (r : ι → ℝ) (A : Finset ι) : pw r A = ∏ i, fac r i (decide (i ∈ A)) := by
  rw [pw_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [fac, h]

theorem prod_indf {P B : Finset ι} (hBP : B ⊆ P) (A : Finset ι) :
    ∏ i, indf P B i (decide (i ∈ A)) = if A ∩ P = B then 1 else 0 := by
  by_cases hAB : A ∩ P = B
  · rw [if_pos hAB]
    refine Finset.prod_eq_one fun i _ => ?_
    unfold indf
    split_ifs with hiP h
    · rfl
    · exfalso; apply h; subst hAB; simp [hiP]
    · rfl
  · rw [if_neg hAB]
    have : ∃ i ∈ P, ¬ ((i ∈ A) ↔ (i ∈ B)) := by
      by_contra hcon
      push Not at hcon
      apply hAB
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact (hcon i h2).1 h1
      · intro hi; exact ⟨(hcon i (hBP hi)).2 hi, hBP hi⟩
    obtain ⟨i, hiP, hi⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold indf
    rw [if_pos hiP, if_neg]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

theorem sum_pw_inter (r : ι → ℝ) (P : Finset ι) (g : Finset ι → ℝ) :
    ∑ A, pw r A * g (A ∩ P) = ∑ A, pw (fun i => if i ∈ P then r i else 0) A * g A := by
  have hgroup : ∑ A, pw r A * g (A ∩ P) =
      ∑ B, g B * ∑ A, (if A ∩ P = B then pw r A else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single (A ∩ P)]
    · simp [mul_comm]
    · intro B _ hB; simp [Ne.symm hB]
    · simp
  rw [hgroup]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mul_comm]
  congr 1
  by_cases hBP : B ⊆ P
  · have h1 : ∀ A : Finset ι, (if A ∩ P = B then pw r A else 0) =
        ∏ i, (fun i x => fac r i x * indf P B i x) i (decide (i ∈ A)) := by
      intro A
      simp only
      rw [Finset.prod_mul_distrib, ← pw_eq_prod_fac, prod_indf hBP]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun A _ => h1 A]
    refine (sum_prod_mem (fun i x => fac r i x * indf P B i x)).trans ?_
    rw [pw_eq_prod_fac]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hiP : i ∈ P <;> by_cases hiB : i ∈ B <;> simp [fac, indf, hiP, hiB]
    exact hiP (hBP hiB)
  · have h0 : ∀ A : Finset ι, (if A ∩ P = B then pw r A else 0) = 0 := by
      intro A
      rw [if_neg]
      rintro rfl
      exact hBP Finset.inter_subset_right
    rw [Finset.sum_congr rfl fun A _ => h0 A, Finset.sum_const_zero]
    obtain ⟨i, hiB, hiP⟩ := Finset.not_subset.1 hBP
    rw [pw_eq_prod]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp [hiB, hiP]

/-- Independence for events depending on disjoint fixed sets of indices. -/
theorem sum_pw_mul_of_disjoint (r : ι → ℝ) (P Q : Finset ι) (hPQ : Disjoint P Q)
    (f g : Finset ι → ℝ) (hf : ∀ A A', A ∩ P = A' ∩ P → f A = f A')
    (hg : ∀ A A', A ∩ Q = A' ∩ Q → g A = g A') :
    ∑ A, pw r A * (f A * g A) = (∑ A, pw r A * f A) * ∑ A, pw r A * g A := by
  have h := resample (r := r) (S := fun _ => P) (fun _ _ _ => rfl) (fun A X => f A * g X)
    (fun A A' X h => by show f A' * g X = f A * g X; rw [hf A' A h.symm])
    (fun A X X' h => by
      show f A * g X = f A * g X'
      rw [hg X X']
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        have : i ∈ X \ P := Finset.mem_sdiff.2 ⟨h1, Finset.disjoint_right.1 hPQ h2⟩
        rw [h] at this
        exact ⟨(Finset.mem_sdiff.1 this).1, h2⟩
      · rintro ⟨h1, h2⟩
        have : i ∈ X' \ P := Finset.mem_sdiff.2 ⟨h1, Finset.disjoint_right.1 hPQ h2⟩
        rw [← h] at this
        exact ⟨(Finset.mem_sdiff.1 this).1, h2⟩)
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  ring

end FinBern
end InflMaxAdapt


