-- Prove2me | Definitions.hex_f8.hex_9f.Def_RNotes_P2M_PartI_entry_13_6_1_product_faa_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_product_faa_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T18:55:27.780937+00:00
-- url     : https://prove2.me/theorems/f89fc64b-0a1a-5317-91f0-131afb194923
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_product_faa
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_product_faa` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_product_faa of the rnote repository at 61546221.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

noncomputable section
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

/-!
# Faà di Bruno for `ch13Partitions` (Part D of Entry 13.6.1)

The `t`-sum inside `ch13FormalTerm` is the coefficient of `z^j` in
`(1 - ∑_{i≥1} y_i z^i)^n`; the convolution recursion in `n` is the
coefficient form of multiplying by `(1 - ∑ y_i z^i)`.  This file proves
the recursion (`e1361B_step`) and its uniqueness (`e1361conv_unique`).
-/

/-- The `t`-sum inside `ch13FormalTerm`: `[z^j] (1 - Σ_{i≥1} y_i z^i)^n`. -/
def e1361B (y : ℕ → ℂ) (n : ℤ) (j : ℕ) : ℂ :=
  ∑ t ∈ ch13Partitions j,
    (-1:ℂ)^(∑ i : Fin j, (t i).val) * ch13Falling n (∑ i : Fin j, (t i).val) *
      (∏ i : Fin j, y (i.val+1) ^ (t i).val) / ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ)

def e1361c (y : ℕ → ℂ) (i : ℕ) : ℂ := if i = 0 then 1 else -y i

/-- Fixed-domain encoding of partitions of `j` with parts `≤ N`. -/
def e1361PN (N j : ℕ) : Finset (Fin N → Fin (N+1)) :=
  Finset.univ.filter (fun s => ∑ i : Fin N, (i.val+1) * (s i).val = j)

def e1361wt (y : ℕ → ℂ) (n : ℤ) (s : Fin N → Fin (N+1)) : ℂ :=
  (-1:ℂ)^(∑ i : Fin N, (s i).val) * ch13Falling n (∑ i : Fin N, (s i).val) *
    (∏ i : Fin N, y (i.val+1) ^ (s i).val) / ∏ i : Fin N, ((Nat.factorial (s i).val : ℕ) : ℂ)

/-- The same weight with `ch13Falling n (Σs - 1)`. -/
def e1361v (y : ℕ → ℂ) (n : ℤ) (s : Fin N → Fin (N+1)) : ℂ :=
  (-1:ℂ)^(∑ i : Fin N, (s i).val) * ch13Falling n ((∑ i : Fin N, (s i).val) - 1) *
    (∏ i : Fin N, y (i.val+1) ^ (s i).val) / ∏ i : Fin N, ((Nat.factorial (s i).val : ℕ) : ℂ)

-- D1.

/-- `B(0,j) = 1` for `j = 0` and `0` otherwise. -/
lemma e1361B_zero (y : ℕ → ℂ) (j : ℕ) :
    e1361B y 0 j = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · have hpart : ch13Partitions 0 = {fun _ : Fin 0 => (0 : Fin 1)} := by
      classical
      ext t
      constructor
      · intro ht
        apply Finset.mem_singleton.mpr
        funext i
        exact Fin.elim0 i
      · intro _
        rw [ch13Partitions]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Fin.sum_univ_zero _
    simp only [e1361B]
    rw [hpart]
    simp [ch13Falling]
  · have hfall : ∀ k, 1 ≤ k → ch13Falling 0 k = 0 := by
      intro k hk
      unfold ch13Falling
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_succ_le hk))
      simp
    have hsum_ge : ∀ t ∈ ch13Partitions (j+1), 1 ≤ ∑ i : Fin (j+1), (t i).val := by
      intro t ht
      have hmem : ∑ i : Fin (j+1), (i.val+1)*(t i).val = j+1 := by
        simpa [ch13Partitions] using ht
      have hle : ∑ i : Fin (j+1), (i.val+1)*(t i).val ≤ (j+1) * ∑ i : Fin (j+1), (t i).val := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hmem] at hle
      have hle' : (j+1) * 1 ≤ (j+1) * ∑ i : Fin (j+1), (t i).val := by
        simpa only [Nat.mul_one] using hle
      exact Nat.le_of_mul_le_mul_left hle' (by omega)
    rw [if_neg (Nat.succ_ne_zero j)]
    apply Finset.sum_eq_zero
    intro t ht
    rw [hfall _ (hsum_ge t ht)]
    simp

-- D2a.

/-- `(n+1)^{(k+1)} = (n+1) · n^{(k)}`. -/
lemma e1361Falling_succ_mul (n : ℤ) (k : ℕ) :
    ch13Falling (n+1) (k+1) = (n+1) * ch13Falling n k := by
  unfold ch13Falling
  rw [Finset.prod_range_succ']
  have hprod : (∏ k_1 ∈ Finset.range k, ((n+1 - ((k_1+1:ℕ):ℤ) : ℤ) : ℂ))
      = ∏ k_1 ∈ Finset.range k, ((n - (k_1:ℤ) : ℤ) : ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    push_cast
    ring
  simp only [hprod]
  rw [show ((n+1 - ((0:ℕ):ℤ) : ℤ) : ℂ) = (n:ℂ) + 1 by push_cast; ring]
  ring

/-- `n^{(k+1)} = n^{(k)} · (n-k)`. -/
lemma e1361Falling_succ_mul' (n : ℤ) (k : ℕ) :
    ch13Falling n (k+1) = ch13Falling n k * (n-k) := by
  unfold ch13Falling
  rw [Finset.prod_range_succ]
  congr 1
  push_cast
  ring

/-- `(n+1)^{(k+1)} = n^{(k+1)} + (k+1) n^{(k)}`. -/
lemma e1361Falling_succ (n : ℤ) (k : ℕ) :
    ch13Falling (n+1) (k+1) = ch13Falling n (k+1) + (k+1) * ch13Falling n k := by
  rw [e1361Falling_succ_mul, e1361Falling_succ_mul']
  ring_nf

-- D2b.

/-- Zero extension of a multiplicity tuple on `Fin j` to `Fin N`. -/
def e1361ext (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) : Fin N → Fin (N+1) :=
  fun i => if h : i.val < j then
    ⟨(t ⟨i.val, h⟩).val, by have := (t ⟨i.val, h⟩).isLt; omega⟩
  else 0

/-- Restriction of a multiplicity tuple on `Fin N` to `Fin j` (truncated at `j`). -/
def e1361restrict (j N : ℕ) (hj : j ≤ N) (s : Fin N → Fin (N+1)) : Fin j → Fin (j+1) :=
  fun i => ⟨min (s (Fin.castLE hj i)).val j, by omega⟩

lemma e1361ext_apply_lt {j N : ℕ} {hj : j ≤ N} {t : Fin j → Fin (j+1)}
    (i : Fin N) (h : i.val < j) :
    (e1361ext j N hj t i).val = (t ⟨i.val, h⟩).val := by
  simp [e1361ext, h]

lemma e1361ext_apply_not_lt {j N : ℕ} {hj : j ≤ N} {t : Fin j → Fin (j+1)}
    (i : Fin N) (h : ¬ i.val < j) :
    (e1361ext j N hj t i).val = 0 := by
  simp [e1361ext, h]

/-- `restrict` undoes `ext`. -/
lemma e1361restrict_ext (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) :
    e1361restrict j N hj (e1361ext j N hj t) = t := by
  funext i
  apply Fin.ext
  have hi : (⟨(Fin.castLE hj i).val, i.isLt⟩ : Fin j) = i := Fin.ext rfl
  have hle : (t i).val ≤ j := by have := (t i).isLt; omega
  simp [e1361restrict, e1361ext, i.isLt, hi, Nat.min_eq_left hle]

/-- A tuple in `PN N j` is bounded by `j` in every coordinate. -/
lemma e1361PN_coord_le (j N : ℕ) (s : Fin N → Fin (N+1)) (hs : s ∈ e1361PN N j)
    (i : Fin N) : (s i).val ≤ j := by
  have hs' : ∑ k : Fin N, (k.val+1)*(s k).val = j := (Finset.mem_filter.mp hs).2
  have h1 : 1 ≤ i.val + 1 := by omega
  have hb : (i.val+1)*(s i).val ≤ j := by
    calc (i.val+1)*(s i).val ≤ ∑ k : Fin N, (k.val+1)*(s k).val :=
          Finset.single_le_sum (s := Finset.univ)
            (f := fun k : Fin N => (k.val+1)*(s k).val)
            (by intro k _; positivity) (Finset.mem_univ i)
      _ = j := hs'
  calc (s i).val = 1*(s i).val := by rw [one_mul]
    _ ≤ (i.val+1)*(s i).val := Nat.mul_le_mul_right _ h1
    _ ≤ j := hb

/-- `ext` undoes `restrict` on the support, for a tuple of weight `j`. -/
lemma e1361ext_restrict_of_mem (j N : ℕ) (hj : j ≤ N) (s : Fin N → Fin (N+1))
    (hs : s ∈ e1361PN N j) :
    e1361ext j N hj (e1361restrict j N hj s) = s := by
  funext i
  apply Fin.ext
  by_cases h : i.val < j
  · have hle : (s i).val ≤ j := e1361PN_coord_le j N s hs i
    have hrestrict : (e1361restrict j N hj s ⟨i.val, h⟩).val = (s i).val := by
      simp only [e1361restrict]
      rw [show (Fin.castLE hj (⟨i.val, h⟩ : Fin j)) = i from Fin.ext rfl,
        Nat.min_eq_left hle]
    simp only [e1361ext, dif_pos h, hrestrict]
  · have hs' : ∑ k : Fin N, (k.val+1)*(s k).val = j := (Finset.mem_filter.mp hs).2
    have hb : (i.val+1)*(s i).val ≤ j := by
      calc (i.val+1)*(s i).val ≤ ∑ k : Fin N, (k.val+1)*(s k).val :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun k : Fin N => (k.val+1)*(s k).val)
              (by intro k _; positivity) (Finset.mem_univ i)
        _ = j := hs'
    have hs0 : (s i).val = 0 := by
      by_contra hne
      have hpos : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr hne
      have hge : i.val + 1 ≤ (i.val+1)*(s i).val := by
        simpa using Nat.mul_le_mul_left (i.val+1) hpos
      omega
    have hext0 : (e1361ext j N hj (e1361restrict j N hj s) i).val = 0 :=
      e1361ext_apply_not_lt i h
    rw [hext0]
    exact hs0.symm

/-- Sums through the zero extension. -/
lemma e1361ext_sum_nat (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1))
    (g : ℕ → ℕ → ℕ) (hg0 : ∀ i, g i 0 = 0) :
    (∑ i : Fin N, g i (e1361ext j N hj t i).val)
      = ∑ i : Fin j, g i (t i).val := by
  have h1 : (∑ i : Fin N, g i (e1361ext j N hj t i).val)
      = ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i.val < j)),
          g i (e1361ext j N hj t i).val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < j
    · simp only [h, if_true]
    · rw [if_neg h, e1361ext_apply_not_lt i h, hg0]
  have h2 : (∑ i : Fin j, g i (t i).val)
      = ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i.val < j)),
          g i (e1361ext j N hj t i).val := by
    refine Finset.sum_bij (fun i _ => Fin.castLE hj i) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using i.isLt
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro b hb
      refine ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro i _
      have hi : (⟨(Fin.castLE hj i).val, i.isLt⟩ : Fin j) = i := Fin.ext rfl
      simp [e1361ext, i.isLt, hi]
  rw [h1]
  exact h2.symm

/-- Products through the zero extension. -/
lemma e1361ext_prod (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1))
    (g : ℕ → ℕ → ℂ) (hg1 : ∀ i, g i 0 = 1) :
    (∏ i : Fin N, g i (e1361ext j N hj t i).val)
      = ∏ i : Fin j, g i (t i).val := by
  have h1 : (∏ i : Fin N, g i (e1361ext j N hj t i).val)
      = ∏ i ∈ (Finset.univ.filter (fun i : Fin N => i.val < j)),
          g i (e1361ext j N hj t i).val := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i.val < j
    · simp only [h, if_true]
    · rw [if_neg h, e1361ext_apply_not_lt i h, hg1]
  have h2 : (∏ i : Fin j, g i (t i).val)
      = ∏ i ∈ (Finset.univ.filter (fun i : Fin N => i.val < j)),
          g i (e1361ext j N hj t i).val := by
    refine Finset.prod_bij (fun i _ => Fin.castLE hj i) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using i.isLt
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro b hb
      refine ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro i _
      have hi : (⟨(Fin.castLE hj i).val, i.isLt⟩ : Fin j) = i := Fin.ext rfl
      simp [e1361ext, i.isLt, hi]
  rw [h1]
  exact h2.symm

lemma e1361ext_sum_val (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) :
    (∑ i : Fin N, (e1361ext j N hj t i).val) = ∑ i : Fin j, (t i).val :=
  e1361ext_sum_nat j N hj t (fun _ k => k) (fun _ => rfl)

lemma e1361ext_sum_wt (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) :
    (∑ i : Fin N, (i.val+1)*(e1361ext j N hj t i).val)
      = ∑ i : Fin j, (i.val+1)*(t i).val :=
  e1361ext_sum_nat j N hj t (fun i k => (i+1)*k) (fun i => rfl)

lemma e1361ext_prod_pow (y : ℕ → ℂ) (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) :
    (∏ i : Fin N, y (i.val+1) ^ (e1361ext j N hj t i).val)
      = ∏ i : Fin j, y (i.val+1) ^ (t i).val :=
  e1361ext_prod j N hj t (fun i k => y (i+1)^k) (fun i => by simp)

lemma e1361ext_prod_fact (j N : ℕ) (hj : j ≤ N) (t : Fin j → Fin (j+1)) :
    (∏ i : Fin N, ((Nat.factorial (e1361ext j N hj t i).val : ℕ) : ℂ))
      = ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ) :=
  e1361ext_prod j N hj t (fun i k => (Nat.factorial k : ℂ)) (fun i => by simp)

/-- The fixed-domain sum agrees with `B` (zero extension). -/
lemma e1361B_extend (y : ℕ → ℂ) (n : ℤ) (N j : ℕ) (hj : j ≤ N) :
    e1361B y n j = ∑ s ∈ e1361PN N j, e1361wt y n s := by
  unfold e1361B
  refine Finset.sum_nbij' (e1361ext j N hj) (e1361restrict j N hj) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [e1361PN]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [e1361ext_sum_wt j N hj t]
    exact (Finset.mem_filter.mp ht).2
  · intro s hs
    rw [ch13Partitions]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← e1361ext_sum_wt j N hj (e1361restrict j N hj s)]
    rw [e1361ext_restrict_of_mem j N hj s hs]
    exact (Finset.mem_filter.mp hs).2
  · intro t _
    exact e1361restrict_ext j N hj t
  · intro s hs
    exact e1361ext_restrict_of_mem j N hj s hs
  · intro t _
    simp only [e1361wt, e1361ext_sum_val j N hj t,
      e1361ext_prod_pow y j N hj t, e1361ext_prod_fact j N hj t]

-- D2c.

/-- Termwise: `wt(n+1) - wt(n) = (Σ_i s_i) · v(n)`. -/
lemma e1361wt_diff (y : ℕ → ℂ) (n : ℤ) (s : Fin N → Fin (N+1)) :
    e1361wt y (n+1) s - e1361wt y n s
      = ∑ i : Fin N, (s i : ℂ) * e1361v y n s := by
  set k := ∑ i : Fin N, (s i).val with hk
  have hfall : ch13Falling (n+1) k - ch13Falling n k = (k:ℂ) * ch13Falling n (k-1) := by
    rcases k with _ | m
    · simp [ch13Falling]
    · rw [e1361Falling_succ, Nat.succ_sub_one]
      push_cast
      ring
  have hsum : (∑ i : Fin N, (s i : ℂ)) = (k:ℂ) := by
    rw [hk]
    push_cast
    rfl
  unfold e1361wt e1361v
  set P : ℂ := ∏ i : Fin N, y (i.val+1) ^ (s i).val with hP
  set F : ℂ := ∏ i : Fin N, ((Nat.factorial (s i).val : ℕ) : ℂ) with hF
  rw [← Finset.sum_mul, hsum]
  calc
    (-1:ℂ)^k * ch13Falling (n+1) k * P / F - (-1:ℂ)^k * ch13Falling n k * P / F
        = ((-1:ℂ)^k * (ch13Falling (n+1) k - ch13Falling n k)) * P / F := by ring
    _ = ((-1:ℂ)^k * ((k:ℂ) * ch13Falling n (k-1))) * P / F := by rw [hfall]
    _ = (k:ℂ) * ((-1:ℂ)^k * ch13Falling n (k-1) * P / F) := by ring

/-- Splitting the `n+1` weight: `B(n+1,N) - B(n,N) = Σ_i Σ_s s_i · v(s)`. -/
lemma e1361B_split (y : ℕ → ℂ) (n : ℤ) (N : ℕ) :
    (∑ s ∈ e1361PN N N, e1361wt y (n+1) s) - (∑ s ∈ e1361PN N N, e1361wt y n s)
      = ∑ i : Fin N, ∑ s ∈ e1361PN N N, (s i : ℂ) * e1361v y n s := by
  rw [← Finset.sum_sub_distrib]
  trans ∑ s ∈ e1361PN N N, ∑ i : Fin N, (s i : ℂ) * e1361v y n s
  · apply Finset.sum_congr rfl
    intro s _
    exact e1361wt_diff y n s
  · rw [Finset.sum_comm]

-- D2d.

/-- Decrement the `i`-th coordinate. -/
def e1361dec (i : Fin N) (s : Fin N → Fin (N+1)) : Fin N → Fin (N+1) :=
  Function.update s i ⟨(s i).val - 1, by have := (s i).isLt; omega⟩

/-- Increment the `i`-th coordinate, if it fits in `Fin (N+1)`. -/
def e1361inc (i : Fin N) (s : Fin N → Fin (N+1)) : Fin N → Fin (N+1) :=
  Function.update s i (if h : (s i).val + 1 < N+1 then ⟨(s i).val + 1, h⟩ else s i)

lemma e1361dec_self (i : Fin N) (s : Fin N → Fin (N+1)) :
    (e1361dec i s i).val = (s i).val - 1 := by
  simp [e1361dec, Function.update]

lemma e1361dec_ne (i : Fin N) (s : Fin N → Fin (N+1)) {j : Fin N} (h : j ≠ i) :
    e1361dec i s j = s j := by
  simp [e1361dec, Function.update, h]

lemma e1361inc_self (i : Fin N) (s : Fin N → Fin (N+1))
    (h : (s i).val + 1 < N+1) :
    (e1361inc i s i).val = (s i).val + 1 := by
  simp [e1361inc, Function.update, h]

lemma e1361inc_ne (i : Fin N) (s : Fin N → Fin (N+1)) {j : Fin N} (h : j ≠ i) :
    e1361inc i s j = s j := by
  simp [e1361inc, Function.update, h]

/-- Decrementing lowers the total number of parts by one. -/
lemma e1361dec_sum (i : Fin N) (s : Fin N → Fin (N+1)) (h : (s i).val ≠ 0) :
    (∑ j : Fin N, (s j).val) = (∑ j : Fin N, (e1361dec i s j).val) + 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hcongr : (∑ j ∈ Finset.univ.erase i, (e1361dec i s j).val)
      = ∑ j ∈ Finset.univ.erase i, (s j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [e1361dec_ne i s (Finset.ne_of_mem_erase hj)]
  rw [hcongr, e1361dec_self]
  have h1 : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr h
  omega

/-- Decrementing lowers the weighted sum by `i+1`. -/
lemma e1361dec_sum_wt (i : Fin N) (s : Fin N → Fin (N+1)) (h : (s i).val ≠ 0) :
    (∑ j : Fin N, (j.val+1)*(e1361dec i s j).val) + (i.val+1)
      = ∑ j : Fin N, (j.val+1)*(s j).val := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hcongr : (∑ j ∈ Finset.univ.erase i, (j.val+1)*(e1361dec i s j).val)
      = ∑ j ∈ Finset.univ.erase i, (j.val+1)*(s j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [e1361dec_ne i s (Finset.ne_of_mem_erase hj)]
  rw [hcongr, e1361dec_self]
  have h1 : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr h
  have hstep : (i.val+1)*((s i).val - 1) + (i.val+1) = (i.val+1)*(s i).val := by
    nth_rewrite 2 [← Nat.sub_add_cancel h1]
    rw [Nat.mul_succ]
  rw [Nat.add_assoc, hstep]

/-- Incrementing raises the weighted sum by `i+1`. -/
lemma e1361inc_sum_wt (i : Fin N) (s : Fin N → Fin (N+1))
    (h : (s i).val + 1 < N+1) :
    (∑ j : Fin N, (j.val+1)*(e1361inc i s j).val)
      = (∑ j : Fin N, (j.val+1)*(s j).val) + (i.val+1) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hcongr : (∑ j ∈ Finset.univ.erase i, (j.val+1)*(e1361inc i s j).val)
      = ∑ j ∈ Finset.univ.erase i, (j.val+1)*(s j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [e1361inc_ne i s (Finset.ne_of_mem_erase hj)]
  rw [hcongr, e1361inc_self i s h, Nat.mul_succ]
  ac_rfl

/-- Decrementing divides the `y`-product by `y (i+1)`. -/
lemma e1361dec_prod_pow (y : ℕ → ℂ) (i : Fin N) (s : Fin N → Fin (N+1))
    (h : (s i).val ≠ 0) :
    (∏ j : Fin N, y (j.val+1)^(s j).val)
      = (∏ j : Fin N, y (j.val+1)^(e1361dec i s j).val) * y (i.val+1) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hcongr : (∏ j ∈ Finset.univ.erase i, y (j.val+1)^(e1361dec i s j).val)
      = ∏ j ∈ Finset.univ.erase i, y (j.val+1)^(s j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [e1361dec_ne i s (Finset.ne_of_mem_erase hj)]
  rw [hcongr, e1361dec_self]
  have h1 : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr h
  have hpow : y (i.val+1) ^ (s i).val = y (i.val+1) ^ ((s i).val - 1) * y (i.val+1) := by
    nth_rewrite 1 [← Nat.sub_add_cancel h1]
    rw [pow_succ]
  rw [hpow]
  ring

/-- Decrementing divides the factorial product by `s i`. -/
lemma e1361dec_prod_fact (i : Fin N) (s : Fin N → Fin (N+1)) (h : (s i).val ≠ 0) :
    (∏ j : Fin N, ((Nat.factorial (s j).val : ℕ) : ℂ))
      = (∏ j : Fin N, ((Nat.factorial (e1361dec i s j).val : ℕ) : ℂ)) * (s i : ℂ) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hcongr : (∏ j ∈ Finset.univ.erase i, ((Nat.factorial (e1361dec i s j).val : ℕ) : ℂ))
      = ∏ j ∈ Finset.univ.erase i, ((Nat.factorial (s j).val : ℕ) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [e1361dec_ne i s (Finset.ne_of_mem_erase hj)]
  rw [hcongr, e1361dec_self]
  have h1 : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr h
  have hfact : Nat.factorial (s i).val = Nat.factorial ((s i).val - 1) * (s i).val := by
    rw [← Nat.sub_add_cancel h1, Nat.factorial_succ, Nat.sub_add_cancel h1, Nat.mul_comm]
  rw [hfact]
  push_cast
  ring

/-- Increment then decrement is the identity (for `s i ≠ 0`). -/
lemma e1361inc_dec (i : Fin N) (s : Fin N → Fin (N+1)) (h : (s i).val ≠ 0) :
    e1361inc i (e1361dec i s) = s := by
  funext j
  by_cases hji : j = i
  · rw [hji]
    apply Fin.ext
    have h1 : 1 ≤ (s i).val := Nat.one_le_iff_ne_zero.mpr h
    have hcond : (e1361dec i s i).val + 1 < N+1 := by
      rw [e1361dec_self]; have := (s i).isLt; omega
    rw [e1361inc_self i (e1361dec i s) hcond, e1361dec_self]
    omega
  · rw [e1361inc_ne i (e1361dec i s) hji, e1361dec_ne i s hji]

/-- Decrement then increment is the identity (when the increment fits). -/
lemma e1361dec_inc (i : Fin N) (s : Fin N → Fin (N+1))
    (h : (s i).val + 1 < N+1) :
    e1361dec i (e1361inc i s) = s := by
  funext j
  by_cases hji : j = i
  · rw [hji]
    apply Fin.ext
    rw [e1361dec_self, e1361inc_self i s h]
    omega
  · rw [e1361dec_ne i (e1361inc i s) hji, e1361inc_ne i s hji]

/-- Decrementing a tuple of weight `N` gives weight `N - (i+1)`. -/
lemma e1361dec_mem (i : Fin N) (s : Fin N → Fin (N+1)) (hs : s ∈ e1361PN N N)
    (h : (s i).val ≠ 0) : e1361dec i s ∈ e1361PN N (N - (i.val+1)) := by
  rw [e1361PN]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hW : (∑ j : Fin N, (j.val+1)*(e1361dec i s j).val) + (i.val+1) = N := by
    rw [e1361dec_sum_wt i s h]
    exact (Finset.mem_filter.mp hs).2
  exact Nat.eq_sub_of_add_eq hW

/-- For a tuple of weight `N - (i+1)`, the increment fits. -/
lemma e1361inc_bound (i : Fin N) (s : Fin N → Fin (N+1))
    (hs : s ∈ e1361PN N (N - (i.val+1))) : (s i).val + 1 < N+1 := by
  have hle := e1361PN_coord_le (N-(i.val+1)) N s hs i
  have hi1 : i.val + 1 ≤ N := by have := i.isLt; omega
  omega

/-- Incrementing a tuple of weight `N - (i+1)` gives weight `N`, and the `i`-th
coordinate is nonzero. -/
lemma e1361inc_mem (i : Fin N) (s : Fin N → Fin (N+1))
    (hs : s ∈ e1361PN N (N - (i.val+1))) :
    e1361inc i s ∈ (e1361PN N N).filter (fun s => (s i).val ≠ 0) := by
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [e1361PN]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [e1361inc_sum_wt i s (e1361inc_bound i s hs)]
    have hW' : ∑ j : Fin N, (j.val+1)*(s j).val = N - (i.val+1) :=
      (Finset.mem_filter.mp hs).2
    rw [hW']
    have hi1 : i.val + 1 ≤ N := by have := i.isLt; omega
    omega
  · intro hzero
    have hval : ((e1361inc i s) i).val = 0 := by rw [hzero]
    rw [e1361inc_self i s (e1361inc_bound i s hs)] at hval
    omega

/-- Termwise identity behind `B_remove`. -/
lemma e1361remove_term (y : ℕ → ℂ) (n : ℤ) (i : Fin N) (s : Fin N → Fin (N+1))
    (h : (s i).val ≠ 0) :
    -(y (i.val+1)) * e1361wt y n (e1361dec i s) = (s i : ℂ) * e1361v y n s := by
  have hsum := e1361dec_sum i s h
  have hP := e1361dec_prod_pow y i s h
  have hF := e1361dec_prod_fact i s h
  have hsi : (s i : ℂ) ≠ 0 := by
    exact_mod_cast h
  have hF' : (∏ j : Fin N, ((Nat.factorial (e1361dec i s j).val : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast Nat.factorial_ne_zero _
  unfold e1361wt e1361v
  rw [hsum, hP, hF]
  rw [pow_succ, Nat.succ_sub_one]
  field_simp [hF', hsi]

/-- Removing one copy of part `i+1`: `Σ_s s_i · v(s) = -y_{i+1} B(n, N-(i+1))`. -/
lemma e1361B_remove (y : ℕ → ℂ) (n : ℤ) (N : ℕ) (i : Fin N) :
    (∑ s ∈ e1361PN N N, (s i : ℂ) * e1361v y n s)
      = -(y (i.val+1)) * ∑ s' ∈ e1361PN N (N - (i.val+1)), e1361wt y n s' := by
  have hfilter : (∑ s ∈ (e1361PN N N).filter (fun s => (s i).val ≠ 0), (s i : ℂ) * e1361v y n s)
      = ∑ s ∈ e1361PN N N, (s i : ℂ) * e1361v y n s := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : (s i).val = 0
    · simp [h]
    · simp [h]
  rw [← hfilter]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (e1361dec i) (e1361inc i) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact e1361dec_mem i s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
  · intro s' hs'
    exact e1361inc_mem i s' hs'
  · intro s hs
    exact e1361inc_dec i s (Finset.mem_filter.mp hs).2
  · intro s' hs'
    exact e1361dec_inc i s' (e1361inc_bound i s' hs')
  · intro s hs
    exact (e1361remove_term y n i s (Finset.mem_filter.mp hs).2).symm

-- D2e.

/-- The convolution recursion. -/
lemma e1361B_step (y : ℕ → ℂ) (n : ℤ) (N : ℕ) :
    e1361B y (n+1) N = ∑ j ∈ Finset.range (N+1), e1361B y n j * e1361c y (N-j) := by
  have hc0 : e1361c y 0 = 1 := by simp [e1361c]
  rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_one]
  -- B(n+1,N) - B(n,N) as a double sum
  have hsplit := e1361B_split y n N
  rw [← e1361B_extend y (n+1) N N le_rfl, ← e1361B_extend y n N N le_rfl] at hsplit
  -- each inner sum is -y_{i+1} * B(n, N-(i+1))
  have hrem : ∀ i : Fin N, (∑ s ∈ e1361PN N N, (s i : ℂ) * e1361v y n s)
      = -(y (i.val+1)) * e1361B y n (N - (i.val+1)) := by
    intro i
    rw [e1361B_remove, ← e1361B_extend y n N (N - (i.val+1)) (Nat.sub_le _ _)]
  have hsum : (∑ i : Fin N, ∑ s ∈ e1361PN N N, (s i : ℂ) * e1361v y n s)
      = ∑ i : Fin N, -(y (i.val+1)) * e1361B y n (N - (i.val+1)) :=
    Finset.sum_congr rfl (fun i _ => hrem i)
  -- reindex Fin N -> range N, then reflect j ↦ N-1-j
  have hreindex : (∑ i : Fin N, -(y (i.val+1)) * e1361B y n (N - (i.val+1)))
      = ∑ j ∈ Finset.range N, e1361B y n j * e1361c y (N-j) := by
    calc (∑ i : Fin N, -(y (i.val+1)) * e1361B y n (N - (i.val+1)))
        = ∑ i ∈ Finset.range N, -(y (i+1)) * e1361B y n (N - (i+1)) :=
          (Finset.sum_range (fun i => -(y (i+1)) * e1361B y n (N - (i+1)))).symm
      _ = ∑ j ∈ Finset.range N, -(y (N-1-j+1)) * e1361B y n (N - (N-1-j+1)) :=
          (Finset.sum_range_reflect (fun i => -(y (i+1)) * e1361B y n (N - (i+1))) N).symm
      _ = ∑ j ∈ Finset.range N, e1361B y n j * e1361c y (N-j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          have h2 : N - (N - 1 - j + 1) = j := by omega
          have h1 : N - 1 - j + 1 = N - j := by omega
          have hne : N - j ≠ 0 := by omega
          rw [h2, h1, e1361c, if_neg hne]
          ring
  rw [← hreindex, ← hsum, ← hsplit]
  ring

-- D3.

/-- Uniqueness of solutions of the convolution recursion. -/
lemma e1361conv_unique (c : ℕ → ℂ) (hc0 : c 0 = 1)
    (X Y : ℤ → ℕ → ℂ) (hXY0 : X 0 = Y 0)
    (hX : ∀ n : ℤ, ∀ N : ℕ, X (n+1) N = ∑ j ∈ Finset.range (N+1), X n j * c (N-j))
    (hY : ∀ n : ℤ, ∀ N : ℕ, Y (n+1) N = ∑ j ∈ Finset.range (N+1), Y n j * c (N-j)) :
    X = Y := by
  -- backward step: agreement at m+1 forces agreement at m (uses c 0 = 1)
  have down : ∀ m : ℤ, X (m+1) = Y (m+1) → X m = Y m := by
    intro m h
    funext N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have e1 := hX m N
      have e2 := hY m N
      rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_one] at e1 e2
      have hs : ∑ j ∈ Finset.range N, X m j * c (N-j)
          = ∑ j ∈ Finset.range N, Y m j * c (N-j) :=
        Finset.sum_congr rfl (fun j hj => by rw [ih j (Finset.mem_range.mp hj)])
      have h' : X (m+1) N = Y (m+1) N := congrFun h N
      calc X m N = X (m+1) N - ∑ j ∈ Finset.range N, X m j * c (N-j) := by
            rw [e1]; ring
        _ = Y (m+1) N - ∑ j ∈ Finset.range N, Y m j * c (N-j) := by
            rw [h', hs]
        _ = Y m N := by
            rw [e2]; ring
  funext n
  induction n using Int.induction_on with
  | zero => exact hXY0
  | succ i hi =>
      funext N
      rw [hX i N, hY i N, hi]
  | pred i hi =>
      apply down
      rw [sub_add_cancel]
      exact hi

end RamanujanLostNotebook.PartI
end


