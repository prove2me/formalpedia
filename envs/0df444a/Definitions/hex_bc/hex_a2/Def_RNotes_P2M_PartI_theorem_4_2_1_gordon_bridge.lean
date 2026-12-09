-- Prove2me | Definitions.hex_bc.hex_a2.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_bridge
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_bridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:13:33.632992+00:00
-- url     : https://prove2.me/theorems/bca258fc-1c9f-5a62-81df-14d6fea4f371
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_bridge
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_bridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_bridge of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_7b.hex_52.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_product
import Definitions.hex_b1.hex_3a.Def_RamanujanLostNotebook_PartI_ch04_ch04B

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package F: bridge to the fixed `ch04B`.

We identify the frequency vectors counted by `B_{k,i}(m,n)` with the functions
counted by `ch04B k i n` whose total multiplicity is `m`, and sum over `m`.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

noncomputable section

/-- The functions counted by `ch04B k i n`, for `n ≥ 0`. -/
def ch04BSubtype (k i n : ℕ) : Type :=
  {f : Fin (n+1) → Fin (n+1) // (f 0).val = 0 ∧
    (∑ j : Fin (n+1), j.val * (f j).val) = n ∧
    (∀ a b : Fin (n+1), b.val = a.val + 1 → (f a).val + (f b).val < k) ∧
    (∀ a : Fin (n+1), a.val = 1 → (f a).val < i)}

/-- The fiber of `ch04B k i n` at total multiplicity `m`. -/
def ch04BFiber (k i m n : ℕ) : Type :=
  {f : Fin (n+1) → Fin (n+1) // (f 0).val = 0 ∧
    (∑ j : Fin (n+1), j.val * (f j).val) = n ∧
    (∀ a b : Fin (n+1), b.val = a.val + 1 → (f a).val + (f b).val < k) ∧
    (∀ a : Fin (n+1), a.val = 1 → (f a).val < i) ∧
    (∑ j : Fin (n+1), (f j).val) = m}

instance ch04BSubtype.fintype (k i n : ℕ) : Fintype (ch04BSubtype k i n) := by
  classical
  unfold ch04BSubtype
  infer_instance

instance ch04BFiber.fintype (k i m n : ℕ) : Fintype (ch04BFiber k i m n) := by
  classical
  unfold ch04BFiber
  infer_instance

/-- Reindex a sum over `Fin (n+1)` as a sum over `range (n+1)`. -/
theorem sum_fin_eq_sum_range' (n : ℕ) (g : Fin (n+1) → ℕ) :
    (∑ j : Fin (n+1), g j) =
      ∑ j ∈ Finset.range (n+1), g ⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  let f : ℕ → ℕ := fun j => g ⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have h1 : (∑ j : Fin (n+1), g j) = ∑ j : Fin (n+1), f j.val := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, Nat.mod_eq_of_lt j.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range f]

/-- The encoding of a function `Fin (n+1) → Fin (n+1)` as a frequency vector. -/
def fiberToFreq (n : ℕ) (v : Fin (n+1) → Fin (n+1)) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (n+1))
    (fun j => if h : j ≤ n then (v ⟨j, Nat.lt_succ_of_le h⟩).val else 0)
    (by
      intro j hj
      rw [Finset.mem_range]
      by_contra h
      apply hj
      rw [dif_neg (show ¬ j ≤ n by omega)])

@[simp] theorem fiberToFreq_apply (n j : ℕ) (v : Fin (n+1) → Fin (n+1)) :
    fiberToFreq n v j = if h : j ≤ n then (v ⟨j, Nat.lt_succ_of_le h⟩).val else 0 :=
  Finsupp.onFinset_apply

theorem fiberToFreq_zero (n : ℕ) (v : Fin (n+1) → Fin (n+1)) :
    fiberToFreq n v 0 = (v 0).val := by
  rw [fiberToFreq_apply, dif_pos (Nat.zero_le n)]
  rfl

theorem fiberToFreq_of_lt (n j : ℕ) (hj : j < n+1) (v : Fin (n+1) → Fin (n+1)) :
    fiberToFreq n v j = (v ⟨j, hj⟩).val := by
  rw [fiberToFreq_apply]
  simp [Nat.lt_succ_iff.mp hj]

theorem fiberToFreq_of_gt (n j : ℕ) (hj : n < j) (v : Fin (n+1) → Fin (n+1)) :
    fiberToFreq n v j = 0 := by
  rw [fiberToFreq_apply]
  simp [show ¬ j ≤ n by omega]

theorem fiberToFreq_support_subset (n : ℕ) (v : Fin (n+1) → Fin (n+1)) :
    (fiberToFreq n v).support ⊆ Finset.range (n+1) := by
  intro j hj
  simp only [Finset.mem_range]
  by_contra h
  have hgt : n < j := by omega
  have h0 : fiberToFreq n v j = 0 := fiberToFreq_of_gt n j hgt v
  exact (Finsupp.mem_support_iff.mp hj) h0

/-- The weight of the encoded frequency vector. -/
theorem fiberToFreq_weight (n : ℕ) (v : Fin (n+1) → Fin (n+1)) :
    freqWeight (fiberToFreq n v) = ∑ j : Fin (n+1), j.val * (v j).val := by
  rw [freqWeight]
  change (fiberToFreq n v).sum (fun j w => j * w) = _
  rw [Finsupp.sum_of_support_subset (fiberToFreq n v) (fiberToFreq_support_subset n v)
      (fun j w => j * w) (by intro i hi; simp)]
  rw [Finset.sum_range (fun j => j * (fiberToFreq n v) j)]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x => (j : ℕ) * x) (fiberToFreq_of_lt n j.val j.isLt v)

/-- The length of the encoded frequency vector. -/
theorem fiberToFreq_length (n : ℕ) (v : Fin (n+1) → Fin (n+1)) :
    freqLength (fiberToFreq n v) = ∑ j : Fin (n+1), (v j).val := by
  rw [freqLength]
  change (fiberToFreq n v).sum (fun j w => w) = _
  rw [Finsupp.sum_of_support_subset (fiberToFreq n v) (fiberToFreq_support_subset n v)
      (fun j w => w) (by intro i hi; simp)]
  rw [Finset.sum_range (fun j => (fiberToFreq n v) j)]
  apply Finset.sum_congr rfl
  intro j _
  exact fiberToFreq_of_lt n j.val j.isLt v

/-- The total multiplicity is at most the weight, when the zero multiplicity vanishes. -/
theorem fiber_total_le_weight (n : ℕ) (v : Fin (n+1) → Fin (n+1)) (h0 : (v 0).val = 0) :
    (∑ j : Fin (n+1), (v j).val) ≤ ∑ j : Fin (n+1), j.val * (v j).val := by
  apply Finset.sum_le_sum
  intro j hj
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq]
    simp [h0]
  · have hj1 : 1 ≤ j.val := by omega
    calc (v j).val = 1 * (v j).val := by ring
      _ ≤ j.val * (v j).val := Nat.mul_le_mul_right _ hj1

/-- The decoding of a frequency vector of weight `n` as a function `Fin (n+1) → Fin (n+1)`. -/
def freqToFin (n : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (hw : freqWeight f = n) :
    Fin (n+1) → Fin (n+1) :=
  fun j => ⟨f j.val, Nat.lt_succ_of_le (freqValue_le h0 hw j.val)⟩

@[simp] theorem freqToFin_val (n : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (hw : freqWeight f = n)
    (j : Fin (n+1)) : (freqToFin n f h0 hw j).val = f j.val := rfl

theorem freqToFin_zero (n : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (hw : freqWeight f = n) :
    (freqToFin n f h0 hw 0).val = 0 := by
  simp [freqToFin, h0]

theorem freqToFin_weight (n : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (hw : freqWeight f = n) :
    (∑ j : Fin (n+1), j.val * (freqToFin n f h0 hw j).val) = n := by
  have hsum : (∑ j : Fin (n+1), j.val * (freqToFin n f h0 hw j).val) = freqWeight f := by
    rw [freqWeight]
    symm
    change f.sum (fun j w => j * w) = _
    rw [Finsupp.sum_of_support_subset f (s := Finset.range (n+1))
        (by intro j hj; exact Finset.mem_range.mpr (mem_support_lt_succ hw hj))
        (fun j w => j * w) (by intro i hi; simp)]
    exact Finset.sum_range (fun j => j * f j)
  rw [hsum, hw]

theorem freqToFin_length (n m : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (hw : freqWeight f = n)
    (hl : freqLength f = m) :
    (∑ j : Fin (n+1), (freqToFin n f h0 hw j).val) = m := by
  have hsum : (∑ j : Fin (n+1), (freqToFin n f h0 hw j).val) = freqLength f := by
    rw [freqLength]
    symm
    change f.sum (fun j w => w) = _
    rw [Finsupp.sum_of_support_subset f (s := Finset.range (n+1))
        (by intro j hj; exact Finset.mem_range.mpr (mem_support_lt_succ hw hj))
        (fun j w => w) (by intro i hi; simp)]
    exact Finset.sum_range (fun j => f j)
  rw [hsum, hl]

/-- The equivalence between `GordonFreq k i m n` and the fiber of `ch04B` at `m`. -/
def gordonFreq_equiv_fiber (k i m n : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    GordonFreq k i m n ≃ ch04BFiber k i m n where
  toFun f := by
    refine ⟨freqToFin n f.1 f.2.1 f.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact freqToFin_zero n f.1 f.2.1 f.2.2.1
    · exact freqToFin_weight n f.1 f.2.1 f.2.2.1
    · intro a b hab
      by_cases ha0 : a.val = 0
      · have hb1 : b.val = 1 := by omega
        have hfa : (freqToFin n f.1 f.2.1 f.2.2.1 a).val = 0 := by
          simp [freqToFin, ha0, f.2.1]
        have hfb : (freqToFin n f.1 f.2.1 f.2.2.1 b).val = f.1 1 := by
          simp [freqToFin, hb1]
        rw [hfa, hfb]
        have := f.2.2.2.2.2
        omega
      · have ha1 : 1 ≤ a.val := by omega
        have hfa : (freqToFin n f.1 f.2.1 f.2.2.1 a).val = f.1 a.val := by
          simp [freqToFin]
        have hfb : (freqToFin n f.1 f.2.1 f.2.2.1 b).val = f.1 (a.val + 1) := by
          simp [freqToFin, hab]
        rw [hfa, hfb]
        exact f.2.2.2.2.1 a.val ha1
    · intro a ha
      have hfa : (freqToFin n f.1 f.2.1 f.2.2.1 a).val = f.1 1 := by
        simp [freqToFin, ha]
      rw [hfa]
      exact f.2.2.2.2.2
    · exact freqToFin_length n m f.1 f.2.1 f.2.2.1 f.2.2.2.1
  invFun v := by
    refine ⟨fiberToFreq n v.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fiberToFreq_zero]; exact v.2.1
    · rw [fiberToFreq_weight]; exact v.2.2.1
    · rw [fiberToFreq_length]; exact v.2.2.2.2.2
    · intro j hj
      by_cases hjn : j + 1 ≤ n
      · have h1 : fiberToFreq n v.1 j = (v.1 ⟨j, by omega⟩).val :=
          fiberToFreq_of_lt n j (by omega) v.1
        have h2 : fiberToFreq n v.1 (j+1) = (v.1 ⟨j+1, by omega⟩).val :=
          fiberToFreq_of_lt n (j+1) (by omega) v.1
        rw [h1, h2]
        exact v.2.2.2.1 ⟨j, by omega⟩ ⟨j+1, by omega⟩ (by simp)
      · have hgt : n < j + 1 := by omega
        have h2 : fiberToFreq n v.1 (j+1) = 0 := fiberToFreq_of_gt n (j+1) hgt v.1
        rw [h2, Nat.add_zero]
        by_cases hjn' : n < j
        · have h1 : fiberToFreq n v.1 j = 0 := fiberToFreq_of_gt n j hjn' v.1
          rw [h1]; omega
        · have hj_eq : j = n := by omega
          have hn1 : 1 ≤ n := by omega
          rw [hj_eq, fiberToFreq_of_lt n n (Nat.lt_succ_self n) v.1]
          have hcond := v.2.2.2.1 ⟨n-1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
            (show n = n - 1 + 1 by omega)
          omega
    · by_cases hn : 1 ≤ n
      · rw [fiberToFreq_of_lt n 1 (by omega) v.1]
        exact v.2.2.2.2.1 ⟨1, by omega⟩ rfl
      · rw [fiberToFreq_of_gt n 1 (by omega) v.1]
        omega
  left_inv f := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    by_cases hj : j ≤ n
    · rw [fiberToFreq_of_lt n j (by omega)]
      simp [freqToFin]
    · rw [fiberToFreq_of_gt n j (by omega)]
      symm
      by_contra hne
      have := mem_support_lt_succ f.2.2.1 (Finsupp.mem_support_iff.mpr hne)
      omega
  right_inv v := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    rw [freqToFin_val, fiberToFreq_of_lt n j.val j.isLt]


/-- `ch04B k i n` for `n ≥ 0` is the cardinality of `ch04BSubtype`. -/
theorem ch04B_of_nat (k i n : ℕ) :
    ch04B k i (n:ℤ) = (Fintype.card (ch04BSubtype k i n) : ℤ) := by
  unfold ch04B
  rw [if_neg (show ¬ ((n:ℤ) < 0) by omega)]
  exact Nat.cast_inj.mpr (Fintype.card_congr' rfl)

/-- The `ch04BSubtype` decomposes into fibers by total multiplicity. -/
def ch04BSubtype_equiv_sigma (k i n : ℕ) :
    ch04BSubtype k i n ≃ Σ m : Fin (n+1), ch04BFiber k i m.val n where
  toFun f := by
    refine ⟨⟨∑ j : Fin (n+1), (f.1 j).val, ?_⟩,
      ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2, rfl⟩⟩
    have h := fiber_total_le_weight n f.1 f.2.1
    rw [f.2.2.1] at h
    omega
  invFun x := ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨m, hm⟩, ⟨g, h0, hw, hadj, h1, hsum⟩⟩
    change (∑ j : Fin (n+1), (g j).val) = m at hsum
    subst hsum
    rfl

/-- `ch04B k i n` is the sum of the fiber cardinalities. -/
theorem ch04B_eq_sum_fiber (k i n : ℕ) :
    ch04B k i (n:ℤ) = ∑ m : Fin (n+1), (Fintype.card (ch04BFiber k i m.val n) : ℤ) := by
  rw [ch04B_of_nat, Fintype.card_congr (ch04BSubtype_equiv_sigma k i n),
    Fintype.card_sigma, Nat.cast_sum]

/-- `B k i m n` for `m, n ≥ 0` is the cardinality of `GordonFreq`. -/
theorem B_of_nat (k i m n : ℕ) :
    B k i (m:ℤ) (n:ℤ) = (Fintype.card (GordonFreq k i m n) : ℤ) := by
  unfold B
  rw [dif_neg (show ¬ ((m:ℤ) < 0) by omega), dif_neg (show ¬ ((n:ℤ) < 0) by omega)]
  all_goals rfl

/-- Lemma 39: the refined Gordon counts sum to `ch04B`. -/
theorem sum_refined_gordonB_eq_ch04B (k i n : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    (∑ m ∈ Finset.range (n+1), B k i (m:ℤ) (n:ℤ)) = ch04B k i (n:ℤ) := by
  rw [ch04B_eq_sum_fiber]
  rw [Fin.sum_univ_eq_sum_range (fun m => (Fintype.card (ch04BFiber k i m n) : ℤ))]
  apply Finset.sum_congr rfl
  intro m _
  rw [B_of_nat]
  exact Nat.cast_inj.mpr (Fintype.card_congr (gordonFreq_equiv_fiber k i m n hk hi hik))

/-- Lemma 40: the coefficient of the forbidden-residue product is `ch04B`. -/
theorem gordon_partition_theorem_coeff (k i n : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (r4G ℤ (fun m => ¬(m % (2*k+1) = 0 ∨ m % (2*k+1) = i ∨
      m % (2*k+1) = 2*k+1-i))).coeff n = ch04B k i (n:ℤ) := by
  have hk : 1 ≤ k := by omega
  rw [← evalXOne_gordonJ_eq_r4G k i hk hi1 hik, evalXOne_coeff,
    ← sum_refined_gordonB_eq_ch04B k i n hk hi1 hik]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← gordonJcoeff_eq_B k i (m:ℤ) (n:ℤ) hik]
  rw [gordonJcoeff, bicoeffZ_of_nonneg _ _ _ (by omega) (by omega)]
  simp

end
end RamanujanLostNotebook.PartI


