-- Prove2me | Definitions.hex_60.hex_ab.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_freq
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_freq
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:10:47.499449+00:00
-- url     : https://prove2.me/theorems/60ab8139-fbc0-52ac-b164-0290997ec412
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_freq
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_freq` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_freq of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_33.hex_07.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_biseries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package C: the frequency-restricted partition side.

`GordonFreq k i m n` is the finite type of frequency vectors `f : ℕ →₀ ℕ` with
`f 0 = 0`, weight `n`, length `m`, adjacent sums `< k`, and `f 1 < i`.
`B k i m n` is its cardinality, extended by zero to negative arguments.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

noncomputable section

/-- The weight `‖f‖ = ∑ j·f_j`. -/
def freqWeight (f : ℕ →₀ ℕ) : ℕ := ∑ j ∈ f.support, j * f j

/-- The length `|f| = ∑ f_j`. -/
def freqLength (f : ℕ →₀ ℕ) : ℕ := ∑ j ∈ f.support, f j

/-- The frequency vectors counted by `B_{k,i}(m,n)`. -/
def GordonFreq (k i m n : ℕ) : Type :=
  {f : ℕ →₀ ℕ // f 0 = 0 ∧ freqWeight f = n ∧ freqLength f = m ∧
    (∀ j, 1 ≤ j → f j + f (j+1) < k) ∧ f 1 < i}

theorem le_freqWeight_of_mem {f : ℕ →₀ ℕ} {j : ℕ} (hj : j ∈ f.support) :
    j ≤ freqWeight f := by
  rw [freqWeight]
  have hterm : j ≤ j * f j := by
    have hpos : 0 < f j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    nlinarith
  exact le_trans hterm (Finset.single_le_sum (f := fun i => i * f i) (fun i _ => Nat.zero_le _) hj)

theorem mem_support_lt_succ {f : ℕ →₀ ℕ} (h : freqWeight f = n) {j : ℕ}
    (hj : j ∈ f.support) : j < n+1 := by
  have := le_freqWeight_of_mem hj
  omega

theorem freqValue_le {f : ℕ →₀ ℕ} (h0 : f 0 = 0) (h : freqWeight f = n) (j : ℕ) :
    f j ≤ n := by
  by_cases hj : j ∈ f.support
  · have hjpos : 0 < j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      exact False.elim ((Finsupp.mem_support_iff.mp hj) h0)
    have hterm : j * f j ≤ freqWeight f :=
      Finset.single_le_sum (f := fun i => i * f i) (fun i _ => Nat.zero_le _) hj
    have hle : f j ≤ j * f j := by
      calc f j = 1 * f j := by ring
        _ ≤ j * f j := by gcongr; omega
    omega
  · rw [Finsupp.notMem_support_iff.mp hj]
    omega

theorem le_freqLength_of_mem {f : ℕ →₀ ℕ} {j : ℕ} (hj : j ∈ f.support) :
    f j ≤ freqLength f := by
  rw [freqLength]
  exact Finset.single_le_sum (f := fun i => f i) (fun i _ => Nat.zero_le _) hj

theorem eq_zero_of_freqLength_eq_zero {f : ℕ →₀ ℕ} (h : freqLength f = 0) : f = 0 := by
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ f.support
  · have hle := le_freqLength_of_mem hj
    rw [h] at hle
    exact Nat.eq_zero_of_le_zero hle
  · exact Finsupp.notMem_support_iff.mp hj

theorem eq_zero_of_freqWeight_eq_zero {f : ℕ →₀ ℕ} (h0 : f 0 = 0)
    (h : freqWeight f = 0) : f = 0 := by
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ f.support
  · have hterm : j * f j ≤ freqWeight f :=
      Finset.single_le_sum (f := fun i => i * f i) (fun i _ => Nat.zero_le _) hj
    rw [h] at hterm
    have hmul : j * f j = 0 := Nat.eq_zero_of_le_zero hterm
    rcases Nat.mul_eq_zero.mp hmul with hj0 | hfj
    · subst hj0
      exact h0
    · exact hfj
  · exact Finsupp.notMem_support_iff.mp hj

/-- The encoding of a frequency vector of weight `n` as a function `Fin (n+1) → Fin (n+1)`. -/
def freqEmbed (n : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (h : freqWeight f = n) :
    Fin (n+1) → Fin (n+1) :=
  fun j => ⟨f j.val, Nat.lt_succ_of_le (freqValue_le h0 h j.val)⟩

instance GordonFreq.fintype (k i m n : ℕ) : Fintype (GordonFreq k i m n) :=
  Fintype.ofInjective (fun f : GordonFreq k i m n =>
    freqEmbed n f.1 f.2.1 f.2.2.1) (by
    intro f g h
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    by_cases hj : j < n+1
    · have := congrFun h ⟨j, hj⟩
      simpa [freqEmbed] using this
    · have hfj : f.1 j = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        have := mem_support_lt_succ f.2.2.1 hmem
        omega
      have hgj : g.1 j = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        have := mem_support_lt_succ g.2.2.1 hmem
        omega
      rw [hfj, hgj])

/-- The count `B_{k,i}(m,n)`, extended by zero to negative arguments. -/
def B (k i : ℕ) (m n : ℤ) : ℤ :=
  if hm : m < 0 then 0 else if hn : n < 0 then 0 else
    (Fintype.card (GordonFreq k i m.toNat n.toNat) : ℤ)

/-- The zero frequency vector, of weight and length `0`. -/
def gordonFreq_zero (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) : GordonFreq k i 0 0 :=
  ⟨0, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [freqWeight]
    · simp [freqLength]
    · intro j hj; simp; omega
    · simp; omega⟩

theorem gordonB_zero_zero (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) : B k i 0 0 = 1 := by
  have h : Fintype.card (GordonFreq k i 0 0) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨gordonFreq_zero k i hk hi, ?_⟩
    intro y
    apply Subtype.ext
    exact eq_zero_of_freqWeight_eq_zero y.2.1 y.2.2.1
  simp [B, h]

theorem gordonB_zero_of_n_ne_zero (k i n : ℕ) (hn : n ≠ 0) : B k i 0 n = 0 := by
  haveI : IsEmpty (GordonFreq k i 0 n) := ⟨fun f => by
    have hf : f.1 = 0 := eq_zero_of_freqLength_eq_zero f.2.2.2.1
    have hw : freqWeight f.1 = n := f.2.2.1
    rw [hf] at hw
    simp [freqWeight] at hw
    exact hn hw.symm⟩
  have h : Fintype.card (GordonFreq k i 0 n) = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
  simp [B, h]

theorem gordonB_zero_of_m_ne_zero (k i m : ℕ) (hm : m ≠ 0) : B k i m 0 = 0 := by
  haveI : IsEmpty (GordonFreq k i m 0) := ⟨fun f => by
    have hf : f.1 = 0 := eq_zero_of_freqWeight_eq_zero f.2.1 f.2.2.1
    have hl : freqLength f.1 = m := f.2.2.2.1
    rw [hf] at hl
    simp [freqLength] at hl
    exact hm hl.symm⟩
  have h : Fintype.card (GordonFreq k i m 0) = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
  simp [B, h]

theorem gordonB_zero_i (k m n : ℕ) : B k 0 m n = 0 := by
  haveI : IsEmpty (GordonFreq k 0 m n) := ⟨fun f => by
    have := f.2.2.2.2.2
    omega⟩
  have h : Fintype.card (GordonFreq k 0 m n) = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
  simp [B, h]

/-! ### The shift bijection -/

theorem mapDomain_pred_zero (f : ℕ →₀ ℕ) :
    f.mapDomain (fun j => j - 1) 0 = f 0 + f 1 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg] <;> omega
  | single a b =>
    simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
    split_ifs <;> omega

theorem mapDomain_pred_succ (f : ℕ →₀ ℕ) (j : ℕ) :
    f.mapDomain (fun j => j - 1) (j+1) = f (j+2) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg] <;> omega
  | single a b =>
    simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
    split_ifs <;> omega

theorem mapDomain_succ_zero (g : ℕ →₀ ℕ) :
    g.mapDomain (fun j => j + 1) 0 = 0 := by
  simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply]
  change (∑ a ∈ g.support, (if a + 1 = 0 then g a else 0)) = 0
  apply Finset.sum_eq_zero
  intro a ha
  simp

theorem mapDomain_succ_apply (g : ℕ →₀ ℕ) (j : ℕ) :
    g.mapDomain (fun j => j + 1) (j+1) = g j := by
  exact Finsupp.mapDomain_apply (fun a b h => by omega) g j

/-- The shift `g_0 = 0`, `g_j = f_{j+1}` for `j ≥ 1`. -/
def shiftFreq (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  f.mapDomain (fun j => j - 1) - Finsupp.single 0 (f 1)

/-- The inverse shift: `f_0 = 0`, `f_1 = i-1`, `f_{j+1} = g_j` for `j ≥ 1`. -/
def unshiftFreq (i : ℕ) (g : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  g.mapDomain (fun j => j + 1) + Finsupp.single 1 (i - 1)

@[simp] theorem shiftFreq_zero (f : ℕ →₀ ℕ) (h0 : f 0 = 0) : shiftFreq f 0 = 0 := by
  simp [shiftFreq, mapDomain_pred_zero, h0]

@[simp] theorem shiftFreq_succ (f : ℕ →₀ ℕ) (j : ℕ) : shiftFreq f (j+1) = f (j+2) := by
  simp [shiftFreq, mapDomain_pred_succ]

@[simp] theorem unshiftFreq_zero (g : ℕ →₀ ℕ) : unshiftFreq i g 0 = 0 := by
  simp [unshiftFreq, mapDomain_succ_zero]

@[simp] theorem unshiftFreq_one (g : ℕ →₀ ℕ) : unshiftFreq i g 1 = g 0 + (i - 1) := by
  simp [unshiftFreq, mapDomain_succ_apply]

@[simp] theorem unshiftFreq_add_two (g : ℕ →₀ ℕ) (j : ℕ) :
    unshiftFreq i g (j+2) = g (j+1) := by
  simp [unshiftFreq, mapDomain_succ_apply]

theorem unshiftFreq_shiftFreq (i : ℕ) (f : ℕ →₀ ℕ) (h0 : f 0 = 0) (h1 : f 1 = i - 1) :
    unshiftFreq i (shiftFreq f) = f := by
  apply Finsupp.ext
  intro j
  cases j with
  | zero => simp [h0]
  | succ j =>
    cases j with
    | zero => simp [h0, h1]
    | succ j => simp

theorem shiftFreq_unshiftFreq (i : ℕ) (g : ℕ →₀ ℕ) (h0 : g 0 = 0) :
    shiftFreq (unshiftFreq i g) = g := by
  apply Finsupp.ext
  intro j
  cases j with
  | zero => simp [h0]
  | succ j => simp

theorem shiftFreq_add_single (f : ℕ →₀ ℕ) :
    shiftFreq f + Finsupp.single 0 (f 1) = f.mapDomain (fun j => j - 1) := by
  apply Finsupp.ext
  intro j
  cases j with
  | zero =>
    simp only [shiftFreq, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_same, mapDomain_pred_zero] <;> omega
  | succ j =>
    have hne : (0 : ℕ) ≠ j + 1 := by omega
    simp only [Finsupp.add_apply, shiftFreq_succ, mapDomain_pred_succ,
      Finsupp.single_apply, hne, if_false, add_zero]

/-! ### Weight and length of the shift -/

/-- The weight as an integer, for algebraic manipulations. -/
def freqWeightZ (f : ℕ →₀ ℕ) : ℤ := f.sum (fun j v => (j : ℤ) * v)

/-- The length as an integer. -/
def freqLengthZ (f : ℕ →₀ ℕ) : ℤ := f.sum (fun _ v => (v : ℤ))

theorem freqWeightZ_eq (f : ℕ →₀ ℕ) : freqWeightZ f = (freqWeight f : ℤ) := by
  simp only [freqWeightZ, freqWeight, Finsupp.sum]
  push_cast
  rfl

theorem freqLengthZ_eq (f : ℕ →₀ ℕ) : freqLengthZ f = (freqLength f : ℤ) := by
  simp only [freqLengthZ, freqLength, Finsupp.sum]
  push_cast
  rfl

theorem freqWeightZ_shift (f : ℕ →₀ ℕ) (h0 : f 0 = 0) :
    freqWeightZ (shiftFreq f) = freqWeightZ f - freqLengthZ f := by
  have hdec : (shiftFreq f + Finsupp.single 0 (f 1)).sum
        (fun (j : ℕ) (v : ℕ) => (j : ℤ) * v)
      = (f.mapDomain (fun j => j - 1)).sum (fun (j : ℕ) (v : ℕ) => (j : ℤ) * v) := by
    rw [shiftFreq_add_single]
  rw [Finsupp.sum_add_index' (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v)
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add]),
      Finsupp.sum_mapDomain_index (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v)
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add]),
      Finsupp.sum_single_index (a := 0) (b := f 1)
        (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v) (by simp)] at hdec
  have hcongr : (f.sum fun a m => ((a - 1 : ℕ) : ℤ) * (m : ℤ))
      = f.sum (fun a m => (a : ℤ) * m - (m : ℤ)) := by
    apply Finsupp.sum_congr
    intro a ha
    have ha0 : a ≠ 0 := by
      intro h; subst h; exact (Finsupp.mem_support_iff.mp ha) h0
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    show ((a - 1 : ℕ) : ℤ) * (f a : ℤ) = (a : ℤ) * (f a) - (f a : ℤ)
    rw [Nat.cast_sub ha1]
    ring
  rw [hcongr, Finsupp.sum_sub] at hdec
  push_cast at hdec
  simp only [freqWeightZ, freqLengthZ]
  linarith

theorem freqLengthZ_shift (f : ℕ →₀ ℕ) :
    freqLengthZ (shiftFreq f) = freqLengthZ f - (f 1 : ℤ) := by
  have hdec : (shiftFreq f + Finsupp.single 0 (f 1)).sum (fun (_ : ℕ) (v : ℕ) => (v : ℤ))
      = (f.mapDomain (fun j => j - 1)).sum (fun (_ : ℕ) (v : ℕ) => (v : ℤ)) := by
    rw [shiftFreq_add_single]
  rw [Finsupp.sum_add_index' (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ))
        (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_mapDomain_index (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ))
        (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_single_index (a := 0) (b := f 1)
        (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ)) (by simp)] at hdec
  simp only [freqLengthZ]
  linarith

theorem freqWeightZ_unshift (i : ℕ) (g : ℕ →₀ ℕ) :
    freqWeightZ (unshiftFreq i g) = freqWeightZ g + freqLengthZ g + (i - 1 : ℕ) := by
  simp only [unshiftFreq, freqWeightZ, freqLengthZ]
  rw [Finsupp.sum_add_index' (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v)
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add]),
      Finsupp.sum_mapDomain_index (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v)
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add]),
      Finsupp.sum_single_index (a := 1) (b := i - 1)
        (h := fun (j : ℕ) (v : ℕ) => (j : ℤ) * v) (by simp)]
  have hcongr : (g.sum fun a m => ((a + 1 : ℕ) : ℤ) * (m : ℤ))
      = g.sum (fun a m => (a : ℤ) * m + (m : ℤ)) := by
    apply Finsupp.sum_congr
    intro a _
    push_cast
    ring
  rw [hcongr, Finsupp.sum_add]
  simp

theorem freqLengthZ_unshift (i : ℕ) (g : ℕ →₀ ℕ) :
    freqLengthZ (unshiftFreq i g) = freqLengthZ g + (i - 1 : ℕ) := by
  simp only [unshiftFreq, freqLengthZ]
  rw [Finsupp.sum_add_index' (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ))
        (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_mapDomain_index (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ))
        (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_single_index (a := 1) (b := i - 1)
        (h := fun (_ : ℕ) (v : ℕ) => (v : ℤ)) (by simp)]

/-! ### The exact-ones shift equivalence -/

/-- The bijection between frequency vectors with exactly `i-1` ones and the shifted
frequency vectors. -/
def exactOnesShiftEquiv (k i m n : ℕ) (hi : 1 ≤ i) (hik : i ≤ k)
    (him : i - 1 ≤ m) (hmn : m ≤ n) :
    {f : GordonFreq k i m n // f.1 1 = i - 1} ≃
      GordonFreq k (k-i+1) (m+1-i) (n-m) where
  toFun f := by
    have h0 : f.1.1 0 = 0 := f.1.2.1
    have hw : freqWeight f.1.1 = n := f.1.2.2.1
    have hl : freqLength f.1.1 = m := f.1.2.2.2.1
    have hadj : ∀ j, 1 ≤ j → f.1.1 j + f.1.1 (j+1) < k := f.1.2.2.2.2.1
    have hf1 : f.1.1 1 = i - 1 := f.2
    refine ⟨shiftFreq f.1.1, shiftFreq_zero f.1.1 h0, ?_, ?_, ?_, ?_⟩
    · have hz := freqWeightZ_shift f.1.1 h0
      simp only [freqWeightZ_eq, freqLengthZ_eq] at hz
      omega
    · have hz := freqLengthZ_shift f.1.1
      simp only [freqLengthZ_eq] at hz
      omega
    · intro j hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e1 : shiftFreq f.1.1 (j + 1) = f.1.1 (j + 2) := shiftFreq_succ f.1.1 j
      have e2 : shiftFreq f.1.1 (j + 1 + 1) = f.1.1 (j + 2 + 1) :=
        shiftFreq_succ f.1.1 (j + 1)
      have h := hadj (j + 2) (by omega)
      omega
    · have e : shiftFreq f.1.1 1 = f.1.1 2 := shiftFreq_succ f.1.1 0
      have h : f.1.1 1 + f.1.1 2 < k := hadj 1 le_rfl
      omega
  invFun g := by
    have h0 : g.1 0 = 0 := g.2.1
    have hw : freqWeight g.1 = n - m := g.2.2.1
    have hl : freqLength g.1 = m + 1 - i := g.2.2.2.1
    have hadj : ∀ j, 1 ≤ j → g.1 j + g.1 (j+1) < k := g.2.2.2.2.1
    have hg1 : g.1 1 < k - i + 1 := g.2.2.2.2.2
    have e1 : unshiftFreq i g.1 1 = g.1 0 + (i - 1) := unshiftFreq_one g.1
    refine ⟨⟨unshiftFreq i g.1, unshiftFreq_zero g.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have hz := freqWeightZ_unshift i g.1
      simp only [freqWeightZ_eq, freqLengthZ_eq] at hz
      omega
    · have hz := freqLengthZ_unshift i g.1
      simp only [freqLengthZ_eq] at hz
      omega
    · intro j hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with rfl | _
      · have e1' : unshiftFreq i g.1 (0 + 1) = g.1 0 + (i - 1) := e1
        have e2 : unshiftFreq i g.1 (0 + 1 + 1) = g.1 1 := unshiftFreq_add_two g.1 0
        omega
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have e2 : unshiftFreq i g.1 (j + 1 + 1) = g.1 (j + 1) :=
          unshiftFreq_add_two g.1 j
        have e3 : unshiftFreq i g.1 (j + 1 + 1 + 1) = g.1 (j + 1 + 1) :=
          unshiftFreq_add_two g.1 (j + 1)
        have h := hadj (j + 1) (by omega)
        omega
    · omega
    · show unshiftFreq i g.1 1 = i - 1
      omega
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    exact unshiftFreq_shiftFreq i f.1.1 f.1.2.1 f.2
  right_inv g := by
    apply Subtype.ext
    exact shiftFreq_unshiftFreq i g.1 g.2.1

/-! ### Lemma 20: the recurrence -/

/-- The equivalence between `GordonFreq k i m n` with `f 1 < i-1` and `GordonFreq k (i-1) m n`. -/
def gordonFreq_ltEquiv (k i m n : ℕ) :
    {f : GordonFreq k i m n // f.1 1 < i-1} ≃ GordonFreq k (i-1) m n where
  toFun f := ⟨f.1.1, f.1.2.1, f.1.2.2.1, f.1.2.2.2.1, f.1.2.2.2.2.1, f.2⟩
  invFun g := ⟨⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, by
      have := g.2.2.2.2.2
      omega⟩, g.2.2.2.2.2⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv g := by
    apply Subtype.ext
    rfl

/-- The split equivalence for `GordonFreq k i m n`. -/
def gordonFreq_splitEquiv (k i m n : ℕ) (hi : 1 ≤ i) :
    GordonFreq k i m n ≃
      {f : GordonFreq k i m n // f.1 1 < i-1} ⊕ {f : GordonFreq k i m n // f.1 1 = i-1} where
  toFun f := if h : f.1 1 < i-1 then Sum.inl ⟨f, h⟩ else Sum.inr ⟨f, by
    have hle : f.1 1 ≤ i-1 := by
      have := f.2.2.2.2.2
      omega
    omega⟩
  invFun s := match s with
    | Sum.inl f => f.1
    | Sum.inr f => f.1
  left_inv f := by
    by_cases h : f.1 1 < i-1
    · simp [h]
    · simp [h]
  right_inv s := by
    rcases s with f | f
    · have h : f.1.1 1 < i-1 := f.2
      simp [h]
    · have h : ¬ f.1.1 1 < i-1 := by
        have hle : f.1.1 1 ≤ i-1 := by
          have := f.1.2.2.2.2.2
          omega
        omega
      simp [h]

theorem gordonFreq_card_split (k i m n : ℕ) (hi : 1 ≤ i) (hik : i ≤ k)
    (him : i - 1 ≤ m) (hmn : m ≤ n) :
    Fintype.card (GordonFreq k i m n) =
      Fintype.card (GordonFreq k (i-1) m n) + Fintype.card (GordonFreq k (k-i+1) (m+1-i) (n-m)) := by
  have hsplit : Fintype.card (GordonFreq k i m n) =
      Fintype.card {f : GordonFreq k i m n // f.1 1 < i-1} +
      Fintype.card {f : GordonFreq k i m n // f.1 1 = i-1} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (gordonFreq_splitEquiv k i m n hi)
  have hleft : Fintype.card {f : GordonFreq k i m n // f.1 1 < i-1} =
      Fintype.card (GordonFreq k (i-1) m n) :=
    Fintype.card_congr (gordonFreq_ltEquiv k i m n)
  have hright : Fintype.card {f : GordonFreq k i m n // f.1 1 = i-1} =
      Fintype.card (GordonFreq k (k-i+1) (m+1-i) (n-m)) :=
    Fintype.card_congr (exactOnesShiftEquiv k i m n hi hik him hmn)
  rw [hsplit, hleft, hright]

/-- The length is at most the weight. -/
theorem freqLength_le_freqWeight (f : ℕ →₀ ℕ) (h0 : f 0 = 0) :
    freqLength f ≤ freqWeight f := by
  rw [freqLength, freqWeight]
  apply Finset.sum_le_sum
  intro j hj
  have hjpos : 0 < j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    exact (Finsupp.mem_support_iff.mp hj) h0
  have hfj : 0 < f j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  nlinarith

/-- When `m < i-1`, the two frequency types have the same cardinality. -/
def gordonFreq_eqEquiv (k i m n : ℕ) (hi : 1 ≤ i) (h : m < i - 1) :
    GordonFreq k i m n ≃ GordonFreq k (i-1) m n where
  toFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, by
    have hle : f.1 1 ≤ m := by
      by_cases hmem : 1 ∈ f.1.support
      · have := le_freqLength_of_mem hmem
        rw [f.2.2.2.1] at this
        exact this
      · rw [Finsupp.notMem_support_iff.mp hmem]; omega
    have := f.2.2.2.2.2
    omega⟩
  invFun g := ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, by
    have := g.2.2.2.2.2
    omega⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv g := by apply Subtype.ext; rfl

theorem gordonFreq_card_eq_of_lt (k i m n : ℕ) (hi : 1 ≤ i) (h : m < i - 1) :
    Fintype.card (GordonFreq k i m n) = Fintype.card (GordonFreq k (i-1) m n) :=
  Fintype.card_congr (gordonFreq_eqEquiv k i m n hi h)

/-- `GordonFreq k i m n` is empty when `n < m`. -/
theorem gordonFreq_isEmpty_of_lt (k i m n : ℕ) (h : n < m) : IsEmpty (GordonFreq k i m n) :=
  ⟨fun f => by
    have hle := freqLength_le_freqWeight f.1 f.2.1
    rw [f.2.2.2.1, f.2.2.1] at hle
    omega⟩

/-- The recurrence for `B`, over integer arguments. -/
theorem gordonB_recurrence (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (m n : ℤ) :
    B k i m n = B k (i-1) m n + B k (k-i+1) (m - (i:ℤ) + 1) (n - m) := by
  by_cases hm : m < 0
  · have h1 : B k i m n = 0 := by simp [B, hm]
    have h2 : B k (i-1) m n = 0 := by simp [B, hm]
    have h3 : B k (k-i+1) (m - (i:ℤ) + 1) (n - m) = 0 := by
      have : m - (i:ℤ) + 1 < 0 := by omega
      simp [B, this]
    rw [h1, h2, h3]; simp
  · by_cases hn : n < 0
    · have h1 : B k i m n = 0 := by simp [B, hm, hn]
      have h2 : B k (i-1) m n = 0 := by simp [B, hm, hn]
      have h3 : B k (k-i+1) (m - (i:ℤ) + 1) (n - m) = 0 := by
        have : n - m < 0 := by omega
        simp [B, this]
      rw [h1, h2, h3]; simp
    · have hm0 : 0 ≤ m := le_of_not_gt hm
      have hn0 : 0 ≤ n := le_of_not_gt hn
      by_cases hnm : n < m
      · have h1 : B k i m n = 0 := by
          haveI : IsEmpty (GordonFreq k i m.toNat n.toNat) :=
            gordonFreq_isEmpty_of_lt k i m.toNat n.toNat (by omega)
          have h : Fintype.card (GordonFreq k i m.toNat n.toNat) = 0 :=
            Fintype.card_eq_zero_iff.mpr inferInstance
          simp [B, hm, hn, h]
        have h2 : B k (i-1) m n = 0 := by
          haveI : IsEmpty (GordonFreq k (i-1) m.toNat n.toNat) :=
            gordonFreq_isEmpty_of_lt k (i-1) m.toNat n.toNat (by omega)
          have h : Fintype.card (GordonFreq k (i-1) m.toNat n.toNat) = 0 :=
            Fintype.card_eq_zero_iff.mpr inferInstance
          simp [B, hm, hn, h]
        have h3 : B k (k-i+1) (m - (i:ℤ) + 1) (n - m) = 0 := by
          have : n - m < 0 := by omega
          simp [B, this]
        rw [h1, h2, h3]; simp
      · have hmn : m ≤ n := le_of_not_gt hnm
        have hmn' : m.toNat ≤ n.toNat := by omega
        by_cases him : i - 1 ≤ m.toNat
        · have hcard := gordonFreq_card_split k i m.toNat n.toNat hi hik him hmn'
          have h1 : B k i m n = (Fintype.card (GordonFreq k i m.toNat n.toNat) : ℤ) := by
            simp [B, hm, hn]
          have h2 : B k (i-1) m n = (Fintype.card (GordonFreq k (i-1) m.toNat n.toNat) : ℤ) := by
            simp [B, hm, hn]
          have h3 : B k (k-i+1) (m - (i:ℤ) + 1) (n - m) =
              (Fintype.card (GordonFreq k (k-i+1) (m.toNat+1-i) (n.toNat - m.toNat)) : ℤ) := by
            have hmi : ¬ (m - (i:ℤ) + 1 < 0) := by omega
            have hnm0 : ¬ (n - m < 0) := by omega
            have hmi' : (m - (i:ℤ) + 1).toNat = m.toNat + 1 - i := by
              have hm' : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm0).symm
              rw [hm']; omega
            have hnm' : (n - m).toNat = n.toNat - m.toNat := by
              have hm' : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm0).symm
              have hn' : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn0).symm
              rw [hm', hn']; omega
            simp only [B, dif_neg hmi, dif_neg hnm0]
            rw [hmi', hnm']
          rw [h1, h2, h3]
          have hcard' : (Fintype.card (GordonFreq k i m.toNat n.toNat) : ℤ) =
              (Fintype.card (GordonFreq k (i-1) m.toNat n.toNat) : ℤ) +
              (Fintype.card (GordonFreq k (k-i+1) (m.toNat+1-i) (n.toNat - m.toNat)) : ℤ) := by
            exact_mod_cast hcard
          rw [hcard']
        · have hmlt : m.toNat < i - 1 := by omega
          have hcard := gordonFreq_card_eq_of_lt k i m.toNat n.toNat hi hmlt
          have h1 : B k i m n = (Fintype.card (GordonFreq k i m.toNat n.toNat) : ℤ) := by
            simp [B, hm, hn]
          have h2 : B k (i-1) m n = (Fintype.card (GordonFreq k (i-1) m.toNat n.toNat) : ℤ) := by
            simp [B, hm, hn]
          have h3 : B k (k-i+1) (m - (i:ℤ) + 1) (n - m) = 0 := by
            have : m - (i:ℤ) + 1 < 0 := by omega
            simp [B, this]
          rw [h1, h2, h3]
          have hcard' : (Fintype.card (GordonFreq k i m.toNat n.toNat) : ℤ) =
              (Fintype.card (GordonFreq k (i-1) m.toNat n.toNat) : ℤ) := by
            exact_mod_cast hcard
          rw [hcard']
          ring

/-! ### Lemma 21: uniqueness -/

/-- The uniqueness of the solution of the recurrence and boundary conditions. -/
theorem gordonRecurrence_unique (k : ℕ) (C D : ℕ → ℤ → ℤ → ℤ)
    (hC0 : ∀ m n, C 0 m n = 0) (hD0 : ∀ m n, D 0 m n = 0)
    (hCneg : ∀ i m n, m < 0 ∨ n < 0 → C i m n = 0)
    (hDneg : ∀ i m n, m < 0 ∨ n < 0 → D i m n = 0)
    (hC0n : ∀ i n, n ≠ 0 → C i 0 n = 0)
    (hD0n : ∀ i n, n ≠ 0 → D i 0 n = 0)
    (hCm0 : ∀ i m, m ≠ 0 → C i m 0 = 0)
    (hDm0 : ∀ i m, m ≠ 0 → D i m 0 = 0)
    (hC00 : ∀ i, 1 ≤ i → i ≤ k → C i 0 0 = 1)
    (hD00 : ∀ i, 1 ≤ i → i ≤ k → D i 0 0 = 1)
    (hCrec : ∀ i m n, 1 ≤ i → i ≤ k →
      C i m n = C (i-1) m n + C (k-i+1) (m - (i:ℤ) + 1) (n - m))
    (hDrec : ∀ i m n, 1 ≤ i → i ≤ k →
      D i m n = D (i-1) m n + D (k-i+1) (m - (i:ℤ) + 1) (n - m)) :
    ∀ i m n, i ≤ k → C i m n = D i m n := by
  have hmain : ∀ N : ℕ, ∀ i, i ≤ k → ∀ m, C i m (N:ℤ) = D i m (N:ℤ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih_i =>
        intro hik m
        by_cases hm : m < 0
        · rw [hCneg i m (N:ℤ) (Or.inl hm), hDneg i m (N:ℤ) (Or.inl hm)]
        · by_cases hm0 : m = 0
          · subst hm0
            by_cases hN0 : N = 0
            · subst hN0
              by_cases hi0 : i = 0
              · subst hi0; rw [hC0, hD0]
              · have hi1 : 1 ≤ i := by omega
                show C i 0 0 = D i 0 0
                rw [hC00 i hi1 hik, hD00 i hi1 hik]
            · have hNpos : (N:ℤ) ≠ 0 := by exact_mod_cast hN0
              rw [hC0n i (N:ℤ) hNpos, hD0n i (N:ℤ) hNpos]
          · have hmpos : 0 < m := by omega
            by_cases hi0 : i = 0
            · subst hi0; rw [hC0, hD0]
            · have hi1 : 1 ≤ i := by omega
              obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              rw [hCrec (i'+1) m (N:ℤ) (by omega) hik,
                hDrec (i'+1) m (N:ℤ) (by omega) hik]
              have h1 : C (i' + 1 - 1) m (N:ℤ) = D (i' + 1 - 1) m (N:ℤ) := by
                simpa using ih_i i' (by omega) (by omega) m
              have h2 : C (k - (i'+1) + 1) (m - ((i'+1:ℕ):ℤ) + 1) ((N:ℤ) - m) =
                  D (k - (i'+1) + 1) (m - ((i'+1:ℕ):ℤ) + 1) ((N:ℤ) - m) := by
                by_cases hnm : (N:ℤ) - m < 0
                · rw [hCneg _ _ _ (Or.inr hnm), hDneg _ _ _ (Or.inr hnm)]
                · have hnm0 : 0 ≤ (N:ℤ) - m := le_of_not_gt hnm
                  have hlt : ((N:ℤ) - m).toNat < N := by omega
                  have := ih ((N:ℤ) - m).toNat hlt (k - (i'+1) + 1) (by omega)
                    (m - ((i'+1:ℕ):ℤ) + 1)
                  rwa [Int.toNat_of_nonneg hnm0] at this
              rw [h1, h2]
  intro i m n hik
  by_cases hn : n < 0
  · rw [hCneg i m n (Or.inr hn), hDneg i m n (Or.inr hn)]
  · have hn0 : 0 ≤ n := le_of_not_gt hn
    have := hmain n.toNat i hik m
    rwa [Int.toNat_of_nonneg hn0] at this

/-! ### Lemma 22: `B` is a solution -/

/-- The array `B` satisfies the boundary conditions and the recurrence. -/
theorem gordonB_is_solution (k : ℕ) :
    (∀ m n, B k 0 m n = 0) ∧
    (∀ i m n, m < 0 ∨ n < 0 → B k i m n = 0) ∧
    (∀ i n, n ≠ 0 → B k i 0 n = 0) ∧
    (∀ i m, m ≠ 0 → B k i m 0 = 0) ∧
    (∀ i, 1 ≤ i → i ≤ k → B k i 0 0 = 1) ∧
    (∀ i m n, 1 ≤ i → i ≤ k →
      B k i m n = B k (i-1) m n + B k (k-i+1) (m - (i:ℤ) + 1) (n - m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    by_cases hm : m < 0
    · simp [B, hm]
    · by_cases hn : n < 0
      · simp [B, hm, hn]
      · have hm0 : 0 ≤ m := le_of_not_gt hm
        have hn0 : 0 ≤ n := le_of_not_gt hn
        have h := gordonB_zero_i k m.toNat n.toNat
        rwa [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hn0] at h
  · intro i m n h
    rcases h with hm | hn
    · simp [B, hm]
    · simp [B, hn]
  · intro i n hn
    by_cases hn' : n < 0
    · simp [B, hn']
    · have hn0 : 0 ≤ n := le_of_not_gt hn'
      have h := gordonB_zero_of_n_ne_zero k i n.toNat (by omega)
      simpa [Int.toNat_of_nonneg hn0] using h
  · intro i m hm
    by_cases hm' : m < 0
    · simp [B, hm']
    · have hm0 : 0 ≤ m := le_of_not_gt hm'
      have h := gordonB_zero_of_m_ne_zero k i m.toNat (by omega)
      simpa [Int.toNat_of_nonneg hm0] using h
  · intro i hi hik
    have h := gordonB_zero_zero k i (by omega) hi
    simpa using h
  · intro i m n hi hik; exact gordonB_recurrence k i hi hik m n

end
end RamanujanLostNotebook.PartI


