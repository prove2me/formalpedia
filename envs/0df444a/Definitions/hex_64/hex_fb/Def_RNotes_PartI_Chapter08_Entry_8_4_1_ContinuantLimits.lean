-- Prove2me | Definitions.hex_64.hex_fb.Def_RNotes_PartI_Chapter08_Entry_8_4_1_ContinuantLimits
-- name    : RNotes_PartI_Chapter08_Entry_8_4_1_ContinuantLimits
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:27:03.860925+00:00
-- url     : https://prove2.me/theorems/64fb35dd-6a9e-5f1b-a9ad-c79c380bc883
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_4_1_ContinuantLimits
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 107 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits of the rnote repository at 10f18208.

import Definitions.hex_22.hex_0f.Def_RNotes_PartI_Chapter08_Entry_8_4_1_Part01
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.4.1 part 01: the product limits of the base continuants (inputs hA, hB)

Targets (consumed by `Entry_8_4_1_Part01Bridge.part01_of_cont_limits` / `part02_of_cont_limits`):

    Tendsto (contA q) atTop (𝓝 (1 / qPochInf q (q ^ 3)))        -- (5.1)
    Tendsto (contB q) atTop (𝓝 (1 / qPochInf (q ^ 2) (q ^ 3)))  -- (5.2)

Route: chatgpt-answers/Q8455-172904a7.md (Bowman–McLaughlin–Wyshinski finite formula, pair-reindexed n = j + k).
Coordinator checks (mpmath, 40 digits, 2 values of q, m ≤ 11): contA q m = bmwA q m and contB q m = bmwA q m + bmwD q m,
max error 1.3e-40; the limits themselves hold to 5e-21 at m = 700.
Status: kernels, base cases and the uniqueness step are proved; the two finite recurrences (Q8455 §2) and the analytic
half (Q8455 §3–10) are open. Coordinator sprint, 2026-09-28.
-/

namespace RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits

open Filter Topology
open scoped BigOperators
open RNotes.PartI.Chapter08.Entry_8_4_1 RNotes.PartI.Chapter08.Entry_8_4_1_Omega
open RNotes.PartI.Chapter08.Entry_8_4_1_Part01

/-- Standard triangular number. -/
def T (n : ℕ) : ℕ := n * (n + 1) / 2

noncomputable def aRoot : ℂ := -omega
noncomputable def bRoot : ℂ := -omega ^ 2

abbrev G (q : ℂ) (N k : ℕ) : ℂ := RNotes.Upstream.gaussianBinomial q N k

/-- Pair kernel of `A_m` (Q8455 §1). -/
noncomputable def Acut (q : ℂ) (m : ℕ) (p : ℕ × ℕ) : ℂ :=
  if p.1 + p.2 ≤ m then
    q ^ T (p.1 + p.2) * aRoot ^ p.1 * bRoot ^ p.2 * G q (m - p.2) p.1 * G q (m - p.1) p.2
  else 0

/-- Pair kernel of the correction `B_m - A_m` (Q8455 §1). -/
noncomputable def Dcut (q : ℂ) (m : ℕ) (p : ℕ × ℕ) : ℂ :=
  if 1 ≤ p.2 ∧ p.1 + p.2 ≤ m then
    omega * q ^ T (p.1 + p.2) * aRoot ^ p.1 * bRoot ^ p.2 * G q (m - p.2) p.1 * G q (m - 1 - p.1) (p.2 - 1)
  else 0

/-- Finite BMW numerator. -/
noncomputable def bmwA (q : ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), Acut q m p

noncomputable def bmwD (q : ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), Dcut q m p

noncomputable def bmwB (q : ℂ) (m : ℕ) : ℂ := bmwA q m + bmwD q m

lemma bmwA_zero (q : ℂ) : bmwA q 0 = 1 := by
  simp [bmwA, Acut, T]

lemma bmwA_one (q : ℂ) : bmwA q 1 = 1 + q := by
  simp [bmwA, Acut, T, Finset.sum_product, Finset.sum_range_succ, aRoot, bRoot]
  linear_combination (-q) * omega_squared_add_omega_add_one

lemma bmwD_zero (q : ℂ) : bmwD q 0 = 0 := by
  simp [bmwD, Dcut]

lemma bmwD_one (q : ℂ) : bmwD q 1 = -q := by
  simp [bmwD, Dcut, T, Finset.sum_product, Finset.sum_range_succ, bRoot]
  linear_combination q * omega_cubed

lemma bmwB_zero (q : ℂ) : bmwB q 0 = 1 := by
  simp [bmwB, bmwA_zero, bmwD_zero]

lemma bmwB_one (q : ℂ) : bmwB q 1 = 1 := by
  rw [bmwB, bmwA_one, bmwD_one]; ring

/-! ### The finite recurrences (chatgpt-answers/Q8486-3c95437b.md, adapted to Lean 4.28 by the coordinator) -/

namespace Q8486Finite

lemma aRoot_add_bRoot : aRoot + bRoot = 1 := by
  unfold aRoot bRoot
  linear_combination -omega_squared_add_omega_add_one

lemma aRoot_mul_bRoot : aRoot * bRoot = 1 := by
  unfold aRoot bRoot
  calc
    (-omega) * (-omega ^ 2) = omega ^ 3 := by ring
    _ = 1 := omega_cubed

lemma T_succ (n : ℕ) :
    T (n + 1) = T n + (n + 1) := by
  unfold T
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma T_pred_left (r j k : ℕ) (hj : 1 ≤ j) :
    T (r + j + k) =
      T (r + (j - 1) + k) + (r + j + k) := by
  calc
    T (r + j + k) =
        T ((r + (j - 1) + k) + 1) := by
          congr 1
          omega
    _ =
        T (r + (j - 1) + k) +
          ((r + (j - 1) + k) + 1) := T_succ _
    _ =
        T (r + (j - 1) + k) + (r + j + k) := by
          congr 1
          omega

lemma T_pred_right (r j k : ℕ) (hk : 1 ≤ k) :
    T (r + j + k) =
      T (r + j + (k - 1)) + (r + j + k) := by
  calc
    T (r + j + k) =
        T ((r + j + (k - 1)) + 1) := by
          congr 1
          omega
    _ =
        T (r + j + (k - 1)) +
          ((r + j + (k - 1)) + 1) := T_succ _
    _ =
        T (r + j + (k - 1)) + (r + j + k) := by
          congr 1
          omega

lemma T_pred_both (r j k : ℕ)
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    T (r + j + k) =
      T (r + (j - 1) + (k - 1)) +
        (r + j + k - 1) + (r + j + k) := by
  let u := r + (j - 1) + (k - 1)
  calc
    T (r + j + k) = T (u + 2) := by
      congr 1
      dsimp only [u]
      omega
    _ = T (u + 1) + (u + 2) := by
      rw [show u + 2 = (u + 1) + 1 by omega, T_succ]
    _ = (T u + (u + 1)) + (u + 2) := by
      rw [T_succ]
    _ =
        T (r + (j - 1) + (k - 1)) +
          (r + j + k - 1) + (r + j + k) := by
      dsimp only [u]
      omega

noncomputable def coreWeight
    (q c : ℂ) (r j k : ℕ) : ℂ :=
  c * q ^ T (r + j + k) *
    aRoot ^ j * bRoot ^ (r + k)

noncomputable def coreTerm
    (q c : ℂ) (r M j k : ℕ) : ℂ :=
  coreWeight q c r j k *
    G q (M - k) j *
    G q (M - j) k

noncomputable def squareSum
    (N : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range N,
    ∑ k ∈ Finset.range N, f j k

noncomputable def coreSum
    (q c : ℂ) (r M : ℕ) : ℂ :=
  squareSum (M + 1) (coreTerm q c r M)

lemma coreTerm_eq_zero_of_lt_add
    (q c : ℂ) (r M j k : ℕ)
    (h : M < j + k) :
    coreTerm q c r M j k = 0 := by
  unfold coreTerm
  by_cases hk : k ≤ M
  · have hG : G q (M - k) j = 0 :=
      RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)
    rw [hG]
    ring
  · have hG : G q (M - j) k = 0 :=
      RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)
    rw [hG]
    ring

lemma Acut_eq_coreTerm
    (q : ℂ) (M j k : ℕ) :
    Acut q M (j, k) = coreTerm q 1 0 M j k := by
  unfold Acut
  simp only [Prod.fst, Prod.snd]
  by_cases h : j + k ≤ M
  · rw [if_pos h]
    simp [coreTerm, coreWeight]
  · rw [if_neg h]
    exact
      (coreTerm_eq_zero_of_lt_add q 1 0 M j k
        (by omega)).symm

lemma bmwA_eq_coreSum
    (q : ℂ) (M : ℕ) :
    bmwA q M = coreSum q 1 0 M := by
  unfold bmwA
  rw [Finset.sum_product]
  unfold coreSum squareSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact Acut_eq_coreTerm q M j k

lemma Dcut_zero_snd
    (q : ℂ) (M j : ℕ) :
    Dcut q M (j, 0) = 0 := by
  simp [Dcut]

lemma Dcut_succ_eq_coreTerm
    (q : ℂ) (M j k : ℕ) :
    Dcut q (M + 1) (j, k + 1) =
      coreTerm q omega 1 M j k := by
  unfold Dcut
  simp only [Prod.fst, Prod.snd]
  by_cases h : j + k ≤ M
  · have hc :
        1 ≤ k + 1 ∧ j + (k + 1) ≤ M + 1 := by
      omega
    rw [if_pos hc]
    unfold coreTerm coreWeight
    rw [show M + 1 - (k + 1) = M - k by omega,
      show M + 1 - 1 - j = M - j by omega,
      show k + 1 - 1 = k by omega,
      show j + (k + 1) = 1 + j + k by omega,
      show 1 + k = k + 1 by omega]
  · have hc :
        ¬(1 ≤ k + 1 ∧ j + (k + 1) ≤ M + 1) := by
      omega
    rw [if_neg hc]
    exact
      (coreTerm_eq_zero_of_lt_add q omega 1 M j k
        (by omega)).symm

lemma bmwD_succ_eq_coreSum
    (q : ℂ) (M : ℕ) :
    bmwD q (M + 1) = coreSum q omega 1 M := by
  unfold bmwD
  rw [Finset.sum_product]
  change
    (∑ j ∈ Finset.range (M + 2),
      ∑ k ∈ Finset.range (M + 2),
        Dcut q (M + 1) (j, k)) =
      coreSum q omega 1 M
  rw [show M + 2 = (M + 1) + 1 by omega,
    Finset.sum_range_succ]
  have htop :
      (∑ k ∈ Finset.range (M + 2),
        Dcut q (M + 1) (M + 1, k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    unfold Dcut
    simp only [Prod.fst, Prod.snd]
    rw [if_neg]
    omega
  rw [htop, add_zero]
  unfold coreSum squareSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [show M + 2 = (M + 1) + 1 by omega,
    Finset.sum_range_succ']
  rw [Dcut_zero_snd, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  exact Dcut_succ_eq_coreTerm q M j k

lemma G_pascal_offset
    (q : ℂ) (x k : ℕ) :
    G q (x + k + 1) (k + 1) =
      G q (x + k) (k + 1) +
        q ^ x * G q (x + k) k := by
  have h :=
    RNotes.Upstream.gaussianBinomial_pascal_left q (x + k) k
  rw [Nat.add_sub_cancel] at h
  exact h

lemma coreWeight_shift_left
    (q c : ℂ) (r M j k : ℕ)
    (hj : 1 ≤ j) (hjk : j + k ≤ M + 2) :
    q ^ (M + 2 - j - k) * coreWeight q c r j k =
      q ^ (M + r + 2) * aRoot *
        coreWeight q c r (j - 1) k := by
  have hT := T_pred_left r j k hj
  have ha :
      aRoot ^ j = aRoot ^ (j - 1) * aRoot := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hqpow :
      q ^ (M + 2 - j - k) * q ^ (r + j + k) =
        q ^ (M + r + 2) := by
    rw [← pow_add]
    congr 1
    omega
  unfold coreWeight
  rw [hT, pow_add, ha]
  calc
    q ^ (M + 2 - j - k) *
        (c *
          (q ^ T (r + (j - 1) + k) * q ^ (r + j + k)) *
          (aRoot ^ (j - 1) * aRoot) *
          bRoot ^ (r + k))
        =
      c * q ^ T (r + (j - 1) + k) *
        (q ^ (M + 2 - j - k) * q ^ (r + j + k)) *
        aRoot ^ (j - 1) * aRoot *
        bRoot ^ (r + k) := by ring
    _ =
      q ^ (M + r + 2) * aRoot *
        (c * q ^ T (r + (j - 1) + k) *
          aRoot ^ (j - 1) * bRoot ^ (r + k)) := by
      rw [hqpow]
      ring

lemma coreWeight_shift_right
    (q c : ℂ) (r M j k : ℕ)
    (hk : 1 ≤ k) (hjk : j + k ≤ M + 2) :
    q ^ (M + 2 - j - k) * coreWeight q c r j k =
      q ^ (M + r + 2) * bRoot *
        coreWeight q c r j (k - 1) := by
  have hT := T_pred_right r j k hk
  have hb :
      bRoot ^ (r + k) =
        bRoot ^ (r + (k - 1)) * bRoot := by
    rw [show r + k = (r + (k - 1)) + 1 by omega,
      pow_succ]
  have hqpow :
      q ^ (M + 2 - j - k) * q ^ (r + j + k) =
        q ^ (M + r + 2) := by
    rw [← pow_add]
    congr 1
    omega
  unfold coreWeight
  rw [hT, pow_add, hb]
  calc
    q ^ (M + 2 - j - k) *
        (c *
          (q ^ T (r + j + (k - 1)) * q ^ (r + j + k)) *
          aRoot ^ j *
          (bRoot ^ (r + (k - 1)) * bRoot))
        =
      c * q ^ T (r + j + (k - 1)) *
        (q ^ (M + 2 - j - k) * q ^ (r + j + k)) *
        aRoot ^ j *
        bRoot ^ (r + (k - 1)) * bRoot := by ring
    _ =
      q ^ (M + r + 2) * bRoot *
        (c * q ^ T (r + j + (k - 1)) *
          aRoot ^ j * bRoot ^ (r + (k - 1))) := by
      rw [hqpow]
      ring

lemma coreWeight_shift_both
    (q c : ℂ) (r M j k : ℕ)
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j + k ≤ M + 2) :
    q ^ (2 * (M + 2 - j - k)) *
        coreWeight q c r j k =
      q ^ (2 * M + 2 * r + 3) *
        coreWeight q c r (j - 1) (k - 1) := by
  have hT := T_pred_both r j k hj hk
  have ha :
      aRoot ^ j = aRoot ^ (j - 1) * aRoot := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hb :
      bRoot ^ (r + k) =
        bRoot ^ (r + (k - 1)) * bRoot := by
    rw [show r + k = (r + (k - 1)) + 1 by omega,
      pow_succ]
  have hqpow :
      q ^ (2 * (M + 2 - j - k)) *
          q ^ (r + j + k - 1) *
          q ^ (r + j + k) =
        q ^ (2 * M + 2 * r + 3) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold coreWeight
  rw [hT, pow_add, pow_add, ha, hb]
  calc
    q ^ (2 * (M + 2 - j - k)) *
        (c *
          (q ^ T (r + (j - 1) + (k - 1)) *
              q ^ (r + j + k - 1) *
              q ^ (r + j + k)) *
          (aRoot ^ (j - 1) * aRoot) *
          (bRoot ^ (r + (k - 1)) * bRoot))
        =
      c * q ^ T (r + (j - 1) + (k - 1)) *
        (q ^ (2 * (M + 2 - j - k)) *
          q ^ (r + j + k - 1) *
          q ^ (r + j + k)) *
        aRoot ^ (j - 1) *
        bRoot ^ (r + (k - 1)) *
        (aRoot * bRoot) := by ring
    _ =
      q ^ (2 * M + 2 * r + 3) *
        (c * q ^ T (r + (j - 1) + (k - 1)) *
          aRoot ^ (j - 1) *
          bRoot ^ (r + (k - 1))) := by
      rw [hqpow, aRoot_mul_bRoot]
      ring

lemma coreTerm_shift_left
    (q c : ℂ) (r M j k : ℕ)
    (hj : 1 ≤ j) (hjk : j + k ≤ M + 2) :
    q ^ (M + r + 2) * aRoot *
        coreTerm q c r (M + 1) (j - 1) k =
      q ^ (M + 2 - j - k) *
        coreWeight q c r j k *
        G q (M + 1 - k) (j - 1) *
        G q (M + 2 - j) k := by
  have hw :=
    coreWeight_shift_left q c r M j k hj hjk
  have hi :
      M + 1 - (j - 1) = M + 2 - j := by
    omega
  unfold coreTerm
  rw [hi]
  calc
    q ^ (M + r + 2) * aRoot *
        (coreWeight q c r (j - 1) k *
          G q (M + 1 - k) (j - 1) *
          G q (M + 2 - j) k)
        =
      (q ^ (M + r + 2) * aRoot *
        coreWeight q c r (j - 1) k) *
          G q (M + 1 - k) (j - 1) *
          G q (M + 2 - j) k := by ring
    _ =
      (q ^ (M + 2 - j - k) *
        coreWeight q c r j k) *
          G q (M + 1 - k) (j - 1) *
          G q (M + 2 - j) k := by
      rw [← hw]
    _ = _ := by ring

lemma coreTerm_shift_right
    (q c : ℂ) (r M j k : ℕ)
    (hk : 1 ≤ k) (hjk : j + k ≤ M + 2) :
    q ^ (M + r + 2) * bRoot *
        coreTerm q c r (M + 1) j (k - 1) =
      q ^ (M + 2 - j - k) *
        coreWeight q c r j k *
        G q (M + 2 - k) j *
        G q (M + 1 - j) (k - 1) := by
  have hw :=
    coreWeight_shift_right q c r M j k hk hjk
  have hi :
      M + 1 - (k - 1) = M + 2 - k := by
    omega
  unfold coreTerm
  rw [hi]
  calc
    q ^ (M + r + 2) * bRoot *
        (coreWeight q c r j (k - 1) *
          G q (M + 2 - k) j *
          G q (M + 1 - j) (k - 1))
        =
      (q ^ (M + r + 2) * bRoot *
        coreWeight q c r j (k - 1)) *
          G q (M + 2 - k) j *
          G q (M + 1 - j) (k - 1) := by ring
    _ =
      (q ^ (M + 2 - j - k) *
        coreWeight q c r j k) *
          G q (M + 2 - k) j *
          G q (M + 1 - j) (k - 1) := by
      rw [← hw]
    _ = _ := by ring

lemma coreTerm_shift_both
    (q c : ℂ) (r M j k : ℕ)
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j + k ≤ M + 2) :
    q ^ (2 * M + 2 * r + 3) *
        coreTerm q c r M (j - 1) (k - 1) =
      q ^ (2 * (M + 2 - j - k)) *
        coreWeight q c r j k *
        G q (M + 1 - k) (j - 1) *
        G q (M + 1 - j) (k - 1) := by
  have hw :=
    coreWeight_shift_both q c r M j k hj hk hjk
  have hi1 :
      M - (k - 1) = M + 1 - k := by
    omega
  have hi2 :
      M - (j - 1) = M + 1 - j := by
    omega
  unfold coreTerm
  rw [hi1, hi2]
  calc
    q ^ (2 * M + 2 * r + 3) *
        (coreWeight q c r (j - 1) (k - 1) *
          G q (M + 1 - k) (j - 1) *
          G q (M + 1 - j) (k - 1))
        =
      (q ^ (2 * M + 2 * r + 3) *
        coreWeight q c r (j - 1) (k - 1)) *
          G q (M + 1 - k) (j - 1) *
          G q (M + 1 - j) (k - 1) := by ring
    _ =
      (q ^ (2 * (M + 2 - j - k)) *
        coreWeight q c r j k) *
          G q (M + 1 - k) (j - 1) *
          G q (M + 1 - j) (k - 1) := by
      rw [← hw]
    _ = _ := by ring

noncomputable def predJ
    (q c : ℂ) (r M : ℕ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | j + 1, k => coreTerm q c r (M + 1) j k

noncomputable def predK
    (q c : ℂ) (r M : ℕ) : ℕ → ℕ → ℂ
  | _, 0 => 0
  | j, k + 1 => coreTerm q c r (M + 1) j k

noncomputable def predBoth
    (q c : ℂ) (r M : ℕ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | _, 0 => 0
  | j + 1, k + 1 => coreTerm q c r M j k

set_option maxHeartbeats 1000000 in
lemma coreTerm_recurrence
    (q c : ℂ) (r M j k : ℕ) :
    coreTerm q c r (M + 2) j k =
      coreTerm q c r (M + 1) j k +
        q ^ (M + r + 2) * aRoot *
          predJ q c r M j k +
        q ^ (M + r + 2) * bRoot *
          predK q c r M j k -
        q ^ (2 * M + 2 * r + 3) *
          predBoth q c r M j k := by
  by_cases hs : j + k ≤ M + 2
  · cases j with
    | zero =>
        cases k with
        | zero =>
            simp [coreTerm, coreWeight, predJ, predK, predBoth]
        | succ k =>
            have hp0 :=
              G_pascal_offset q (M + 1 - k) k
            have hp :
                G q (M + 2) (k + 1) =
                  G q (M + 1) (k + 1) +
                    q ^ (M + 1 - k) * G q (M + 1) k := by
              have e1 : M + 1 - k + k = M + 1 := by omega
              rw [e1] at hp0
              exact hp0
            have hR :=
              coreTerm_shift_right
                q c r M 0 (k + 1) (by omega) hs
            simp only [predJ, predK, predBoth,
              zero_mul, add_zero, sub_zero]
            simp only [Nat.add_sub_cancel] at hR
            rw [hR]
            unfold coreTerm
            simp only [Nat.sub_zero, RNotesQseries.gaussianBinom_zero_right]
            rw [hp, show M + 2 - (k + 1) = M + 1 - k by omega]
            ring
    | succ j =>
        cases k with
        | zero =>
            have hp0 :=
              G_pascal_offset q (M + 1 - j) j
            have hp :
                G q (M + 2) (j + 1) =
                  G q (M + 1) (j + 1) +
                    q ^ (M + 1 - j) * G q (M + 1) j := by
              have e1 : M + 1 - j + j = M + 1 := by omega
              rw [e1] at hp0
              exact hp0
            have hL :=
              coreTerm_shift_left
                q c r M (j + 1) 0 (by omega) hs
            simp only [predJ, predK, predBoth,
              zero_mul, add_zero, sub_zero]
            simp only [Nat.add_sub_cancel] at hL
            rw [hL]
            unfold coreTerm
            simp only [Nat.sub_zero, RNotesQseries.gaussianBinom_zero_right]
            rw [hp, show M + 2 - (j + 1) = M + 1 - j by omega]
            ring
        | succ k =>
            set x := M - j - k with hx
            have hp10 := G_pascal_offset q x j
            have hp20 := G_pascal_offset q x k
            have hp1 :
                G q (M + 2 - (k + 1)) (j + 1) =
                  G q (M + 1 - (k + 1)) (j + 1) +
                    q ^ x *
                      G q (M + 1 - (k + 1)) j := by
              have e1 : M + 2 - (k + 1) = x + j + 1 := by omega
              have e2 : M + 1 - (k + 1) = x + j := by omega
              rw [e1, e2]
              exact hp10
            have hp2 :
                G q (M + 2 - (j + 1)) (k + 1) =
                  G q (M + 1 - (j + 1)) (k + 1) +
                    q ^ x *
                      G q (M + 1 - (j + 1)) k := by
              have e1 : M + 2 - (j + 1) = x + k + 1 := by omega
              have e2 : M + 1 - (j + 1) = x + k := by omega
              rw [e1, e2]
              exact hp20
            have hL :=
              coreTerm_shift_left
                q c r M (j + 1) (k + 1) (by omega) hs
            have hR :=
              coreTerm_shift_right
                q c r M (j + 1) (k + 1) (by omega) hs
            have hB :=
              coreTerm_shift_both
                q c r M (j + 1) (k + 1)
                (by omega) (by omega) hs
            simp only [predJ, predK, predBoth]
            simp only [Nat.add_sub_cancel] at hL hR hB
            rw [hL, hR, hB]
            unfold coreTerm
            rw [hp1, hp2, show M + 2 - (j + 1) - (k + 1) = x by omega]
            ring
  · have hcur :
        coreTerm q c r (M + 2) j k = 0 :=
      coreTerm_eq_zero_of_lt_add q c r (M + 2) j k
        (by omega)
    have hprev :
        coreTerm q c r (M + 1) j k = 0 :=
      coreTerm_eq_zero_of_lt_add q c r (M + 1) j k
        (by omega)
    rw [hcur, hprev]
    cases j with
    | zero =>
        cases k with
        | zero =>
            omega
        | succ k =>
            have hk0 :
                coreTerm q c r (M + 1) 0 k = 0 :=
              coreTerm_eq_zero_of_lt_add
                q c r (M + 1) 0 k (by omega)
            simp [predJ, predK, predBoth, hk0]
    | succ j =>
        cases k with
        | zero =>
            have hj0 :
                coreTerm q c r (M + 1) j 0 = 0 :=
              coreTerm_eq_zero_of_lt_add
                q c r (M + 1) j 0 (by omega)
            simp [predJ, predK, predBoth, hj0]
        | succ k =>
            have hj0 :
                coreTerm q c r (M + 1) j (k + 1) = 0 :=
              coreTerm_eq_zero_of_lt_add
                q c r (M + 1) j (k + 1) (by omega)
            have hk0 :
                coreTerm q c r (M + 1) (j + 1) k = 0 :=
              coreTerm_eq_zero_of_lt_add
                q c r (M + 1) (j + 1) k (by omega)
            have hboth :
                coreTerm q c r M j k = 0 :=
              coreTerm_eq_zero_of_lt_add
                q c r M j k (by omega)
            simp [predJ, predK, predBoth, hj0, hk0, hboth]

lemma coreInner_extend_one
    (q c : ℂ) (r M j : ℕ) :
    (∑ k ∈ Finset.range (M + 2),
        coreTerm q c r M j k) =
      ∑ k ∈ Finset.range (M + 1),
        coreTerm q c r M j k := by
  rw [show M + 2 = (M + 1) + 1 by omega,
    Finset.sum_range_succ]
  have hz :
      coreTerm q c r M j (M + 1) = 0 :=
    coreTerm_eq_zero_of_lt_add
      q c r M j (M + 1) (by omega)
  rw [hz, add_zero]

lemma coreSum_extend_one
    (q c : ℂ) (r M : ℕ) :
    squareSum (M + 2) (coreTerm q c r M) =
      coreSum q c r M := by
  unfold squareSum
  rw [show M + 2 = (M + 1) + 1 by omega,
    Finset.sum_range_succ]
  have htop :
      (∑ k ∈ Finset.range (M + 2),
        coreTerm q c r M (M + 1) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact coreTerm_eq_zero_of_lt_add
      q c r M (M + 1) k (by omega)
  rw [htop, add_zero]
  unfold coreSum squareSum
  apply Finset.sum_congr rfl
  intro j hj
  exact coreInner_extend_one q c r M j

lemma squareSum_core_prev
    (q c : ℂ) (r M : ℕ) :
    squareSum (M + 3)
        (coreTerm q c r (M + 1)) =
      coreSum q c r (M + 1) := by
  simpa [Nat.add_assoc] using
    coreSum_extend_one q c r (M + 1)

lemma squareSum_predJ
    (q c : ℂ) (r M : ℕ) :
    squareSum (M + 3) (predJ q c r M) =
      coreSum q c r (M + 1) := by
  unfold squareSum
  rw [show M + 3 = (M + 2) + 1 by omega,
    Finset.sum_range_succ']
  simp only [predJ, Finset.sum_const_zero, add_zero]
  unfold coreSum squareSum
  apply Finset.sum_congr rfl
  intro j hj
  simpa [Nat.add_assoc] using
    coreInner_extend_one q c r (M + 1) j

lemma squareSum_predK
    (q c : ℂ) (r M : ℕ) :
    squareSum (M + 3) (predK q c r M) =
      coreSum q c r (M + 1) := by
  have hinner (j : ℕ) :
      (∑ k ∈ Finset.range (M + 3),
        predK q c r M j k) =
      ∑ k ∈ Finset.range (M + 2),
        coreTerm q c r (M + 1) j k := by
    rw [show M + 3 = (M + 2) + 1 by omega,
      Finset.sum_range_succ']
    simp [predK]
  unfold squareSum
  simp_rw [hinner]
  rw [show M + 3 = (M + 2) + 1 by omega,
    Finset.sum_range_succ]
  have htop :
      (∑ k ∈ Finset.range (M + 2),
        coreTerm q c r (M + 1) (M + 2) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact coreTerm_eq_zero_of_lt_add
      q c r (M + 1) (M + 2) k (by omega)
  rw [htop, add_zero]
  rfl

lemma squareSum_predBoth
    (q c : ℂ) (r M : ℕ) :
    squareSum (M + 3) (predBoth q c r M) =
      coreSum q c r M := by
  have hinner (j : ℕ) :
      (∑ k ∈ Finset.range (M + 2 + 1),
        predBoth q c r M (j + 1) k) =
      ∑ k ∈ Finset.range (M + 2),
        coreTerm q c r M j k := by
    rw [Finset.sum_range_succ']
    simp [predBoth]
  unfold squareSum
  rw [show M + 3 = (M + 2) + 1 by omega,
    Finset.sum_range_succ']
  have h0 : (∑ k ∈ Finset.range (M + 2 + 1), predBoth q c r M 0 k) = 0 :=
    Finset.sum_eq_zero (fun k _ => rfl)
  rw [h0, add_zero]
  simp_rw [hinner]
  change
    squareSum (M + 2) (coreTerm q c r M) =
      coreSum q c r M
  exact coreSum_extend_one q c r M

lemma squareSum_congr_all
    (N : ℕ) (f g : ℕ → ℕ → ℂ)
    (h : ∀ j k, f j k = g j k) :
    squareSum N f = squareSum N g := by
  unfold squareSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact h j k

lemma squareSum_linear4
    (N : ℕ) (f g h u : ℕ → ℕ → ℂ)
    (A B C : ℂ) :
    squareSum N
        (fun j k =>
          f j k + A * g j k + B * h j k - C * u j k) =
      squareSum N f +
        A * squareSum N g +
        B * squareSum N h -
        C * squareSum N u := by
  unfold squareSum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

set_option maxHeartbeats 1000000 in
lemma coreSum_recurrence
    (q c : ℂ) (r M : ℕ) :
    coreSum q c r (M + 2) =
      (1 + q ^ (M + r + 2)) *
          coreSum q c r (M + 1) -
        q ^ (2 * M + 2 * r + 3) *
          coreSum q c r M := by
  change
    squareSum (M + 3)
        (coreTerm q c r (M + 2)) =
      (1 + q ^ (M + r + 2)) *
          coreSum q c r (M + 1) -
        q ^ (2 * M + 2 * r + 3) *
          coreSum q c r M
  calc
    squareSum (M + 3)
        (coreTerm q c r (M + 2))
        =
      squareSum (M + 3)
        (fun j k =>
          coreTerm q c r (M + 1) j k +
            q ^ (M + r + 2) * aRoot *
              predJ q c r M j k +
            q ^ (M + r + 2) * bRoot *
              predK q c r M j k -
            q ^ (2 * M + 2 * r + 3) *
              predBoth q c r M j k) := by
      apply squareSum_congr_all
      intro j k
      exact coreTerm_recurrence q c r M j k
    _ =
      squareSum (M + 3)
          (coreTerm q c r (M + 1)) +
        (q ^ (M + r + 2) * aRoot) *
          squareSum (M + 3) (predJ q c r M) +
        (q ^ (M + r + 2) * bRoot) *
          squareSum (M + 3) (predK q c r M) -
        q ^ (2 * M + 2 * r + 3) *
          squareSum (M + 3) (predBoth q c r M) := by
      exact squareSum_linear4
        (M + 3)
        (coreTerm q c r (M + 1))
        (predJ q c r M)
        (predK q c r M)
        (predBoth q c r M)
        (q ^ (M + r + 2) * aRoot)
        (q ^ (M + r + 2) * bRoot)
        (q ^ (2 * M + 2 * r + 3))
    _ =
      coreSum q c r (M + 1) +
        (q ^ (M + r + 2) * aRoot) *
          coreSum q c r (M + 1) +
        (q ^ (M + r + 2) * bRoot) *
          coreSum q c r (M + 1) -
        q ^ (2 * M + 2 * r + 3) *
          coreSum q c r M := by
      rw [squareSum_core_prev,
        squareSum_predJ, squareSum_predK,
        squareSum_predBoth]
    _ =
      coreSum q c r (M + 1) +
        q ^ (M + r + 2) *
          (aRoot + bRoot) *
          coreSum q c r (M + 1) -
        q ^ (2 * M + 2 * r + 3) *
          coreSum q c r M := by
      ring
    _ =
      (1 + q ^ (M + r + 2)) *
          coreSum q c r (M + 1) -
        q ^ (2 * M + 2 * r + 3) *
          coreSum q c r M := by
      rw [aRoot_add_bRoot]
      ring

lemma coreSum_r1_one_raw (q : ℂ) :
    coreSum q omega 1 1 =
      -omega ^ 3 * q +
        (omega ^ 4 + omega ^ 5) * q ^ 3 := by
  unfold coreSum squareSum coreTerm coreWeight
  simp [T, Finset.sum_range_succ,
    aRoot, bRoot, RNotesQseries.gaussianBinom]
  ring

lemma omega_pow_four : omega ^ 4 = omega := by
  calc
    omega ^ 4 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_cubed]; ring

lemma omega_pow_five : omega ^ 5 = omega ^ 2 := by
  calc
    omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
    _ = omega ^ 2 := by rw [omega_cubed]; ring

lemma bmwD_two (q : ℂ) :
    bmwD q 2 = -q - q ^ 3 := by
  rw [bmwD_succ_eq_coreSum q 1,
    coreSum_r1_one_raw,
    omega_cubed, omega_pow_four, omega_pow_five]
  linear_combination q ^ 3 * omega_squared_add_omega_add_one

lemma bmwD_recurrence
    (q : ℂ) (m : ℕ) :
    bmwD q (m + 2) =
      (1 + q ^ (m + 2)) * bmwD q (m + 1) -
        q ^ (2 * m + 3) * bmwD q m := by
  cases m with
  | zero =>
      rw [bmwD_two, bmwD_one, bmwD_zero]
      ring
  | succ M =>
      have h := coreSum_recurrence q omega 1 M
      rw [← bmwD_succ_eq_coreSum q (M + 2),
        ← bmwD_succ_eq_coreSum q (M + 1),
        ← bmwD_succ_eq_coreSum q M] at h
      have he :
          2 * M + 2 * 1 + 3 =
            2 * (M + 1) + 3 := by
        omega
      rw [he] at h
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using h

lemma bmwA_recurrence_aux (q : ℂ) (m : ℕ) :
    bmwA q (m + 2) =
      (1 + q ^ (m + 2)) * bmwA q (m + 1) -
        q ^ (2 * m + 3) * bmwA q m := by
  rw [bmwA_eq_coreSum q (m + 2),
    bmwA_eq_coreSum q (m + 1),
    bmwA_eq_coreSum q m]
  simpa using coreSum_recurrence q 1 0 m

end Q8486Finite

/-- The finite BMW recurrence for the numerator (Q8455 §2, the hardest finite step). -/
lemma bmwA_recurrence (q : ℂ) (m : ℕ) :
    bmwA q (m + 2) = (1 + q ^ (m + 2)) * bmwA q (m + 1) - q ^ (2 * m + 3) * bmwA q m :=
  Q8486Finite.bmwA_recurrence_aux q m

/-- The finite BMW recurrence for the denominator (Q8455 §2). -/
lemma bmwB_recurrence (q : ℂ) (m : ℕ) :
    bmwB q (m + 2) = (1 + q ^ (m + 2)) * bmwB q (m + 1) - q ^ (2 * m + 3) * bmwB q m := by
  unfold bmwB
  rw [Q8486Finite.bmwA_recurrence_aux q m, Q8486Finite.bmwD_recurrence q m]
  ring

theorem contA_eq_bmwA (q : ℂ) : ∀ m : ℕ, contA q m = bmwA q m := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => rw [bmwA_zero]; rfl
  | one => rw [bmwA_one]; rfl
  | more m h0 h1 =>
    rw [show contA q (m + 2) = (1 + q ^ (m + 2)) * contA q (m + 1) - q ^ (2 * m + 3) * contA q m from rfl,
      h1, h0, bmwA_recurrence]

theorem contB_eq_bmwB (q : ℂ) : ∀ m : ℕ, contB q m = bmwB q m := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => rw [bmwB_zero]; rfl
  | one => rw [bmwB_one]; rfl
  | more m h0 h1 =>
    rw [show contB q (m + 2) = (1 + q ^ (m + 2)) * contB q (m + 1) - q ^ (2 * m + 3) * contB q m from rfl,
      h1, h0, bmwB_recurrence]

/-! ## Analytic half (Q8455 §3–10) -/

lemma finiteQPochhammer_eq_finiteQPoch (q : ℂ) :
    ∀ n, RNotes.Upstream.finiteQPochhammer q n = RNotes.Upstream.finiteQPoch q q n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show RNotesQseries.qPochhammer q n * (1 - q ^ (n + 1)) =
      RNotesQseries.qPoch q q n * (1 - q * q ^ n)
    have ih' : RNotesQseries.qPochhammer q n = RNotesQseries.qPoch q q n := ih
    rw [ih']; ring

lemma finiteQPochhammer_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPochhammer q n ≠ 0 := by
  rw [finiteQPochhammer_eq_finiteQPoch]
  exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n

/-- For fixed `r`, `[N+r choose r]_q → 1/(q;q)_r` (Q8455 §3). -/
lemma G_tail_tendsto (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ => G q (N + r) r) atTop (𝓝 (1 / RNotes.Upstream.finiteQPochhammer q r)) := by
  have hr := finiteQPochhammer_ne_zero q hq r
  have hform : ∀ N, G q (N + r) r = RNotes.Upstream.finiteQPochhammer q (N + r) /
      (RNotes.Upstream.finiteQPochhammer q r * RNotes.Upstream.finiteQPochhammer q N) := by
    intro N
    have h := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer q (N + r) r (by omega)
    rw [show N + r - r = N by omega] at h
    have hN := finiteQPochhammer_ne_zero q hq N
    rw [eq_div_iff (mul_ne_zero hr hN), ← h]; ring
  have hlim : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPochhammer q n) atTop
      (𝓝 (RNotes.qPochhammerInfinity q q)) := by
    simpa only [finiteQPochhammer_eq_finiteQPoch] using RNotes.tendsto_finiteQPoch_atTop q q hq
  have hE := RNotes.eulerPochhammerInfinity_ne_zero q hq
  have hnum := hlim.comp (tendsto_add_atTop_nat r)
  have hden := hlim.const_mul (RNotes.Upstream.finiteQPochhammer q r)
  have := hnum.div hden (mul_ne_zero hr hE)
  rw [show RNotes.qPochhammerInfinity q q / (RNotes.Upstream.finiteQPochhammer q r * RNotes.qPochhammerInfinity q q)
      = 1 / RNotes.Upstream.finiteQPochhammer q r by field_simp] at this
  refine this.congr (fun N => ?_)
  rw [hform N]
  rfl

/-- Uniform bound on all Gaussian binomials for `‖q‖ < 1` (Q8455 §3). -/
lemma exists_G_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖G q N k‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := RNotes.PartII.Chapter01.Entry_1_6_4.exists_power_qBinomialCoefficient_norm_bound q hq
  refine ⟨C, hC0, fun N k => ?_⟩
  by_cases hk : k ≤ N
  · have h := hC (N - k + 1) k
    rw [RNotes.PartII.Chapter01.Entry_1_6_4.power_qBinomialCoefficient_eq_gaussian q (N - k) k hq,
      show N - k + k = N by omega] at h
    exact h
  · rw [show G q N k = 0 from RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (Nat.lt_of_not_ge hk), norm_zero]
    exact hC0

abbrev fp (q : ℂ) (n : ℕ) : ℂ := RNotes.Upstream.finiteQPochhammer q n

/-- Limiting pair kernel of `A` (Q8455 §4). -/
noncomputable def Alim (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ T (p.1 + p.2) * aRoot ^ p.1 * bRoot ^ p.2 / (fp q p.1 * fp q p.2)

/-- Limiting pair kernel of the correction `D` (Q8455 §4). -/
noncomputable def Dlim (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.2 = 0 then 0 else omega * q ^ T (p.1 + p.2) * aRoot ^ p.1 * bRoot ^ p.2 / (fp q p.1 * fp q (p.2 - 1))

lemma Acut_tendsto (q : ℂ) (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    Tendsto (fun m : ℕ => Acut q m p) atTop (𝓝 (Alim q p)) := by
  rcases p with ⟨j, k⟩
  set c := q ^ T (j + k) * aRoot ^ j * bRoot ^ k
  have hf : Tendsto (fun N : ℕ => c * G q (N + j) j * G q (N + k) k) atTop
      (𝓝 (c * (1 / fp q j) * (1 / fp q k))) :=
    ((G_tail_tendsto q hq j).const_mul c).mul (G_tail_tendsto q hq k)
  have hlim : c * (1 / fp q j) * (1 / fp q k) = Alim q (j, k) := by
    simp only [Alim, c]; field_simp
  rw [← hlim]
  refine (hf.comp (tendsto_sub_atTop_nat (j + k))).congr' ?_
  filter_upwards [eventually_ge_atTop (j + k)] with m hm
  simp only [Function.comp, Acut, if_pos hm, c]
  rw [show m - (j + k) + j = m - k by omega, show m - (j + k) + k = m - j by omega]

lemma Dcut_tendsto (q : ℂ) (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    Tendsto (fun m : ℕ => Dcut q m p) atTop (𝓝 (Dlim q p)) := by
  rcases p with ⟨j, k⟩
  by_cases hk : k = 0
  · subst hk; simp [Dcut, Dlim]
  · set c := omega * q ^ T (j + k) * aRoot ^ j * bRoot ^ k
    have hf : Tendsto (fun N : ℕ => c * G q (N + j) j * G q (N + (k - 1)) (k - 1)) atTop
        (𝓝 (c * (1 / fp q j) * (1 / fp q (k - 1)))) :=
      ((G_tail_tendsto q hq j).const_mul c).mul (G_tail_tendsto q hq (k - 1))
    have hlim : c * (1 / fp q j) * (1 / fp q (k - 1)) = Dlim q (j, k) := by
      simp only [Dlim, c, if_neg hk]; field_simp
    rw [← hlim]
    refine (hf.comp (tendsto_sub_atTop_nat (j + k))).congr' ?_
    filter_upwards [eventually_ge_atTop (j + k)] with m hm
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    simp only [Function.comp, Dcut, if_pos (And.intro hk1 hm), c]
    rw [show m - (j + k) + j = m - k by omega, show m - (j + k) + (k - 1) = m - 1 - j by omega]

lemma norm_omega : ‖omega‖ = 1 := by
  have h : ‖omega‖ ^ 3 = 1 := by rw [← norm_pow, omega_cubed, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

lemma add_le_T (n : ℕ) : n ≤ T n := by
  unfold T
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases n with _ | n
  · simp
  · nlinarith

lemma bmwA_eq_tsum (q : ℂ) (m : ℕ) : bmwA q m = ∑' p : ℕ × ℕ, Acut q m p := by
  rw [bmwA, tsum_eq_sum]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  simp only [Acut]
  rw [if_neg (by omega)]

lemma bmwD_eq_tsum (q : ℂ) (m : ℕ) : bmwD q m = ∑' p : ℕ × ℕ, Dcut q m p := by
  rw [bmwD, tsum_eq_sum]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  simp only [Dcut]
  rw [if_neg (by omega)]

noncomputable def pairMajorant (C : ℝ) (q : ℂ) (p : ℕ × ℕ) : ℝ := C ^ 2 * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)

lemma pairMajorant_summable (C : ℝ) (q : ℂ) (hq : ‖q‖ < 1) : Summable (pairMajorant C q) := by
  have hg : Summable (fun n : ℕ => ‖q‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg q) hq
  exact (hg.mul_of_nonneg hg (fun _ => pow_nonneg (norm_nonneg q) _)
    (fun _ => pow_nonneg (norm_nonneg q) _)).mul_left (C ^ 2)

lemma kernel_norm_le (q : ℂ) (hq : ‖q‖ < 1) {C : ℝ} (hC0 : 0 ≤ C) (x y : ℂ) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C)
    (w : ℂ) (hw : ‖w‖ = 1) (j k : ℕ) :
    ‖w * q ^ T (j + k) * aRoot ^ j * bRoot ^ k * x * y‖ ≤ pairMajorant C q (j, k) := by
  have ha : ‖aRoot‖ = 1 := by simp [aRoot, norm_omega]
  have hb : ‖bRoot‖ = 1 := by simp [bRoot, norm_omega]
  have hT : ‖q‖ ^ T (j + k) ≤ ‖q‖ ^ j * ‖q‖ ^ k := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (add_le_T _)
  simp only [norm_mul, norm_pow, hw, ha, hb, one_pow, one_mul, mul_one, pairMajorant]
  have hxy : ‖x‖ * ‖y‖ ≤ C ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
  calc ‖q‖ ^ T (j + k) * ‖x‖ * ‖y‖ = ‖q‖ ^ T (j + k) * (‖x‖ * ‖y‖) := by ring
    _ ≤ (‖q‖ ^ j * ‖q‖ ^ k) * C ^ 2 :=
        mul_le_mul hT hxy (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = C ^ 2 * (‖q‖ ^ j * ‖q‖ ^ k) := by ring

lemma Acut_norm_le (q : ℂ) (hq : ‖q‖ < 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ N k, ‖G q N k‖ ≤ C) (m : ℕ)
    (p : ℕ × ℕ) : ‖Acut q m p‖ ≤ pairMajorant C q p := by
  rcases p with ⟨j, k⟩
  simp only [Acut]
  split_ifs
  · have := kernel_norm_le q hq hC0 (G q (m - k) j) (G q (m - j) k) (hC _ _) (hC _ _) 1 norm_one j k
    simpa using this
  · simp only [norm_zero, pairMajorant]; positivity

lemma Dcut_norm_le (q : ℂ) (hq : ‖q‖ < 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ N k, ‖G q N k‖ ≤ C) (m : ℕ)
    (p : ℕ × ℕ) : ‖Dcut q m p‖ ≤ pairMajorant C q p := by
  rcases p with ⟨j, k⟩
  simp only [Dcut]
  split_ifs
  · exact kernel_norm_le q hq hC0 _ _ (hC _ _) (hC _ _) omega norm_omega j k
  · simp only [norm_zero, pairMajorant]; positivity

lemma bmwA_tendsto_Alim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun m : ℕ => bmwA q m) atTop (𝓝 (∑' p : ℕ × ℕ, Alim q p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_G_norm_bound q hq
  have h := tendsto_tsum_of_dominated_convergence (pairMajorant_summable C q hq) (Acut_tendsto q hq)
    (Filter.Eventually.of_forall (fun m p => Acut_norm_le q hq hC0 hC m p))
  simpa only [bmwA_eq_tsum] using h

lemma bmwD_tendsto_Dlim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun m : ℕ => bmwD q m) atTop (𝓝 (∑' p : ℕ × ℕ, Dlim q p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_G_norm_bound q hq
  have h := tendsto_tsum_of_dominated_convergence (pairMajorant_summable C q hq) (Dcut_tendsto q hq)
    (Filter.Eventually.of_forall (fun m p => Dcut_norm_le q hq hC0 hC m p))
  simpa only [bmwD_eq_tsum] using h

/-- `contA` tends to the pair series (depends on `bmwA_recurrence`). -/
lemma contA_tendsto_raw (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (contA q) atTop (𝓝 (∑' p : ℕ × ℕ, Alim q p)) := by
  have h := bmwA_tendsto_Alim q hq
  exact h.congr (fun m => (contA_eq_bmwA q m).symm)

/-- `contB` tends to the sum of the two pair series (depends on `bmwB_recurrence`). -/
lemma contB_tendsto_raw (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (contB q) atTop (𝓝 ((∑' p : ℕ × ℕ, Alim q p) + ∑' p : ℕ × ℕ, Dlim q p)) := by
  have h := (bmwA_tendsto_Alim q hq).add (bmwD_tendsto_Dlim q hq)
  exact h.congr (fun m => by rw [contB_eq_bmwB q m, bmwB])

/-! ### Evaluation of the A pair series (Q8455 §7) -/

lemma T_add (j k : ℕ) : T (j + k) = T j + T k + j * k := by
  unfold T
  have h1 : (j + k) * (j + k + 1) = j * (j + 1) + k * (k + 1) + 2 * (j * k) := by ring
  have h2 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
  have h3 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  rw [h1]; omega

/-- The limiting kernel is dominated by the same majorant (limit of dominated terms). -/
lemma Alim_norm_le (q : ℂ) (hq : ‖q‖ < 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ N k, ‖G q N k‖ ≤ C) (p : ℕ × ℕ) :
    ‖Alim q p‖ ≤ pairMajorant C q p :=
  le_of_tendsto (Acut_tendsto q hq p).norm (Filter.Eventually.of_forall fun m => Acut_norm_le q hq hC0 hC m p)

lemma Alim_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (Alim q) := by
  obtain ⟨C, hC0, hC⟩ := exists_G_norm_bound q hq
  exact Summable.of_norm_bounded (pairMajorant_summable C q hq) (Alim_norm_le q hq hC0 hC)

lemma Alim_eq_euler_row (q : ℂ) (hq : ‖q‖ < 1) (j k : ℕ) :
    Alim q (j, k) = (bRoot ^ k * q ^ T k / fp q k) *
      RNotes.PartII.Chapter01.Entry_1_4_6.eulerParameterTerm q (aRoot * q ^ k) j := by
  have hj := finiteQPochhammer_ne_zero q hq j
  have hk := finiteQPochhammer_ne_zero q hq k
  have hj' : RNotes.Upstream.finiteQPoch q q j ≠ 0 := by rwa [← finiteQPochhammer_eq_finiteQPoch]
  unfold Alim RNotes.PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
  simp only
  rw [T_add, ← finiteQPochhammer_eq_finiteQPoch, show RNotesQseries.triangular j = T j from rfl]
  field_simp
  ring

lemma Alim_row (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' j : ℕ, Alim q (j, k)) = (bRoot ^ k * q ^ T k / fp q k) * RNotes.qPochhammerInfinity (omega * q ^ (k + 1)) q := by
  rw [show (fun j => Alim q (j, k)) = fun j => (bRoot ^ k * q ^ T k / fp q k) *
      RNotes.PartII.Chapter01.Entry_1_4_6.eulerParameterTerm q (aRoot * q ^ k) j from
      funext fun j => Alim_eq_euler_row q hq j k, tsum_mul_left]
  have h := RNotes.PartII.Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product q (aRoot * q ^ k) hq
  rw [RNotes.PartII.Chapter01.Entry_1_4_6.eulerParameterSeries] at h
  rw [h, show -(aRoot * q ^ k) * q = omega * q ^ (k + 1) by simp only [aRoot]; ring]

lemma omega_tail_shift (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    RNotes.qPochhammerInfinity (omega * q ^ (k + 1)) q =
      RNotes.qPochhammerInfinity (omega * q) q / RNotes.Upstream.finiteQPoch (omega * q) q k := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (omega * q) q hq k
  have hwq : ‖omega * q‖ < 1 := by
    have : ‖omega‖ = 1 := by
      have h3 : ‖omega‖ ^ 3 = 1 := by rw [← norm_pow, omega_cubed, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h3
    rw [norm_mul, this, one_mul]; exact hq
  have hfin := RNotes.finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hwq hq k
  rw [show omega * q * q ^ k = omega * q ^ (k + 1) by ring] at h
  rw [eq_div_iff hfin, h]; ring

lemma tsum_Alim_eq_confluent (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, Alim q p) =
      RNotes.qPochhammerInfinity (omega * q) q *
        RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF
          RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 := by
  have hs := Alim_summable q hq
  have hs' : Summable (fun p : ℕ × ℕ => Alim q p.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (Alim q)]
  change ∑' p : ℕ × ℕ, Alim q p.swap = _
  rw [hs'.tsum_prod]
  simp only [Prod.swap_prod_mk]
  rw [RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF, RNotes.PartI.Chapter08.ConfluentBasis.confluentF,
    ← tsum_mul_left]
  congr 1
  funext k
  rw [Alim_row q hq k, omega_tail_shift q hq k]
  simp only [RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm, RNotes.PartI.Chapter08.ConfluentBasis.confluentCoeff,
    RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal, one_pow, mul_one]
  have hk := finiteQPochhammer_ne_zero q hq k
  rw [finiteQPochhammer_eq_finiteQPoch] at hk
  have hsq : (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) ^ 2 * q = omega * q := by
    have h3 : RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 3 = 1 := omega_cubed
    calc (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) ^ 2 * q
        = RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 3 * RNotes.PartI.Chapter08.Entry_8_2_2.omega * q := by ring
      _ = omega * q := by rw [h3, one_mul]; rfl
  rw [hsq, show RNotesQseries.triangular k = T k from rfl]
  simp only [fp, bRoot]
  rw [finiteQPochhammer_eq_finiteQPoch, show (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) = -omega ^ 2 from rfl]
  have hwq : ‖omega * q‖ < 1 := by
    have : ‖omega‖ = 1 := by
      have h3 : ‖omega‖ ^ 3 = 1 := by rw [← norm_pow, omega_cubed, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h3
    rw [norm_mul, this, one_mul]; exact hq
  have hfin := RNotes.finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hwq hq k
  field_simp

/-- `∑ Alim = (ωq;q)∞ (ω²q;q)∞ (q²;q³)∞` (BMW value of `A_∞` before product cancellation). -/
lemma tsum_Alim_eval (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, Alim q p) =
      RNotes.qPochhammerInfinity (omega * q) q *
        (RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf (RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2 * q) q *
          RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3)) := by
  rw [tsum_Alim_eq_confluent q hq, RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_sVal_one q hq]

/-! ### Product cancellation (Q8455 §9) -/

lemma qPochInf_eq_shared (a q : ℂ) : qPochInf a q = RNotes.qPochhammerInfinity a q := rfl

lemma cubic_infinite_factorization (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (q ^ 3) (q ^ 3) = qPochInf q q * qPochInf (omega * q) q * qPochInf (omega ^ 2 * q) q := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hleft := RNotes.tendsto_finiteQPoch_atTop (q ^ 3) (q ^ 3) hq3
  have hright := ((RNotes.tendsto_finiteQPoch_atTop q q hq).mul
    (RNotes.tendsto_finiteQPoch_atTop (omega * q) q hq)).mul (RNotes.tendsto_finiteQPoch_atTop (omega ^ 2 * q) q hq)
  have hfinite : ∀ n, RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (omega * q) q n *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n = RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 3) n := by
    intro n
    have h := RNotes.PartI.Chapter08.Entry_8_2_1_Proof.finite_cubic_qPoch_factorization q n
    simp only [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch] at h
    exact h.symm
  exact tendsto_nhds_unique hleft (hright.congr hfinite)

lemma finite_mod3_factorization (q : ℂ) (N : ℕ) :
    RNotes.Upstream.finiteQPoch q q (3 * N) =
      RNotes.Upstream.finiteQPoch q (q ^ 3) N * RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 3) N *
        RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 3) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, RNotes.Upstream.finiteQPoch_succ,
      RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ, ih,
      RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ]
    ring

lemma mod3_infinite_factorization (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf q q = qPochInf q (q ^ 3) * qPochInf (q ^ 2) (q ^ 3) * qPochInf (q ^ 3) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hleft := (RNotes.tendsto_finiteQPoch_atTop q q hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 3))
  have hright := ((RNotes.tendsto_finiteQPoch_atTop q (q ^ 3) hq3).mul
    (RNotes.tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 3) hq3)).mul (RNotes.tendsto_finiteQPoch_atTop (q ^ 3) (q ^ 3) hq3)
  exact tendsto_nhds_unique hleft (hright.congr fun N => (finite_mod3_factorization q N).symm)

/-- `(ωq;q)∞ (ω²q;q)∞ (q²;q³)∞ = 1/(q;q³)∞` (Q8455 §9). -/
lemma A_product_cancel (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (omega * q) q * (qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3)) = 1 / qPochInf q (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP1 := qPochInf_ne_zero q (q ^ 3) hq hq3
  have hP3 := qPochInf_ne_zero (q ^ 3) (q ^ 3) hq3 hq3
  have hc := cubic_infinite_factorization q hq
  have hm := mod3_infinite_factorization q hq
  rw [eq_div_iff hP1]
  apply mul_left_cancel₀ hP3
  linear_combination (-(qPochInf (omega * q) q * qPochInf (omega ^ 2 * q) q)) * hm + (-1 : ℂ) * hc

/-- (5.1): the numerator continuants tend to `1/(q;q³)∞` (Q8455 §3–10). -/
theorem contA_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (contA q) atTop (𝓝 (1 / qPochInf q (q ^ 3))) := by
  have h := contA_tendsto_raw q hq
  rw [tsum_Alim_eval q hq] at h
  rw [← A_product_cancel q hq]
  exact h

/-- (5.2): the denominator continuants tend to `1/(q²;q³)∞` (Q8729; coordinator sprint). -/
lemma Dlim_norm_le (q : ℂ) (hq : ‖q‖ < 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ N k, ‖G q N k‖ ≤ C) (p : ℕ × ℕ) :
    ‖Dlim q p‖ ≤ pairMajorant C q p :=
  le_of_tendsto (Dcut_tendsto q hq p).norm
    (Filter.Eventually.of_forall fun m => Dcut_norm_le q hq hC0 hC m p)


lemma Dlim_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (Dlim q) := by
  obtain ⟨C, hC0, hC⟩ := exists_G_norm_bound q hq
  exact Summable.of_norm_bounded (pairMajorant_summable C q hq)
    (Dlim_norm_le q hq hC0 hC)


lemma Dlim_eq_Alim_factor (q : ℂ) (hq : ‖q‖ < 1) (j k : ℕ) :
    Dlim q (j, k) = omega * (1 - q ^ k) * Alim q (j, k) := by
  cases k with
  | zero =>
      simp [Dlim]
  | succ k =>
      have hj : fp q j ≠ 0 := finiteQPochhammer_ne_zero q hq j
      have hk : fp q k ≠ 0 := finiteQPochhammer_ne_zero q hq k
      have hk1 : fp q (k + 1) ≠ 0 := finiteQPochhammer_ne_zero q hq (k + 1)
      have hfp :
          RNotes.Upstream.finiteQPochhammer q (k + 1) =
            RNotes.Upstream.finiteQPochhammer q k * (1 - q ^ (k + 1)) := by
        rw [finiteQPochhammer_eq_finiteQPoch q (k + 1),
          finiteQPochhammer_eq_finiteQPoch q k,
          RNotes.Upstream.finiteQPoch_succ, pow_succ']
      have hne : (1 - q ^ (k + 1)) ≠ 0 := by
        have h2 : RNotes.Upstream.finiteQPochhammer q k * (1 - q ^ (k + 1)) ≠ 0 := by
          rw [← hfp]; exact hk1
        exact right_ne_zero_of_mul h2
      simp [Dlim, Alim]
      field_simp [hj, hk, hk1]
      all_goals first
        | (rw [mul_div_assoc, div_self hne, mul_one])
        | (rw [hfp]; ring)
        | (field_simp [hne])


lemma Dlim_row (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' j : ℕ, Dlim q (j, k)) =
      omega * (1 - q ^ k) * (∑' j : ℕ, Alim q (j, k)) := by
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => Dlim_eq_Alim_factor q hq j k)


lemma Alim_row_eq_confluentTerm (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' j : ℕ, Alim q (j, k)) =
      RNotes.qPochhammerInfinity (omega * q) q *
        RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
          RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 k := by
  rw [Alim_row q hq k, omega_tail_shift q hq k]
  simp only [RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm,
    RNotes.PartI.Chapter08.ConfluentBasis.confluentCoeff,
    RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal, one_pow, mul_one]
  have hk := finiteQPochhammer_ne_zero q hq k
  rw [finiteQPochhammer_eq_finiteQPoch] at hk
  have hsq :
      (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) ^ 2 * q = omega * q := by
    have h3 : RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 3 = 1 := omega_cubed
    calc
      (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) ^ 2 * q
          = RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 3 *
              RNotes.PartI.Chapter08.Entry_8_2_2.omega * q := by ring
      _ = omega * q := by rw [h3, one_mul]; rfl
  rw [hsq, show RNotesQseries.triangular k = T k from rfl]
  simp only [fp, bRoot]
  rw [finiteQPochhammer_eq_finiteQPoch,
    show (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) = -omega ^ 2 from rfl]
  have hwq : ‖omega * q‖ < 1 := by
    rw [norm_mul, norm_omega, one_mul]
    exact hq
  have hfin :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hwq hq k
  field_simp


lemma confluentTerm_sVal_q (q : ℂ) (k : ℕ) :
    RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
        RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q q k =
      q ^ k *
        RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
          RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 k := by
  simp only [RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm, one_pow, mul_one]
  ring


set_option maxHeartbeats 800000 in
lemma tsum_Dlim_eq_confluent_diff (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, Dlim q p) =
      omega * RNotes.qPochhammerInfinity (omega * q) q *
        (RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF
            RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 -
          RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF
            RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q q) := by
  have hs := Dlim_summable q hq
  have hs' : Summable (fun p : ℕ × ℕ => Dlim q p.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (Dlim q)]
  change ∑' p : ℕ × ℕ, Dlim q p.swap = _
  rw [hs'.tsum_prod]
  simp only [Prod.swap_prod_mk]
  have hrow :
      (fun k : ℕ => ∑' j : ℕ, Dlim q (j, k)) =
        fun k =>
          omega * (1 - q ^ k) *
            (RNotes.qPochhammerInfinity (omega * q) q *
              RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
                RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 k) := by
    funext k
    rw [Dlim_row q hq k, Alim_row_eq_confluentTerm q hq k]
  rw [hrow]
  have hs1 :=
    RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm_summable
      RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 hq
      RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal_norm_one
  have hsq :=
    RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm_summable
      RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q q hq
      RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal_norm_one
  have hterm :
      (fun k : ℕ =>
          omega * (1 - q ^ k) *
            (RNotes.qPochhammerInfinity (omega * q) q *
              RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
                RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 k)) =
        fun k =>
          (omega * RNotes.qPochhammerInfinity (omega * q) q) *
            (RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
                RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q 1 k -
              RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
                RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.sVal q q k) := by
    funext k
    rw [confluentTerm_sVal_q q k]
    ring
  rw [hterm, tsum_mul_left, hs1.tsum_sub hsq]
  rfl


lemma tsum_Dlim_eval (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, Dlim q p) =
      RNotes.qPochhammerInfinity (omega * q) q *
        (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3) -
          qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3)) := by
  rw [tsum_Dlim_eq_confluent_diff q hq,
    RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_sVal_one q hq,
    RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_sVal_q q hq]
  have e1 : ∀ a b : ℂ, RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf a b = qPochInf a b := fun _ _ => rfl
  have e2 : RNotes.PartI.Chapter08.Entry_8_2_2.omega = omega := rfl
  simp only [e1, e2]
  have h3 : omega ^ 3 = 1 := omega_cubed
  have hs : omega ^ 2 + omega + 1 = 0 := omega_squared_add_omega_add_one
  linear_combination
    (RNotes.qPochhammerInfinity (omega * q) q *
      qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3)) * h3 +
    (RNotes.qPochhammerInfinity (omega * q) q *
      qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3)) * hs


lemma B_product_cancel (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (omega * q) q *
        (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3)) =
      1 / qPochInf (q ^ 2) (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP2 := qPochInf_ne_zero (q ^ 2) (q ^ 3) hq2 hq3
  have hP3 := qPochInf_ne_zero (q ^ 3) (q ^ 3) hq3 hq3
  have hc := cubic_infinite_factorization q hq
  have hm := mod3_infinite_factorization q hq
  rw [eq_div_iff hP2]
  apply mul_left_cancel₀ hP3
  linear_combination
    (-(qPochInf (omega * q) q * qPochInf (omega ^ 2 * q) q)) * hm +
      (-1 : ℂ) * hc


/-- (5.2): the denominator continuants tend to `1/(q²;q³)∞` (Q8455 §3–10). -/
theorem contB_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (contB q) atTop (𝓝 (1 / qPochInf (q ^ 2) (q ^ 3))) := by
  have h := contB_tendsto_raw q hq
  rw [tsum_Alim_eval q hq, tsum_Dlim_eval q hq] at h
  have hcollapse :
      RNotes.qPochhammerInfinity (omega * q) q *
          (qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3)) +
        RNotes.qPochhammerInfinity (omega * q) q *
          (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3) -
            qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3)) =
      RNotes.qPochhammerInfinity (omega * q) q *
        (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3)) := by
    ring
  have hcancel :
      RNotes.qPochhammerInfinity (omega * q) q *
          (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3)) =
        1 / qPochInf (q ^ 2) (q ^ 3) := by
    change qPochInf (omega * q) q *
        (qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3)) =
      1 / qPochInf (q ^ 2) (q ^ 3)
    exact B_product_cancel q hq
  have e1 : ∀ a b : ℂ, RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf a b = qPochInf a b := fun _ _ => rfl
  have e2 : RNotes.PartI.Chapter08.Entry_8_2_2.omega = omega := rfl
  simp only [e1, e2] at h
  rw [hcollapse, hcancel] at h
  exact h


end RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits


