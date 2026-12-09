-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_7_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:05:51.273001+00:00
-- url     : https://prove2.me/submissions/d85c02c9-8483-4166-a77a-097f75b32648

import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_87.hex_ab.Def_RamanujanLostNotebook_PartI_ch07_ch07EvenModel
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_b3.hex_29.Def_RNotes_P2M_PartI_theorem_7_3_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_7_3_1`

Title: Even-character product asymptotic.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem 7.3.1, p. 191, unnumbered display.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

/-- `ch07Poch k r x` is the real `(e^{-rx};e^{-kx})_∞`. -/
private lemma ch07Poch_eq_qPochR {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k) :
    ch07Poch k r x =
      RNotes.PartI.Chapter02.qPochR (Real.exp (-(r : ℝ) * x))
        (Real.exp (-(k : ℝ) * x)) := by
  have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
  have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hq : |Real.exp (-(k : ℝ) * x)| < 1 := by
    simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
    (Real.exp (-(r : ℝ) * x)) (Real.exp (-(k : ℝ) * x)) hq
  have hre := congrArg Complex.re hcast
  simpa [ch07Poch, qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
    RNotes.PartI.Chapter03.poch] using hre.symm

/-- Positivity of the residue products. -/
private lemma ch07Poch_pos {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k)
    (hr : 0 < r) : 0 < ch07Poch k r x := by
  rw [ch07Poch_eq_qPochR x hx hk]
  apply RNotes.PartI.Chapter02.qPochR_pos
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    nlinarith
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith

/-- Convergence and positivity of every residue product. -/
private lemma ch07PochConverges_gen (k : ℕ) (hk : 3 < k) (x : ℝ) (hx : 0 < x) :
    ch07PochConverges k x := by
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
  have hkpos : 0 < k := by omega
  constructor
  · have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
    have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      nlinarith
    have hq : ‖((Real.exp (-(k : ℝ) * x) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact hq1
    exact RNotes.qPochhammer_converges
      ((Real.exp (-(r : ℝ) * x) : ℝ) : ℂ) ((Real.exp (-(k : ℝ) * x) : ℝ) : ℂ) hq |>.multipliable
  · exact ch07Poch_pos x hx hkpos hrpos

/-- The unit-circle factor `1 - exp(2πir/k)` is nonzero for `1 ≤ r ≤ k-1`. -/
private lemma norm_one_sub_exp_pos {k r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) :
    0 < ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ))‖ := by
  rw [norm_pos_iff]
  intro h
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ)) = 1 :=
    (sub_eq_zero.mp h).symm
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ) =
      ((2 * Real.pi * (r : ℝ) / k : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h1' : (Circle.exp (2 * Real.pi * (r : ℝ) / k) : ℂ) = 1 := by
    rw [Circle.coe_exp, ← harg]
    exact h1
  have h2 : Circle.exp (2 * Real.pi * (r : ℝ) / k) = 1 := Subtype.ext h1'
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h2
  have hnk : (r : ℝ) / k = (n : ℝ) := by
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hp, (show (k : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hk))] at hn ⊢
    nlinarith [Real.pi_pos]
  have hpos : 0 < (r : ℝ) / k := by
    have : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr1)
    exact div_pos this (by exact_mod_cast hk)
  have hlt : (r : ℝ) / k < 1 := by
    rw [div_lt_one (by exact_mod_cast hk)]
    have : (r : ℝ) < k := by
      have : r < k := by omega
      exact_mod_cast this
    exact this
  rw [hnk] at hpos hlt
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos
  have hn1 : n < 1 := by exact_mod_cast hlt
  omega

/-- The positive comparison function is positive. -/
private lemma ch07EvenModel_pos (k : ℕ) (χ : ℕ → ℝ) (hk : 3 < k) (x : ℝ) :
    0 < ch07EvenModel k χ x := by
  have hkpos : 0 < k := by omega
  unfold ch07EvenModel
  apply mul_pos
  · apply Finset.prod_pos
    intro r hr
    exact Real.rpow_pos_of_pos
      (norm_one_sub_exp_pos hkpos (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2) _
  · exact Real.exp_pos _

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℕ) (χ : ℕ → ℝ) (hk : 3 < k)
    (hχ : ch07Primitive k χ) (heven : χ (k - 1) = 1) :
    (∀ x : ℝ, 0 < x → ch07PochConverges k x ∧
      0 < ch07Product k χ x ∧ 0 < ch07EvenModel k χ x) ∧
    Filter.Tendsto (fun x : ℝ => ch07Product k χ x / ch07EvenModel k χ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  constructor
  · intro x hx
    have hkpos : 0 < k := by omega
    refine ⟨ch07PochConverges_gen k hk x hx, ?_, ch07EvenModel_pos k χ hk x⟩
    unfold ch07Product
    apply Finset.prod_pos
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
    exact Real.rpow_pos_of_pos (ch07Poch_pos x hx hkpos hrpos) _
  · exact RNotes.P2M.PartI.Theorem731.ratio_tendsto hk hχ heven

