-- Prove2me | solution 1 for PositivityTheory.KReal.comb_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:03.59642+00:00
-- url     : https://prove2.me/submissions/776bcaca-2eba-4bda-a70c-d9ee8e3746aa

import Definitions.hex_c9.hex_75.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreShape
import Definitions.hex_fa.hex_68.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasW
import Definitions.hex_d2.hex_d7.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreComb
import Theorems.hex_00.hex_eb.Thm_PositivityTheory_KReal_cas_lt
import Theorems.hex_de.hex_9f.Thm_PositivityTheory_KReal_abs_up
import Theorems.hex_48.hex_1f.Thm_PositivityTheory_KReal_abs_down
import Theorems.hex_bb.hex_c5.Thm_PositivityTheory_KReal_abs_neg_up
import Theorems.hex_7e.hex_99.Thm_PositivityTheory_KReal_extreme
import Theorems.hex_8f.hex_3e.Thm_PositivityTheory_KReal_cw_root
import Theorems.hex_89.hex_c4.Thm_PositivityTheory_KReal_degW_const
import Theorems.hex_f2.hex_42.Thm_PositivityTheory_KReal_degW_laNeg
import Theorems.hex_b8.hex_9a.Thm_PositivityTheory_KReal_degW_root
import Theorems.hex_fb.hex_61.Thm_PositivityTheory_KReal_shape_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s n m : ℕ} (hq : q ≤ r) (hp : p ≤ s) (hn : 0 < n) (hm : 0 < m) (c0 τ : ℚ)
    (h1 : c0 = -m + cPair r s) (h2 : c0 = -n - cPair r s)
    (w1 : (0 : ℚ) < m + 2 * cPair p q) (w2 : (0 : ℚ) < n - 2 * cPair p q) :
    CombOK p q c0 τ (laNeg p q r s n m) := by
  obtain ⟨hs, hu⟩ := shape_neg hq hp hn hm c0 h1 h2
  refine ⟨hs, hu, ?_⟩
  intro ν a b hab hR hD hS hdeg
  have hne : a ≠ b := by
    rintro rfl
    rcases a with k | l <;> exact hab trivial
  apply cas_lt hne hR
  have hdr := degW_root (cPair p q) hne hR
  rw [degW_laNeg hq hp] at hdr
  have e1 : c0 - cPair r s = -(m : ℚ) := by linarith
  have e2 : c0 + cPair r s = -(n : ℚ) := by linarith
  rw [degW_const, e1, e2, abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast] at hdeg
  have hA := abs_up (shiftNu (cPair p q) (laNeg p q r s n m) b)
  have hB := abs_down (shiftNu (cPair p q) (laNeg p q r s n m) a)
  have hAeq : |shiftNu (cPair p q) (laNeg p q r s n m) b + 1| -
      |shiftNu (cPair p q) (laNeg p q r s n m) b| = 1 := by
    linarith
  obtain ⟨ea, eb, eo⟩ := cw_root hne hR
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rcases a with k | l <;> rcases b with k' | l'
  · exact absurd trivial hab
  · have sb : shiftNu (cPair p q) (laNeg p q r s n m) (Sum.inr l') =
        (if s ≤ (l' : ℕ) + p then -(m : ℚ) else 0) := by
      show (if s ≤ (l' : ℕ) + p then -(m : ℚ) else 0) - cPair p q + cPair p q = _
      ring
    have hl : ¬ (s ≤ (l' : ℕ) + p) := by
      intro hl
      rw [sb, if_pos hl, abs_neg_up hm] at hAeq
      norm_num at hAeq
    have hk : r ≤ (k : ℕ) + q := by
      by_contra hk
      push_neg at hk
      have h5 : 0 ≤ ν (Sum.inl k) - cPair p q := hS.2.2.1 k hk
      have e : ν (Sum.inl k) = (if r ≤ (k : ℕ) + q then -(n : ℚ) else 0) + cPair p q - 1 := ea
      rw [if_neg (not_le.mpr hk)] at e
      linarith
    refine (extreme hD).2 k l' hR ?_ ?_ ?_
    · intro j' hj'
      have hj'' : ¬ (s ≤ (j' : ℕ) + p) := by
        have := Fin.lt_def.mp hj'
        omega
      show (if s ≤ (j' : ℕ) + p then -(m : ℚ) else 0) - cPair p q =
        (if s ≤ (l' : ℕ) + p then -(m : ℚ) else 0) - cPair p q
      rw [if_neg hj'', if_neg hl]
    · intro i' hi'
      have hi'' : r ≤ (i' : ℕ) + q := by
        have := Fin.lt_def.mp hi'
        omega
      show (if r ≤ (i' : ℕ) + q then -(n : ℚ) else 0) + cPair p q =
        (if r ≤ (k : ℕ) + q then -(n : ℚ) else 0) + cPair p q
      rw [if_pos hi'', if_pos hk]
    · show (0 : ℚ) < ((if s ≤ (l' : ℕ) + p then -(m : ℚ) else 0) - cPair p q) -
        ((if r ≤ (k : ℕ) + q then -(n : ℚ) else 0) + cPair p q)
      rw [if_neg hl, if_pos hk]
      linarith
  · have sb : shiftNu (cPair p q) (laNeg p q r s n m) (Sum.inl k') =
        (if r ≤ (k' : ℕ) + q then -(n : ℚ) else 0) := by
      show (if r ≤ (k' : ℕ) + q then -(n : ℚ) else 0) + cPair p q - cPair p q = _
      ring
    have hk : ¬ (r ≤ (k' : ℕ) + q) := by
      intro hk
      rw [sb, if_pos hk, abs_neg_up hn] at hAeq
      norm_num at hAeq
    have hl : s ≤ (l : ℕ) + p := by
      by_contra hl
      push_neg at hl
      have h5 : 0 ≤ ν (Sum.inr l) + cPair p q := hS.2.2.2 l hl
      have e : ν (Sum.inr l) = (if s ≤ (l : ℕ) + p then -(m : ℚ) else 0) - cPair p q - 1 := ea
      rw [if_neg (not_le.mpr hl)] at e
      linarith
    refine (extreme hD).1 k' l hR ?_ ?_ ?_
    · intro i' hi'
      have hi'' : ¬ (r ≤ (i' : ℕ) + q) := by
        have := Fin.lt_def.mp hi'
        omega
      show (if r ≤ (i' : ℕ) + q then -(n : ℚ) else 0) + cPair p q =
        (if r ≤ (k' : ℕ) + q then -(n : ℚ) else 0) + cPair p q
      rw [if_neg hi'', if_neg hk]
    · intro j' hj'
      have hj'' : s ≤ (j' : ℕ) + p := by
        have := Fin.lt_def.mp hj'
        omega
      show (if s ≤ (j' : ℕ) + p then -(m : ℚ) else 0) - cPair p q =
        (if s ≤ (l : ℕ) + p then -(m : ℚ) else 0) - cPair p q
      rw [if_pos hj'', if_pos hl]
    · show (0 : ℚ) < ((if r ≤ (k' : ℕ) + q then -(n : ℚ) else 0) + cPair p q) -
        ((if s ≤ (l : ℕ) + p then -(m : ℚ) else 0) - cPair p q)
      rw [if_neg hk, if_pos hl]
      linarith
  · exact absurd trivial hab
end PositivityTheory.KReal
