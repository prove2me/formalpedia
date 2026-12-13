-- Prove2me | Definitions.hex_16.hex_7e.Def_Rudin_Continuum_Fold
-- name    : Rudin_Continuum_Fold
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:12.758032+00:00
-- url     : https://prove2.me/theorems/167e9461-f422-5e44-ac39-74895be364f4
-- title:
--   The fold map of the plane
-- statement:
--   Defines the fold, a piecewise-affine map of $\mathbb{R}^2$ that folds a strip back on itself, as an open partial homeomorphism (`fold`, `foldFun`, `foldInv`, `foldSource`, `foldTarget`), with its basic properties. It is the geometric step that turns each chain into the next one.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Fold.lean

import Mathlib

open Real Set

namespace Erdos910.Rudin

noncomputable section

/-- The fold map. -/
def foldFun (k c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 ≤ k then q
  else if q.1 ≤ k + 1 then
    (k + (c - q.2) * sin (π * (q.1 - k)), c - (c - q.2) * cos (π * (q.1 - k)))
  else (2 * k + 1 - q.1, 2 * c - q.2)

/-- The inverse of the fold map. -/
def foldInv (k c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 ≤ k then (if p.2 < c then p else (2 * k + 1 - p.1, 2 * c - p.2))
  else (k + ((polarCoord (p.1 - k, p.2 - c)).2 + π / 2) / π, c - (polarCoord (p.1 - k, p.2 - c)).1)

variable {k c : ℝ}

theorem foldFun_of_le {q : ℝ × ℝ} (h : q.1 ≤ k) : foldFun k c q = q := if_pos h

theorem foldFun_of_mid {q : ℝ × ℝ} (h₁ : k < q.1) (h₂ : q.1 ≤ k + 1) :
    foldFun k c q =
      (k + (c - q.2) * sin (π * (q.1 - k)), c - (c - q.2) * cos (π * (q.1 - k))) := by
  rw [foldFun, if_neg h₁.not_ge, if_pos h₂]

theorem foldFun_of_ge {q : ℝ × ℝ} (h : k + 1 ≤ q.1) :
    foldFun k c q = (2 * k + 1 - q.1, 2 * c - q.2) := by
  rcases h.lt_or_eq with h | h
  · rw [foldFun, if_neg (by linarith), if_neg h.not_ge]
  · rw [foldFun_of_mid (by linarith) h.ge, ← h]
    simp only [add_sub_cancel_left, mul_one, sin_pi, cos_pi]
    ext <;> simp <;> ring

theorem continuous_foldFun (k c : ℝ) : Continuous (foldFun k c) := by
  have hin : Continuous fun q : ℝ × ℝ => if q.1 ≤ k + 1 then
      ((k + (c - q.2) * sin (π * (q.1 - k)), c - (c - q.2) * cos (π * (q.1 - k))) : ℝ × ℝ)
      else (2 * k + 1 - q.1, 2 * c - q.2) := by
    refine continuous_if_le (by fun_prop) (by fun_prop) (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro q hq
    rw [hq]
    simp only [add_sub_cancel_left, mul_one, sin_pi, cos_pi]
    ext <;> simp <;> ring
  refine continuous_if_le continuous_fst continuous_const continuous_id.continuousOn
    hin.continuousOn ?_
  intro q hq
  simp only [hq, le_add_iff_nonneg_right, zero_le_one, if_true, sub_self, mul_zero, sin_zero,
    cos_zero]
  ext <;> simp [hq]

/-- The domain of the fold. -/
def foldSource (c : ℝ) : Set (ℝ × ℝ) := {q | q.2 < c}

/-- The image of the fold. -/
def foldTarget (k c : ℝ) : Set (ℝ × ℝ) := {p | k < p.1 ∨ p.2 ≠ c}

theorem isOpen_foldSource (c : ℝ) : IsOpen (foldSource c) :=
  isOpen_lt continuous_snd continuous_const

theorem isOpen_foldTarget (k c : ℝ) : IsOpen (foldTarget k c) :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_ne_fun continuous_snd continuous_const)

theorem mem_polarCoord_source {p : ℝ × ℝ} (hp : p ∈ foldTarget k c) (h : k ≤ p.1) :
    (p.1 - k, p.2 - c) ∈ polarCoord.source := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl (by simp [h])
  · rcases hp with hp | hp
    · exact Or.inl (by simp [hp])
    · exact Or.inr (by simpa [sub_eq_zero] using hp)

theorem polarCoord_snd_of_lt {p : ℝ × ℝ} (h : k < p.1) :
    (polarCoord (p.1 - k, p.2 - c)).2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have := (Complex.abs_arg_lt_pi_div_two_iff (z := Complex.equivRealProd.symm (p.1 - k, p.2 - c))).2
    (Or.inl (by simpa using h))
  simp only [polarCoord_apply]
  exact ⟨by linarith [neg_abs_le (Complex.arg (Complex.equivRealProd.symm (p.1 - k, p.2 - c)))],
    lt_of_le_of_lt (le_abs_self _) this⟩

theorem continuousOn_foldInv (k c : ℝ) : ContinuousOn (foldInv k c) (foldTarget k c) := by
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro p ⟨hp, hfr⟩
    have h1 : p.1 = k := frontier_le_subset_eq continuous_fst continuous_const hfr
    have h2 : p.2 ≠ c := by rcases hp with hp | hp <;> [exact absurd h1 hp.ne'; exact hp]
    simp only [h1, sub_self]
    rcases h2.lt_or_gt with h2 | h2
    · rw [if_pos h2]
      have hr : (0 : ℝ) < c - p.2 := by linarith
      have : Complex.equivRealProd.symm (0, p.2 - c) = ((c - p.2 : ℝ) : ℂ) * (-Complex.I) := by
        apply Complex.ext <;> simp
      simp only [polarCoord_apply, this, Complex.arg_real_mul _ hr, Complex.arg_neg_I]
      ext
      · simp [h1]
      · simp only
        rw [show (0 : ℝ) ^ 2 + (p.2 - c) ^ 2 = (c - p.2) ^ 2 by ring, Real.sqrt_sq hr.le]
        ring
    · rw [if_neg h2.not_gt]
      have hr : (0 : ℝ) < p.2 - c := by linarith
      have : Complex.equivRealProd.symm (0, p.2 - c) = ((p.2 - c : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      simp only [polarCoord_apply, this, Complex.arg_real_mul _ hr, Complex.arg_I]
      ext
      · simp only
        rw [show (π / 2 + π / 2) / π = 1 by field_simp; ring]
        ring
      · simp only
        rw [show (0 : ℝ) ^ 2 + (p.2 - c) ^ 2 = (p.2 - c) ^ 2 by ring, Real.sqrt_sq hr.le]
        ring
  · refine ContinuousOn.if ?_ continuousOn_id (Continuous.continuousOn (by fun_prop))
    rintro p ⟨⟨hp, hcl⟩, hfr⟩
    have h1 : p.1 ≤ k := by
      rwa [(isClosed_le continuous_fst continuous_const).closure_eq] at hcl
    have h2 : p.2 = c := frontier_lt_subset_eq continuous_snd continuous_const hfr
    rcases hp with hp | hp
    · exact absurd h1 hp.not_ge
    · exact absurd h2 hp
  · have hcl : closure {a : ℝ × ℝ | ¬a.1 ≤ k} ⊆ {a | k ≤ a.1} := by
      refine closure_minimal (fun a ha => le_of_lt (not_le.1 ha)) ?_
      exact isClosed_le continuous_const continuous_fst
    have hpc : ContinuousOn (fun p : ℝ × ℝ => polarCoord (p.1 - k, p.2 - c))
        (foldTarget k c ∩ closure {a | ¬a.1 ≤ k}) := by
      refine polarCoord.continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_
      rintro p ⟨hp, hp'⟩
      exact mem_polarCoord_source hp (hcl hp')
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuousOn_const.add
        (((continuous_snd.continuousOn.comp hpc (mapsTo_univ _ _)).add continuousOn_const).div_const _)
    · exact continuousOn_const.sub (continuous_fst.continuousOn.comp hpc (mapsTo_univ _ _))

theorem foldFun_mem_target {q : ℝ × ℝ} (hq : q ∈ foldSource c) :
    foldFun k c q ∈ foldTarget k c := by
  simp only [foldSource, mem_ofPred_eq] at hq
  by_cases h₁ : q.1 ≤ k
  · rw [foldFun_of_le h₁]; exact Or.inr hq.ne
  by_cases h₂ : q.1 < k + 1
  · rw [foldFun_of_mid (not_le.1 h₁) h₂.le]
    left
    have : 0 < sin (π * (q.1 - k)) := by
      apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos pi_pos (by linarith [not_le.1 h₁])
      · nlinarith [pi_pos]
    simp only
    nlinarith
  · rw [foldFun_of_ge (not_lt.1 h₂)]
    right; simp only; intro h; linarith

theorem foldInv_mem_source {p : ℝ × ℝ} (hp : p ∈ foldTarget k c) :
    foldInv k c p ∈ foldSource c := by
  simp only [foldSource, mem_ofPred_eq, foldInv]
  split_ifs with h₁ h₂
  · exact h₂
  · have : p.2 ≠ c := by rcases hp with hp | hp <;> [exact absurd h₁ hp.not_ge; exact hp]
    simp only
    have := lt_of_le_of_ne (not_lt.1 h₂) this.symm
    linarith
  · simp only
    have := (polarCoord.map_source (mem_polarCoord_source hp (le_of_lt (not_le.1 h₁)))).1
    simp only [mem_Ioi] at this
    linarith

theorem foldInv_foldFun {q : ℝ × ℝ} (hq : q ∈ foldSource c) : foldInv k c (foldFun k c q) = q := by
  simp only [foldSource, mem_ofPred_eq] at hq
  by_cases h₁ : q.1 ≤ k
  · rw [foldFun_of_le h₁, foldInv, if_pos h₁, if_pos hq]
  by_cases h₂ : q.1 < k + 1
  · have hk : k < q.1 := not_le.1 h₁
    rw [foldFun_of_mid hk h₂.le]
    have hr : 0 < c - q.2 := by linarith
    have hs : 0 < sin (π * (q.1 - k)) := by
      apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos pi_pos (by linarith)
      · nlinarith [pi_pos]
    have hx : ¬ (k + (c - q.2) * sin (π * (q.1 - k)) ≤ k) := by
      have := mul_pos hr hs; simp only [not_le]; linarith
    rw [foldInv, if_neg hx]
    set θ := π * (q.1 - k) - π / 2 with hθ
    have hmem : ((c - q.2), θ) ∈ polarCoord.target := by
      refine ⟨hr, ?_, ?_⟩
      · simp only [hθ]; nlinarith [pi_pos]
      · simp only [hθ]; nlinarith [pi_pos]
    have hsymm : polarCoord.symm ((c - q.2), θ) =
        ((k + (c - q.2) * sin (π * (q.1 - k)), c - (c - q.2) * cos (π * (q.1 - k))).1 - k,
         (k + (c - q.2) * sin (π * (q.1 - k)), c - (c - q.2) * cos (π * (q.1 - k))).2 - c) := by
      simp only [polarCoord_symm_apply, hθ, cos_sub_pi_div_two, sin_sub_pi_div_two]
      ext <;> simp
    rw [← hsymm, polarCoord.right_inv hmem]
    ext
    · simp only [hθ]; field_simp; ring
    · simp
  · rw [foldFun_of_ge (not_lt.1 h₂), foldInv, if_pos (by simp only; linarith),
      if_neg (by simp only; linarith)]
    ext <;> simp

theorem foldFun_foldInv {p : ℝ × ℝ} (hp : p ∈ foldTarget k c) : foldFun k c (foldInv k c p) = p := by
  by_cases h₁ : p.1 ≤ k
  · have hne : p.2 ≠ c := by rcases hp with hp | hp <;> [exact absurd h₁ hp.not_ge; exact hp]
    by_cases h₂ : p.2 < c
    · rw [foldInv, if_pos h₁, if_pos h₂, foldFun_of_le h₁]
    · rw [foldInv, if_pos h₁, if_neg h₂, foldFun_of_ge (by simp only; linarith)]
      ext <;> simp
  · have hk : k < p.1 := not_le.1 h₁
    have hsrc := mem_polarCoord_source hp hk.le
    have htgt := polarCoord.map_source hsrc
    set r := (polarCoord (p.1 - k, p.2 - c)).1 with hr
    set θ := (polarCoord (p.1 - k, p.2 - c)).2 with hθ
    have hθ' := polarCoord_snd_of_lt (c := c) hk
    rw [← hθ] at hθ'
    have hr0 : 0 < r := htgt.1
    rw [foldInv, if_neg h₁, ← hr, ← hθ]
    have e1 : k < k + (θ + π / 2) / π := by
      have : 0 < (θ + π / 2) / π := div_pos (by linarith [hθ'.1]) pi_pos
      linarith
    have e2 : k + (θ + π / 2) / π ≤ k + 1 := by
      have : (θ + π / 2) / π ≤ 1 := by
        rw [div_le_one pi_pos]; linarith [hθ'.2]
      linarith
    rw [foldFun_of_mid e1 e2]
    have hπ : π * (k + (θ + π / 2) / π - k) = θ + π / 2 := by field_simp; ring
    simp only [hπ, sub_sub_cancel, sin_add_pi_div_two, cos_add_pi_div_two]
    have hl := polarCoord.left_inv hsrc
    have h1 : r * cos θ = p.1 - k := by
      have := congrArg Prod.fst hl; simpa [hr, hθ] using this
    have h2 : r * sin θ = p.2 - c := by
      have := congrArg Prod.snd hl; simpa [hr, hθ] using this
    ext
    · simp only; linarith
    · simp only; linarith

/-- **The fold**, as an open partial homeomorphism of `ℝ × ℝ`. -/
def fold (k c : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := foldFun k c
  invFun := foldInv k c
  source := foldSource c
  target := foldTarget k c
  map_source' _ hq := foldFun_mem_target hq
  map_target' _ hp := foldInv_mem_source hp
  left_inv' _ hq := foldInv_foldFun hq
  right_inv' _ hp := foldFun_foldInv hp
  open_source := isOpen_foldSource c
  open_target := isOpen_foldTarget k c
  continuousOn_toFun := (continuous_foldFun k c).continuousOn
  continuousOn_invFun := continuousOn_foldInv k c

@[simp] theorem fold_apply (q : ℝ × ℝ) : fold k c q = foldFun k c q := rfl

@[simp] theorem fold_source : (fold k c).source = foldSource c := rfl

end

end Erdos910.Rudin


