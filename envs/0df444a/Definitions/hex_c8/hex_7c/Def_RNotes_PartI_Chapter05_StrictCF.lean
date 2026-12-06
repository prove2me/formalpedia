-- Prove2me | Definitions.hex_c8.hex_7c.Def_RNotes_PartI_Chapter05_StrictCF
-- name    : RNotes_PartI_Chapter05_StrictCF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:36:46.41951+00:00
-- url     : https://prove2.me/theorems/c87c1e0f-b2fd-5061-bc9e-746cbcf2a997
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.StrictCF
-- statement:
--   Support module `RNotes.PartI.Chapter05.StrictCF` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.StrictCF of the rnote repository at 163a232e.

import Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Strict-disk continued fraction convergence

This file provides the basic finite bridge and convergence for continued fractions
with coefficients in a strict disk |c_j| ≤ r < 1/4.

Key results:
1. bp: the finite pair recurrence
2. tail: the tail approximants
3. limit: the actual limit
4. PQ_tendsto: convergence of P/Q to the limit
5. Q_ne_zero: denominator nonvanishing
6. periodic_data: periodic coefficient data
-/

namespace RNotes.PartI.Chapter05.StrictCF

open Filter Topology
open RNotes.PartI.Chapter05.ContinuedFractionDefs

/-- The step matrix applied to a vector. -/
def step (c : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (c * v.2, v.1 + v.2)

lemma step_linear (c u v : ℂ) (x y : ℂ × ℂ) :
    step c (u • x + v • y) =
      u • step c x + v • step c y := by
  apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring

lemma step_smul (c u : ℂ) (x : ℂ × ℂ) :
    step c (u • x) = u • step c x := by
  apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring

/-- Run the step n times starting from k. -/
def run (b : ℕ → ℂ) (k : ℕ) : ℕ → (ℂ × ℂ) → (ℂ × ℂ)
  | 0, v => v
  | n+1, v => step (b k) (run b (k+1) n v)

/-- The finite pair at position k after n steps. -/
def bp (b : ℕ → ℂ) (k n : ℕ) : ℂ × ℂ :=
  run b k n (0,1)

lemma bp_zero (b : ℕ → ℂ) (k : ℕ) : bp b k 0 = (0,1) := rfl
lemma bp_one (b : ℕ → ℂ) (k : ℕ) : bp b k 1 = (b k,1) := by
  simp [bp,run,step]
lemma bp_succ (b : ℕ → ℂ) (k n : ℕ) :
    bp b k (n+1) = step (b k) (bp b (k+1) n) := rfl

/-- The recurrence relation for bp. -/
lemma bp_rec (b : ℕ → ℂ) (k n : ℕ) :
    bp b k (n+2) = bp b k (n+1) + b (k+n+1) • bp b k n := by
  induction n generalizing k with
  | zero =>
    rw [show 0+2=2 by decide, show 0+1=1 by decide]
    rw [show (2:ℕ)=1+1 by decide, bp_succ, bp_one, bp_one, bp_zero]
    apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring
  | succ n ih =>
    change step (b k) (bp b (k+1) (n+2)) =
      step (b k) (bp b (k+1) (n+1)) +
        b (k+(n+1)+1) • step (b k) (bp b (k+1) n)
    rw [ih (k+1)]
    rw [show k+1+n+1=k+(n+1)+1 by omega]
    simpa only [one_smul] using
      step_linear (b k) 1 (b (k+(n+1)+1))
        (bp b (k+1) (n+1)) (bp b (k+1) n)

/-- The bp pair equals the canonical P,Q. -/
lemma bp_eq_PQ (b : ℕ → ℂ) (n : ℕ) :
    bp b 1 n = (P b n,Q b n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [bp_one,P,Q]
  | more n hn hn1 =>
    rw [bp_rec,hn,hn1]
    rw [show 1+n+1=n+2 by omega]
    apply Prod.ext
    · simp [P,cfP_succ_succ,smul_eq_mul]
    · simp [Q,cfQ_succ_succ,smul_eq_mul]

/-- The tail approximant. -/
noncomputable def tail (b : ℕ → ℂ) (k n : ℕ) : ℂ :=
  (bp b k n).1 / (bp b k n).2

/-- Elements in the half-disk have denominator bounded away from zero. -/
lemma half_den (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    (1/2 : ℝ) ≤ ‖1+z‖ := by
  have h := norm_sub_le (1+z) z
  rw [add_sub_cancel_right,norm_one] at h
  linarith

lemma half_den_ne (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1+z ≠ 0 := by
  intro h
  have := half_den z hz
  rw [h,norm_zero] at this
  norm_num at this

/-- Algebraic step for the tail. -/
lemma tail_step_algebra (b : ℕ → ℂ) (k n : ℕ)
    (hd : (bp b (k+1) n).2 ≠ 0)
    (hz : 1+tail b (k+1) n ≠ 0) :
    (bp b k (n+1)).2 ≠ 0 ∧
      tail b k (n+1) = b k/(1+tail b (k+1) n) := by
  let p := bp b (k+1) n
  have he : p.1+p.2 = (1+p.1/p.2)*p.2 := by
    field_simp [show p.2 ≠ 0 from hd] <;> ring
  have hf : 1+p.1/p.2 ≠ 0 := hz
  constructor
  · change p.1+p.2 ≠ 0
    rw [he]
    exact mul_ne_zero hf hd
  · change b k*p.2/(p.1+p.2) = b k/(1+p.1/p.2)
    rw [he]
    have hp2 : p.2 ≠ 0 := hd
    symm
    apply (eq_div_iff (mul_ne_zero hf hp2)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hf]

/-- Regularity and bounds for the tail. -/
lemma tail_regular (b : ℕ → ℂ) (r : ℝ)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    ∀ n k, 1 ≤ k →
      (bp b k n).2 ≠ 0 ∧ ‖tail b k n‖ ≤ 1/2 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp [bp_zero,tail]
  | succ n ih =>
    intro k hk
    obtain ⟨hd,hsmall⟩ := ih (k+1) (by omega)
    obtain ⟨hden,hval⟩ := tail_step_algebra b k n hd
      (half_den_ne _ hsmall)
    refine ⟨hden,?_⟩
    rw [hval,norm_div]
    have hlow := half_den (tail b (k+1) n) hsmall
    apply (div_le_iff₀ (show 0 < ‖1+tail b (k+1) n‖ by linarith)).2
    linarith [hb k hk]

/-- The tail recurrence. -/
lemma tail_rec (b : ℕ → ℂ) (r : ℝ)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r)
    (k n : ℕ) (hk : 1 ≤ k) :
    tail b k (n+1) = b k/(1+tail b (k+1) n) := by
  obtain ⟨hd,hs⟩ := tail_regular b r hr hb n (k+1) (by omega)
  exact (tail_step_algebra b k n hd (half_den_ne _ hs)).2

/-- Contraction for the step map. -/
lemma step_contract (c x y : ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hc : ‖c‖ ≤ r)
    (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    ‖c/(1+x)-c/(1+y)‖ ≤ 4*r*‖x-y‖ := by
  have hx' := half_den x hx
  have hy' := half_den y hy
  have he : c/(1+x)-c/(1+y) =
      c*(y-x)/((1+x)*(1+y)) := by
    field_simp [half_den_ne x hx,half_den_ne y hy] <;> ring
  rw [he,norm_div,norm_mul,norm_mul,norm_sub_rev]
  have hd : (1/4 : ℝ) ≤ ‖1+x‖*‖1+y‖ := by
    nlinarith [mul_nonneg (show 0 ≤ ‖1+x‖-1/2 by linarith)
      (show 0 ≤ ‖1+y‖-1/2 by linarith)]
  have h0 : 0 < ‖1+x‖*‖1+y‖ := by linarith
  apply (div_le_iff₀ h0).2
  calc
    ‖c‖*‖x-y‖ ≤ r*‖x-y‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = (4*r*‖x-y‖)*(1/4) := by ring
    _ ≤ (4*r*‖x-y‖)*(‖1+x‖*‖1+y‖) :=
      mul_le_mul_of_nonneg_left hd (by positivity)

/-- Difference bound for the tail. -/
lemma tail_diff (b : ℕ → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    ∀ n k, 1 ≤ k →
      ‖tail b k (n+1)-tail b k n‖ ≤ (1/2)*(4*r)^n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h := (tail_regular b r hr hb 1 k hk).2
    simpa [tail,bp_zero] using h
  | succ n ih =>
    intro k hk
    rw [tail_rec b r hr hb k (n+1) hk,tail_rec b r hr hb k n hk]
    calc
      _ ≤ 4*r*‖tail b (k+1) (n+1)-tail b (k+1) n‖ :=
        step_contract _ _ _ r hr0 (hb k hk)
          (tail_regular b r hr hb (n+1) (k+1) (by omega)).2
          (tail_regular b r hr hb n (k+1) (by omega)).2
      _ ≤ 4*r*((1/2)*(4*r)^n) :=
        mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (by positivity)
      _ = (1/2)*(4*r)^(n+1) := by rw [pow_succ]; ring

/-- The actual limit. -/
noncomputable def limit (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  limUnder atTop (tail b k)

/-- Specification of the limit. -/
theorem limit_spec (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (tail b k) atTop (𝓝 (limit b k)) ∧
      ‖limit b k‖ ≤ 1/2 := by
  have hC : CauchySeq (tail b k) := by
    refine cauchySeq_of_le_geometric (4*r) (1/2) (by linarith) ?_
    intro n
    rw [dist_eq_norm,norm_sub_rev]
    exact tail_diff b r hr0 hr hb n k hk
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  have hlim : limit b k = x := hx.limUnder_eq
  rw [hlim]
  refine ⟨hx,?_⟩
  apply le_of_tendsto_of_tendsto hx.norm tendsto_const_nhds
  filter_upwards with n
  exact (tail_regular b r hr hb n k hk).2

/-- The limit satisfies the recurrence. -/
theorem limit_rec (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    limit b k = b k/(1+limit b (k+1)) := by
  obtain ⟨h1,_⟩ := limit_spec b r hr0 hr hb k hk
  obtain ⟨h2,hsmall⟩ := limit_spec b r hr0 hr hb (k+1) (by omega)
  have ht : Tendsto (fun n => b k/(1+tail b (k+1) n))
      atTop (𝓝 (b k/(1+limit b (k+1)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h2)
      (half_den_ne _ hsmall)
  have he : (fun n => tail b k (n+1)) =
      (fun n => b k/(1+tail b (k+1) n)) := by
    funext n
    exact tail_rec b r hr hb k n hk
  rw [← he] at ht
  exact tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat 1)) ht

/-- Convergence of P/Q to the limit. -/
theorem PQ_tendsto (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    Tendsto (fun n => P b n/Q b n) atTop (𝓝 (limit b 1)) := by
  have he : (fun n => P b n/Q b n) = tail b 1 := by
    funext n
    unfold tail
    rw [bp_eq_PQ]
  rw [he]
  exact (limit_spec b r hr0 hr hb 1 (by decide)).1

/-- The denominator Q never vanishes. -/
theorem Q_ne_zero (b : ℕ → ℂ) (r : ℝ) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (n : ℕ) : Q b n ≠ 0 := by
  have h := (tail_regular b r hr hb n 1 (by decide)).1
  rw [bp_eq_PQ] at h
  exact h

end RNotes.PartI.Chapter05.StrictCF


