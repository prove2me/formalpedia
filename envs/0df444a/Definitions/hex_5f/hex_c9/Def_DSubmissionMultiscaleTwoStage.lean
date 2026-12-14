-- Prove2me | Definitions.hex_5f.hex_c9.Def_DSubmissionMultiscaleTwoStage
-- name    : DSubmissionMultiscaleTwoStage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:33:13.721125+00:00
-- url     : https://prove2.me/theorems/5fc9bba7-a06b-5233-a675-1d121802db5c
-- title:
--   D module Submission.Multiscale.TwoStage
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics

set_option autoImplicit false

/-! # Two partial Walsh stages around a block-triangular chart

A partial Walsh along the axes `Q`, then a chart `e` that keeps the `Q`
coordinates and whose other coordinates ignore them, then a partial Walsh
along disjoint axes `P`. Together they are one partial Walsh along `P ∪ Q`
in the chart coordinates. The ingress tree supplies the `Q` stage and the
rectangle endpoint bundle the `P` stage. -/

namespace Multiscale.TwoStage
open OAI.PowerSaving.Binary Finset
open AdaptiveDFT.BundleFiberSemantics (entry)
noncomputable section

variable {k : ℕ}

theorem two_stage (P Q : ℕ → Bool) (hPQ : ∀ i, P i = true → Q i = false)
    (e : Bits k → Bits k)
    (hkeep : ∀ (x : Bits k) (i : Fin k), Q i.val = true → e x i = x i)
    (hdep : ∀ x x' : Bits k, (∀ i : Fin k, Q i.val = false → x i = x' i) →
      ∀ i : Fin k, Q i.val = false → e x i = e x' i)
    (z x0 : Bits k) :
    ∑ x : Bits k, entry P z (e x) * entry Q x x0 = entry (fun i => P i || Q i) z (e x0) := by
  classical
  let xs : Bits k := fun i => if Q i.val then z i else x0 i
  have hxs : ∀ i : Fin k, Q i.val = false → xs i = x0 i := fun i hi => by simp [xs, hi]
  have hxsQ : ∀ i : Fin k, Q i.val = true → xs i = z i := fun i hi => by simp [xs, hi]
  have hex := hdep xs x0 hxs
  rw [Finset.sum_eq_single xs]
  · unfold entry
    have hc2 : ∀ i : Fin k, Q i.val = false → x0 i = xs i := fun i hi => (hxs i hi).symm
    rw [if_pos hc2]
    have hiff : (∀ i : Fin k, P i.val = false → e xs i = z i) ↔
        (∀ i : Fin k, (P i.val || Q i.val) = false → e x0 i = z i) := by
      constructor
      · intro h i hi
        simp only [Bool.or_eq_false_iff] at hi
        rw [← hex i hi.2]; exact h i hi.1
      · intro h i hi
        cases hq : Q i.val
        · rw [hex i hq]; exact h i (by simp [hi, hq])
        · rw [hkeep xs i hq, hxsQ i hq]
    by_cases hc : ∀ i : Fin k, P i.val = false → e xs i = z i
    · rw [if_pos hc, if_pos (hiff.mp hc), ← sign_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases hp : P i.val
      · cases hq : Q i.val
        · simp [hp, hq]
        · simp [hp, hq, hkeep x0 i hq, hxsQ i hq]
      · have hq := hPQ _ hp
        simp [hp, hq, hex i hq]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), zero_mul]
  · intro x _ hx
    unfold entry
    by_cases h1 : ∀ i : Fin k, P i.val = false → e x i = z i
    · by_cases h2 : ∀ i : Fin k, Q i.val = false → x0 i = x i
      · exfalso; apply hx
        funext i
        cases hq : Q i.val
        · rw [hxs i hq]; exact (h2 i hq).symm
        · have hp : P i.val = false := by
            cases hp : P i.val
            · rfl
            · rw [hPQ _ hp] at hq; exact absurd hq (by simp)
          rw [hxsQ i hq, ← h1 i hp, hkeep x i hq]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The same composition with the Walsh stages read in the other order,
as on the destination side. -/
theorem two_stage_dst (P Q : ℕ → Bool) (hPQ : ∀ i, P i = true → Q i = false)
    (e : Bits k → Bits k)
    (hkeep : ∀ (x : Bits k) (i : Fin k), Q i.val = true → e x i = x i)
    (hdep : ∀ x x' : Bits k, (∀ i : Fin k, Q i.val = false → x i = x' i) →
      ∀ i : Fin k, Q i.val = false → e x i = e x' i)
    (y z : Bits k) :
    ∑ y' : Bits k, entry Q y y' * entry P (e y') z = entry (fun i => P i || Q i) (e y) z := by
  have hs : ∀ (p : ℕ → Bool) (a b : Bits k), entry p a b = entry p b a := fun p a b => by
    unfold entry
    congr 1
    · apply propext; constructor <;> intro h j hj <;> exact (h j hj).symm
    · simp_rw [mul_comm]
  rw [hs _ (e y) z, ← two_stage P Q hPQ e hkeep hdep z y]
  apply Finset.sum_congr rfl
  intro y' _
  rw [hs Q y y', hs P (e y') z, mul_comm]

end
end Multiscale.TwoStage


