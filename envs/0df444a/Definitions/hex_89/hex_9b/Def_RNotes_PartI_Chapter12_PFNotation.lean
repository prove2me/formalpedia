-- Prove2me | Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
-- name    : RNotes_PartI_Chapter12_PFNotation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:00:14.759921+00:00
-- url     : https://prove2.me/theorems/899b860d-c605-5a2c-aa1d-5f4db67d9224
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.PFNotation
-- statement:
--   Support module `RNotes.PartI.Chapter12.PFNotation` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.PFNotation of the rnote repository at 163a232e.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 12: shared notation for the partial-fraction entries

Andrews--Berndt, Ramanujan's Lost Notebook Part I, Chapter 12.

* `poch a q n` is the finite q-Pochhammer symbol `(a;q)_n = ∏_{k<n} (1 - a q^k)`
  (the audited upstream recursive symbol).
* `pinf a q` is `(a;q)_∞ = ∏_{k≥0} (1 - a q^k)`.
* `ramPhi q = φ(q) = ∑_{n ∈ ℤ} q^{n^2}` (book (1.1.6)).
* `ramPsi q = ψ(q) = ∑_{n ≥ 0} q^{n(n+1)/2}` (book (1.1.7)).
-/

namespace RNotes.PartI.Chapter12.PF

open RNotes
open Filter
open scoped Topology

/-- The finite q-Pochhammer symbol `(a;q)_n`. -/
abbrev poch (a q : ℂ) (n : ℕ) : ℂ := Upstream.finiteQPoch a q n

/-- The infinite q-Pochhammer product `(a;q)_∞`. -/
noncomputable abbrev pinf (a q : ℂ) : ℂ := qPochhammerInfinity a q

/-- Ramanujan's `φ(q) = ∑_{n=-∞}^{∞} q^{n^2}`. -/
noncomputable def ramPhi (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

/-- Ramanujan's `ψ(q) = ∑_{n=0}^{∞} q^{n(n+1)/2}`. -/
noncomputable def ramPsi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-! ## Small reusable lemmas -/

theorem summable_pow_mul_of_tendsto {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ → ℕ}
    (hk : ∀ n, n ≤ k n) {f : ℕ → ℂ} {L : ℂ} (hf : Tendsto f atTop (𝓝 L)) :
    Summable (fun n => q ^ (k n) * f n) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hf).exists_norm_le
  refine Summable.of_norm_bounded (g := fun n => C * ‖q‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) (fun n => ?_)
  rw [norm_mul, norm_pow, mul_comm]
  have h1 : ‖f n‖ ≤ C := hC _ ⟨n, rfl⟩
  have h2 : ‖q‖ ^ k n ≤ ‖q‖ ^ n := pow_le_pow_of_le_one (norm_nonneg q) hq.le (hk n)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
  exact mul_le_mul h1 h2 (by positivity) hC0

theorem poch_ne_zero_of (x Q : ℂ) (h : ∀ n : ℕ, 1 + x * Q ^ n ≠ 0) (n : ℕ) :
    poch (-x) Q n ≠ 0 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch, Upstream.finiteQPoch_succ]
    exact mul_ne_zero ih (by simpa [sub_eq_add_neg] using h n)

theorem pinf_ne_zero_of (x Q : ℂ) (hQ : ‖Q‖ < 1) (h : ∀ n : ℕ, 1 + x * Q ^ n ≠ 0) :
    pinf (-x) Q ≠ 0 :=
  qPochhammerInfinity_ne_zero _ Q hQ (fun n => by
    simpa [qPochhammerFactor, sub_eq_add_neg] using h n)

end RNotes.PartI.Chapter12.PF


