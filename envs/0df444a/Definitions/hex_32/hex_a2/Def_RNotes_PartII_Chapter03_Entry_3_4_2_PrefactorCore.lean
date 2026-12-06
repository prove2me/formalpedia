-- Prove2me | Definitions.hex_32.hex_a2.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorCore
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:53.938991+00:00
-- url     : https://prove2.me/theorems/32a26792-5fa3-5d86-95eb-801dda2545ee
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_PrefactorCore
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_PrefactorCore` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_PrefactorCore of the rnote repository at 10f18208.

import Definitions.hex_67.hex_43.Def_RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauConvergence

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exploratory finite prefactor core

This file records the candidate product block originally extracted while
searching for the normalized Watson bridge.  The convergence theorems below
are correct for that explicitly defined block, but a later coefficient audit
showed that the block is not yet an exact factor of the specialized Watson
identity: a nontrivial transport factor is still missing.

There is also an important coordinate distinction.  In the normalized
deformation terms, `t` is fixed (`t=-τ`), whereas the raw homogeneous Watson
coordinate is `t*Q^N`.  Therefore the theorem obtained by substituting
`centeredHomogeneousParameter q τ N` into this candidate core is not the
prefactor limit needed by the capstone.  These declarations remain useful as
analytic infrastructure, but they must not be used as the normalization
bridge without a new exact coefficient factorization.

The Entry 3.4.2 Bailey parameter is `A₂ = a²Q` (shifted by Q relative to
Entry 3.4.1's `A = a²`).
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-- An exploratory finite product block for Entry 3.4.2.
This parallels Entry 3.4.1's `finiteBaileyPrefactorCore` but is not currently
claimed to be the exact normalized Watson prefactor.

At `t = 0`: the factors `(A₂Qt; Q)_N = (0;Q)_N = 1` and
`(-aqt; Q)_N = (0;Q)_N = 1` vanish, and the remaining factors diverge.

At generic `t ≠ 0`: all factors are finite and nonzero (for generic a,q). -/
noncomputable def finiteBaileyPrefactorCore342
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (q / a) Q N *
      Upstream.finiteQPoch (Q / a) Q N *
      Upstream.finiteQPoch (A₂ * Q * t) Q N *
      Upstream.finiteQPoch (-a * q) Q N /
    (Upstream.finiteQPoch (A₂ * Q) Q N *
      Upstream.finiteQPoch (Q / A₂) Q N *
      Upstream.finiteQPoch q Q N *
      Upstream.finiteQPoch (-a * q * t) Q N)

/-- At `t = 0`, the Entry 3.4.2 prefactor core reduces to a ratio of
four t-independent finite q-Pochhammer products.  This is the divergent
endpoint prefactor. -/
theorem finiteQPoch_zero_eq_one (Q : ℂ) (N : ℕ) :
    Upstream.finiteQPoch 0 Q N = 1 := by
  induction N with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih => simp [Upstream.finiteQPoch_succ, ih]

theorem finiteBaileyPrefactorCore342_at_zero
    (a q : ℂ) (N : ℕ) :
    finiteBaileyPrefactorCore342 a q 0 N =
      let Q := q ^ 2
      let A₂ := a ^ 2 * Q
      Upstream.finiteQPoch (q / a) Q N *
          Upstream.finiteQPoch (Q / a) Q N *
          Upstream.finiteQPoch (-a * q) Q N /
        (Upstream.finiteQPoch (A₂ * Q) Q N *
          Upstream.finiteQPoch (Q / A₂) Q N *
          Upstream.finiteQPoch q Q N) := by
  unfold finiteBaileyPrefactorCore342
  simp only [mul_zero, zero_mul, finiteQPoch_zero_eq_one, one_mul, mul_one, div_one]

/-- The t-dependent correction factor in the prefactor:
the ratio of the generic-τ prefactor to the endpoint prefactor.
This involves ONLY the two t-dependent finite products. -/
noncomputable def prefactorTauCorrection
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (A₂ * Q * t) Q N /
    Upstream.finiteQPoch (-a * q * t) Q N

/-- The prefactor correction at `t = 0` is `1`. -/
@[simp] theorem prefactorTauCorrection_zero
    (a q : ℂ) (N : ℕ) :
    prefactorTauCorrection a q 0 N = 1 := by
  unfold prefactorTauCorrection
  simp only [mul_zero, zero_mul, finiteQPoch_zero_eq_one, div_one]


/-- The prefactor τ-correction converges to 1 as `N → ∞` at fixed τ,
since both `(A₂Qt_N; Q)_N` and `(-aqt_N; Q)_N` have parameters that
tend to 0 (because `t_N = -τQ^N → 0`). -/
theorem tendsto_prefactorTauCorrection_one
    (a q τ : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Tendsto
      (fun M : ℕ => prefactorTauCorrection a q
        (centeredHomogeneousParameter q τ M) N)
      atTop (𝓝 1) := by
  have hparam := tendsto_centeredHomogeneousParameter_zero q τ hq
  have hA₂ : Continuous (fun x : ℂ =>
      Upstream.finiteQPoch (a ^ 2 * (q ^ 2) * (q ^ 2) * x) (q ^ 2) N) :=
    (continuous_finiteQPoch_parameter (q ^ 2) N).comp (continuous_const.mul continuous_id)
  have haq : Continuous (fun x : ℂ =>
      Upstream.finiteQPoch (-a * q * x) (q ^ 2) N) :=
    (continuous_finiteQPoch_parameter (q ^ 2) N).comp (continuous_const.mul continuous_id)
  have hnum : Tendsto
      (fun M => Upstream.finiteQPoch
        (a ^ 2 * (q ^ 2) * (q ^ 2) * centeredHomogeneousParameter q τ M) (q ^ 2) N)
      atTop (𝓝 1) := by
    have := hA₂.continuousAt.tendsto.comp hparam
    simp only [Function.comp_def, mul_zero, finiteQPoch_zero_eq_one] at this
    exact this
  have hden : Tendsto
      (fun M => Upstream.finiteQPoch
        (-a * q * centeredHomogeneousParameter q τ M) (q ^ 2) N)
      atTop (𝓝 1) := by
    have := haq.continuousAt.tendsto.comp hparam
    simp only [Function.comp_def, mul_zero, finiteQPoch_zero_eq_one] at this
    exact this
  show Tendsto (fun M => prefactorTauCorrection a q
    (centeredHomogeneousParameter q τ M) N) atTop (𝓝 1)
  rw [show (1 : ℂ) = 1 / 1 from (div_one 1).symm]
  exact (hnum.congr (fun _ => rfl)).div
    (hden.congr (fun _ => rfl)) one_ne_zero

end RNotes.PartII.Chapter03.Entry_3_4_2


