-- Prove2me | Definitions.hex_cc.hex_de.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorLimit
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:34:47.17806+00:00
-- url     : https://prove2.me/theorems/ccdee572-207b-5e56-beb9-72d374c8f266
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_PrefactorLimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_PrefactorLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_PrefactorLimit of the rnote repository at 10f18208.

import Definitions.hex_32.hex_a2.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorCore

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: limits of the exploratory prefactor core

The explicitly defined candidate core in `PrefactorCore.lean` converges to an
explicit ratio of six infinite q-Pochhammer products.  This is an analytic
statement about that block, not yet the prefactor limit of the normalized
Watson identity: the exact coefficient audit found a missing transport
factor and distinguished fixed normalized `t=-τ` from the raw coordinate
`(-τ)Q^N`.

This file also proves the "coupled" finite product convergence
`(c Q^N; Q)_N → 1` needed for the τ-correction at the same index.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## Shifted infinite product tail convergence -/

/-- The shifted infinite q-Pochhammer tail `(c Q^M; Q)_∞` tends to 1 as
`M → ∞`, because it equals `(c;Q)_∞ / (c;Q)_M` and the denominator
converges to the numerator. -/
theorem tendsto_qPochhammerInfinity_shifted_one
    (c Q : ℂ) (hQ : ‖Q‖ < 1) (hinf : qPochhammerInfinity c Q ≠ 0) :
    Tendsto (fun M : ℕ => qPochhammerInfinity (c * Q ^ M) Q)
      atTop (𝓝 1) := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift c Q hQ
  have hdiv : ∀ M : ℕ, qPochhammerInfinity (c * Q ^ M) Q =
      qPochhammerInfinity c Q / Upstream.finiteQPoch c Q M := by
    intro M
    have hne : Upstream.finiteQPoch c Q M ≠ 0 := by
      intro h; apply hinf; rw [hsplit M, h, zero_mul]
    rw [eq_div_iff hne, mul_comm]
    exact (hsplit M).symm
  simp_rw [hdiv]
  rw [show (1 : ℂ) = qPochhammerInfinity c Q / qPochhammerInfinity c Q
    from (div_self hinf).symm]
  exact tendsto_const_nhds.div (tendsto_finiteQPoch_atTop c Q hQ) hinf

/-- The coupled finite product `(c Q^N; Q)_N` tends to 1 as `N → ∞`.
Both the starting parameter and the product length grow together. -/
theorem tendsto_finiteQPoch_coupled_one
    (c Q : ℂ) (hQ : ‖Q‖ < 1) (hinf : qPochhammerInfinity c Q ≠ 0) :
    Tendsto (fun N : ℕ => Upstream.finiteQPoch (c * Q ^ N) Q N)
      atTop (𝓝 1) := by
  have hone := tendsto_qPochhammerInfinity_shifted_one c Q hQ hinf
  have h2N : Tendsto (fun N : ℕ => (2 * N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone
      (fun a b h => Nat.mul_le_mul_left 2 h)
      (fun n => ⟨n, by omega⟩)
  have htwo : Tendsto (fun N : ℕ =>
      qPochhammerInfinity (c * Q ^ (2 * N)) Q) atTop (𝓝 1) := by
    exact hone.comp h2N
  have hsplit : ∀ N : ℕ,
      qPochhammerInfinity (c * Q ^ N) Q =
        Upstream.finiteQPoch (c * Q ^ N) Q N *
          qPochhammerInfinity (c * Q ^ (2 * N)) Q := by
    intro N
    have h := qPochhammerInfinity_eq_finite_mul_shift (c * Q ^ N) Q hQ N
    rwa [show c * Q ^ N * Q ^ N = c * Q ^ (2 * N) by
      rw [mul_assoc, ← pow_add]; congr 1; ring] at h
  have hne : ∀ᶠ N : ℕ in atTop,
      qPochhammerInfinity (c * Q ^ (2 * N)) Q ≠ 0 :=
    htwo.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hdiv : ∀ᶠ N : ℕ in atTop,
      Upstream.finiteQPoch (c * Q ^ N) Q N =
        qPochhammerInfinity (c * Q ^ N) Q /
          qPochhammerInfinity (c * Q ^ (2 * N)) Q := by
    filter_upwards [hne] with N hN
    rw [hsplit N, mul_div_cancel_right₀ _ hN]
  rw [show (1 : ℂ) = 1 / 1 from (div_one 1).symm]
  exact (hone.div htwo one_ne_zero).congr'
    (hdiv.mono fun N h => h.symm)

/-! ## The infinite product prefactor limit -/

/-- The infinite product ratio that the finite prefactor converges to. -/
noncomputable def baileyPrefactorLimit342 (a q : ℂ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  qPochhammerInfinity (q / a) Q *
      qPochhammerInfinity (Q / a) Q *
      qPochhammerInfinity (-a * q) Q /
    (qPochhammerInfinity (A₂ * Q) Q *
      qPochhammerInfinity (Q / A₂) Q *
      qPochhammerInfinity q Q)

/-- Nonvanishing conditions for the Entry 3.4.2 prefactor denominator. -/
def PrefactorDenominatorAdmissible342 (a q : ℂ) : Prop :=
  qPochhammerInfinity (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (q ^ 2 / (a ^ 2 * q ^ 2)) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity q (q ^ 2) ≠ 0

/-- The t-independent part of the finite prefactor converges to the
infinite product limit as `N → ∞`. -/
theorem tendsto_finiteBaileyPrefactorCore342_at_zero
    (a q : ℂ) (hqn : ‖q‖ < 1)
    (hden : PrefactorDenominatorAdmissible342 a q) :
    Tendsto (fun N : ℕ => finiteBaileyPrefactorCore342 a q 0 N)
      atTop (𝓝 (baileyPrefactorLimit342 a q)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  obtain ⟨hA₂Q, hQ_A₂, hqprod⟩ := hden
  unfold finiteBaileyPrefactorCore342 baileyPrefactorLimit342
  simp only [mul_zero, zero_mul, finiteQPoch_zero_eq_one,
    one_mul, mul_one, div_one]
  exact (((tendsto_finiteQPoch_atTop (q / a) (q ^ 2) hQ).mul
      (tendsto_finiteQPoch_atTop (q ^ 2 / a) (q ^ 2) hQ)).mul
      (tendsto_finiteQPoch_atTop (-a * q) (q ^ 2) hQ)).div
    (((tendsto_finiteQPoch_atTop (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) hQ).mul
      (tendsto_finiteQPoch_atTop (q ^ 2 / (a ^ 2 * q ^ 2)) (q ^ 2) hQ)).mul
      (tendsto_finiteQPoch_atTop q (q ^ 2) hQ))
    (mul_ne_zero (mul_ne_zero hA₂Q hQ_A₂) hqprod)

/-- Substitution of the raw homogeneous coordinate into the exploratory core
converges to the same infinite product limit.  This is not the fixed-`t`
normalization required by the capstone.  The correction involves coupled
`(c Q^N; Q)_N` factors, each tending to 1 by
`tendsto_finiteQPoch_coupled_one`. -/
theorem tendsto_finiteBaileyPrefactorCore342_genericTau
    (a q τ : ℂ) (hqn : ‖q‖ < 1)
    (hden : PrefactorDenominatorAdmissible342 a q)
    (hinfA : qPochhammerInfinity (a ^ 2 * q ^ 2 * q ^ 2 * (-τ)) (q ^ 2) ≠ 0)
    (hinfaq : qPochhammerInfinity (-a * q * (-τ)) (q ^ 2) ≠ 0) :
    Tendsto (fun N : ℕ => finiteBaileyPrefactorCore342 a q
      (centeredHomogeneousParameter q τ N) N)
      atTop (𝓝 (baileyPrefactorLimit342 a q)) := by
  have hat0 := tendsto_finiteBaileyPrefactorCore342_at_zero a q hqn hden
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hcorr : ∀ N : ℕ,
      finiteBaileyPrefactorCore342 a q
        (centeredHomogeneousParameter q τ N) N =
      finiteBaileyPrefactorCore342 a q 0 N *
        prefactorTauCorrection a q
          (centeredHomogeneousParameter q τ N) N := by
    intro N
    unfold finiteBaileyPrefactorCore342 prefactorTauCorrection
    simp only [mul_zero, zero_mul, finiteQPoch_zero_eq_one, one_mul,
      mul_one, div_one]
    ring
  simp_rw [hcorr]
  have hcorrTau : Tendsto (fun N : ℕ => prefactorTauCorrection a q
      (centeredHomogeneousParameter q τ N) N) atTop (𝓝 1) := by
    unfold prefactorTauCorrection centeredHomogeneousParameter
    show Tendsto (fun N =>
      Upstream.finiteQPoch (a ^ 2 * (q ^ 2) * (q ^ 2) * (-τ * (q ^ 2) ^ N))
        (q ^ 2) N /
      Upstream.finiteQPoch (-a * q * (-τ * (q ^ 2) ^ N)) (q ^ 2) N)
      atTop (𝓝 1)
    have hnum : Tendsto (fun N =>
        Upstream.finiteQPoch
          (a ^ 2 * q ^ 2 * q ^ 2 * (-τ) * (q ^ 2) ^ N) (q ^ 2) N)
        atTop (𝓝 1) :=
      (tendsto_finiteQPoch_coupled_one
        (a ^ 2 * q ^ 2 * q ^ 2 * (-τ)) (q ^ 2) hQ hinfA).congr
        (fun N => by ring_nf)
    have hden : Tendsto (fun N =>
        Upstream.finiteQPoch
          (-a * q * (-τ) * (q ^ 2) ^ N) (q ^ 2) N)
        atTop (𝓝 1) :=
      (tendsto_finiteQPoch_coupled_one
        (-a * q * (-τ)) (q ^ 2) hQ hinfaq).congr
        (fun N => by ring_nf)
    rw [show (1 : ℂ) = 1 / 1 from (div_one 1).symm]
    exact (hnum.congr (fun N => by ring_nf)).div
      (hden.congr (fun N => by ring_nf)) one_ne_zero
  rw [show baileyPrefactorLimit342 a q =
    baileyPrefactorLimit342 a q * 1 from (mul_one _).symm]
  exact hat0.mul hcorrTau

end RNotes.PartII.Chapter03.Entry_3_4_2


