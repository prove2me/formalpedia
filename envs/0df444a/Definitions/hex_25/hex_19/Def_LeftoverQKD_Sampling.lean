-- Prove2me | Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
-- name    : LeftoverQKD_Sampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:58.944119+00:00
-- url     : https://prove2.me/theorems/25190935-8da9-5e39-b0c1-ce8ddd5a26be
-- title:
--   Random test subsets, the sampling-failure probability $\varepsilon_{\mathrm{pe}}(\nu)$ (15) and the hypergeometric CDF
-- statement:
--   Of $m=k+n$ rounds, a uniformly random $k$-subset $\Pi\subseteq[m]$ is the test sample and the other $n$ rounds are key rounds. For a binary pattern $z\in\{0,1\}^m$ (15)
--   $$\varepsilon_{\mathrm{pe}}(\nu)=\max_{z\in\{0,1\}^m}\Pr_\Pi\Big[\tfrac1k\textstyle\sum_{i\in\Pi}z_i<Q_{\mathrm{tol}}\ \text{and}\ \tfrac1n\sum_{i\notin\Pi}z_i\ge Q_{\mathrm{tol}}+\nu\Big].$$
--   $\mathrm{Hyper}(m,s,k)$ counts the sampled errors when $k$ positions are drawn without replacement from $m$ positions containing $s$ errors; $\Pr[\mathrm{Hyper}(m,s,k)\le a]$ is its distribution function.
--
--   **Formalization Note.** Rounds are `Fin (k + n)`, so $m=k+n$ by construction; $\Pi$ is uniform on the $k$-subsets (`KSub k n`). The error rates are real quotients; at $k=0$ or $n=0$ (not discussed by the paper) Lean's $x/0=0$ makes the rate $0$. The same event `failEvent` is used in $\varepsilon_{\mathrm{pe}}$, Proposition 9 and Lemma 12. Probabilities are in $[0,\infty]$ and the maximum is a supremum over the finitely many patterns. $\mathrm{Hyper}(m,s,k)$ is realised with the error positions $\{i<s\}$; by the symmetry of $\Pi$ its law does not depend on which $s$ positions carry the errors.
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Eqs. (13), (15), p. 10; Proposition 9, p. 22; Lemma 12, p. 24

import Mathlib

open scoped ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-!
# Random test subsets, the sampling-failure probability `ε_pe(ν)` and the hypergeometric CDF

Tan, Regula, Tomamichel, arXiv:2609.38306v1, Eqs. (13), (15), p. 10; Proposition 9, p. 22;
Lemma 12, p. 24.

* Of `m = k + n` rounds, a uniformly random `k`-subset `Π ⊆ [m]` is the test sample; the other `n`
  rounds are key rounds.
* For a binary pattern `z ∈ {0,1}^m`, the sampling-failure event is
  `(1/k) Σ_{i∈Π} z_i < Q_tol` and `(1/n) Σ_{i∉Π} z_i ≥ Q_tol + ν` (13).
* (15) `ε_pe(ν) = max_{z ∈ {0,1}^m} Pr_Π[(1/k) Σ_{i∈Π} z_i < Q_tol and (1/n) Σ_{i∉Π} z_i ≥ Q_tol + ν]`.
* `Hyper(m, s, k)` counts the sampled errors when `k` positions are drawn without replacement from
  `m` positions containing `s` errors; `Pr[Hyper(m, s, k) ≤ a]` is its CDF (Lemma 12).

**Formalization Note.** Rounds are `Fin (k + n)` (so `m = k + n` by construction) and a binary
pattern is `Fin (k + n) → Bool`. `Π` is uniform on the `k`-subsets (`KSub k n`). The error rates
are real quotients; at `k = 0` or `n = 0` Lean's `x / 0 = 0` gives the rate `0` (the paper fixes
`k, n` without discussing these cases; Lemma 12 assumes `k, n ≥ 1`). The same event `failEvent`
is used in `ε_pe` (15), in Proposition 9 and in Lemma 12. Probabilities are in `ℝ≥0∞`; the maximum
in (15) is a supremum over the finite set of patterns. `Hyper(m, s, k)` is realised with the `s`
error positions `{i : i < s}` (by symmetry of `Π` the law does not depend on which `s` positions).
-/

/-- The `k`-subsets of the `m = k + n` rounds. -/
abbrev KSub (k n : ℕ) : Type := {s : Finset (Fin (k + n)) // s.card = k}

instance (k n : ℕ) : Nonempty (KSub k n) :=
  let h : (Finset.powersetCard k (Finset.univ : Finset (Fin (k + n)))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simp)
  ⟨⟨h.choose, (Finset.mem_powersetCard.mp h.choose_spec).2⟩⟩

/-- The uniformly random `k`-subset `Π` of `[m]`. -/
noncomputable def uniformSubset (k n : ℕ) : PMF (KSub k n) :=
  PMF.uniformOfFintype (KSub k n)

/-- `Σ_{i ∈ s} z_i`: the number of errors of the pattern `z` in the rounds `s`. -/
def errCount {m : ℕ} (z : Fin m → Bool) (s : Finset (Fin m)) : ℕ :=
  (s.filter fun i => z i = true).card

/-- The sampling-failure event (13): `(1/k) Σ_{i∈Π} z_i < Q_tol` and
`(1/n) Σ_{i∉Π} z_i ≥ Q_tol + ν`. -/
def failEvent (k n : ℕ) (Qtol ν : ℝ) (z : Fin (k + n) → Bool) (tst : Finset (Fin (k + n))) :
    Prop :=
  (errCount z tst : ℝ) / k < Qtol ∧ Qtol + ν ≤ (errCount z tstᶜ : ℝ) / n

/-- `Pr_Π[failure]` for a fixed pattern `z`. -/
noncomputable def failProb (k n : ℕ) (Qtol ν : ℝ) (z : Fin (k + n) → Bool) : ℝ≥0∞ :=
  (uniformSubset k n).toOuterMeasure {tst | failEvent k n Qtol ν z tst.1}

/-- **(15)** `ε_pe(ν) = max_z Pr_Π[(1/k) Σ_{i∈Π} z_i < Q_tol ∧ (1/n) Σ_{i∉Π} z_i ≥ Q_tol + ν]`. -/
noncomputable def epsPe (k n : ℕ) (Qtol ν : ℝ) : ℝ≥0∞ :=
  ⨆ z : Fin (k + n) → Bool, failProb k n Qtol ν z

/-- `Pr[Hyper(m, s, k) ≤ a]`: the probability that a uniform `k`-subset of the `m = k + n` rounds
contains at most `a` of `s` marked rounds (the marked rounds are `{i : i < s}`). -/
noncomputable def hyperCDF (k n s a : ℕ) : ℝ≥0∞ :=
  (uniformSubset k n).toOuterMeasure {tst | (tst.1.filter fun i : Fin (k + n) => i.val < s).card ≤ a}

end LeftoverQKD


