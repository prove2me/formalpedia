-- Prove2me | Definitions.hex_ea.hex_97.Def_SpecBeyondKW_MomentEstimator
-- name    : SpecBeyondKW_MomentEstimator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:53.874576+00:00
-- url     : https://prove2.me/theorems/ea977032-68e5-5865-9cb5-04050477c523
-- title:
--   Moment observables and the sub-normalized moment estimator (Definitions 3.10, 5.5)
-- statement:
--   $O_k=\mathrm{avg}_{k\text{-cycles }\pi}P(\pi)$ on $(\mathbb C^d)^{\otimes m}$, and the joint law of the estimators $\hat p_{k}(\sigma)$ of Definition 5.5 for $\sigma=\Pi\rho\Pi$: $m\sim\mathrm{Binom}(n,\mathrm{tr}\,\sigma)$ copies survive $\{\Pi,I-\Pi\}$ in state $\tau^{\otimes m}$, $\tau=\sigma/\mathrm{tr}\,\sigma$; the commuting observables $O_k$ are measured jointly with outcomes $x_k$; $\hat p_k=\frac{m^{\downarrow k}}{n^{\downarrow k}}x_k$ if $m\ge k$, else $0$. By Eq. (11) this is $p^\#_{(k)}(\lambda)/n^{\downarrow k}$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Definitions 3.10 and 5.5, Remark 3.11, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_ff.hex_bc.Def_SpecBeyondKW_Spectral

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- The `k`-cycles of `S_m`: the permutations of cycle type `(k)` (one `k`-cycle, all other points
fixed); for `k = 1` the identity. -/
def kCycles (m k : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun π => if k = 1 then π = 1 else π.cycleType = {k}

/-- **The moment observable** `O_k = avg_{k-cycles π} P(π)` on `(ℂ^d)^{⊗m}` (Section 2.4, p. 14;
Section 3.6, p. 20), with the published permutation operators
`P(π)|i₁ … i_m⟩ = |i_{π⁻¹(1)} … i_{π⁻¹(m)}⟩` (`MixedCloning.Optimal.permMatrix`). For `k > m`
there is no `k`-cycle and the value is `0` (never used). -/
def momentObs (d m k : ℕ) : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
  (((kCycles m k).card : ℂ)⁻¹) • ∑ π ∈ kCycles m k, permMatrix (a := Fin d) m π

/-- **Joint law of the moment estimators for a sub-normalized state** (Definition 5.5, p. 40;
Definition 3.10 and Remark 3.11, p. 21), for the orders `ks i` (`i : Fin K`) estimated jointly
from the same copies. Given `n` copies of `ρ` and a projector `Π`, `σ = ΠρΠ`:
1. measure every copy with `{Π, I − Π}`; the number `m` of outcomes `Π` is `Binom(n, tr σ)` and
   the kept copies are in the state `τ^{⊗m}`, `τ = σ / tr σ`;
2. measure the commuting observables `O_{ks i}` on `τ^{⊗m}` jointly, i.e. the commuting spectral
   projectors `specProj (O_{ks i}) (x i)`, obtaining eigenvalues `x i` with probability
   `tr(Π_i specProj(O_{ks i}, x i) · τ^{⊗m})`;
3. return `p̂_{ks i}(σ) = (m^{↓k}/n^{↓k}) · x i` if `m ≥ k := ks i`, and `0` if `m < k`.

By Eq. (11) (quoted from [BOW19]) the eigenvalue of `O_k` on the weak-Schur-sampling block `λ` is
`p#_{(k)}(λ)/m^{↓k}`, so step 3 is Definition 5.5's output `p#_{(k)}(λ)/n^{↓k}`. When `tr σ = 0`
the binomial puts all mass on `m = 0`. -/
def momentLaw {d K : ℕ} (n : ℕ) (ks : Fin K → ℕ) (ρ P : Matrix (Fin d) (Fin d) ℂ) :
    Measure (Fin K → ℝ) :=
  let σ := P * ρ * P
  let t := rtr σ
  let τ := ((t : ℂ)⁻¹) • σ
  ∑ m ∈ Finset.range (n + 1),
    ENNReal.ofReal ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m)) •
      ∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod *
            tensorPower m τ)) •
          Measure.dirac (fun i => if ks i ≤ m then
            x i * (m.descFactorial (ks i) : ℝ) / (n.descFactorial (ks i) : ℝ) else 0)

end SpecBeyondKW


