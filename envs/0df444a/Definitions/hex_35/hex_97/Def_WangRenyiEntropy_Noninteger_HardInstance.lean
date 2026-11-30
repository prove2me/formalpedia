-- Prove2me | Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance
-- name    : WangRenyiEntropy_Noninteger_HardInstance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:37.869943+00:00
-- url     : https://prove2.me/theorems/35972293-15d1-4a19-b747-141233bdfd41
-- title:
--   Hard instance of Theorem 3.2: random laws $p(U)$, priors, and parameter choices
-- statement:
--   The hard instance and parameter choices of the proof of Theorem 3.2.
--
--   For integers $d,m,s$, a scale $t$ and a vector $U=(U_1,\dots,U_m)$, write $R_U=1-t\sum_iU_i$. The vector $p(U)\in\mathbb R^d$ (`hardVec`) is
--   $$p(U)=\big(tU_1,\dots,tU_m,\ \underbrace{R_U/s,\dots,R_U/s}_{s},\ 0,\dots,0\big)$$
--   when all $U_i\ge0$ and $R_U\ge1/2$, and the point mass $(1,0,\dots,0)$ otherwise. The prior `hardPrior` makes $U_1,\dots,U_m$ iid from a law $\nu$ on $[0,M]$, and `hardCountMixture` is the probability of a count vector $c\in\mathbb N^d$ when $U$ is drawn from a prior and then the counts are independent $\mathrm{Poi}(Mp_i(U))$.
--
--   Parameters: $(m,s)=(d-1,1)$ for $\alpha<1$ and $(\lfloor d/2\rfloor,\lfloor d/2\rfloor)$ otherwise; $K=\lceil4\log(ed)\rceil$; $R=(2+4\alpha)e^{|1-\alpha|/2}$;
--   $$t=\Big(m\mu+m^{1/\alpha}s^{1-1/\alpha}\Big(\frac{a_1-e^{8|1-\alpha|\varepsilon}a_0}{e^{8|1-\alpha|\varepsilon}-1}\Big)^{1/\alpha}\Big)^{-1},$$
--   where $\mu$ is the common mean and $a_b$ the $\alpha$-th moments of the two priors; the levels $h_b=\log(f_b)/(1-\alpha)$ with $f_b=mt^\alpha a_b+s^{1-\alpha}(1-mt\mu)^\alpha$; and the two error bounds of Conditions (1) and (2):
--   $$24mt^2+\frac{4(5/4)^{2\alpha}}{\theta_\alpha^2}\Big(\frac{mt^{2\alpha}}{s^{2-2\alpha}\varepsilon^2}+\frac{\alpha^24^{\max\{1-\alpha,0\}}mt^2}{\varepsilon^2}\Big),\qquad 4\big(24mt^2+2\sqrt{Mmt^2}\big)+2m(2eMtK)^K,$$
--   with $\theta_\alpha=\min\{|1-\alpha|,1\}/4$ (the second is twice a total-variation bound).
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 9-12 (proof of Theorem 3.2)

import Mathlib
import Definitions.hex_35.hex_81.Def_WangRenyiEntropy_Noninteger_MomentModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

namespace WangRenyiEntropy.Noninteger

/-- Remaining mass R_U = 1 - t Σ U_i of the hard instance (printed p.9). -/
def hardRemainder {m : ℕ} (t : ℝ) (U : Fin m → ℝ) : ℝ := 1 - t * ∑ i, U i

/-- The hard instance p(U) of Theorem 3.2 (printed p.9): coordinates t U_i for i < m,
R_U / s on the next s coordinates, zero afterwards, when U ≥ 0 and R_U ≥ 1/2;
otherwise the point mass at coordinate 0. -/
def hardVec (d m s : ℕ) (t : ℝ) (U : Fin m → ℝ) : Fin d → ℝ := fun i =>
  if (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U then
    (if h : (i : ℕ) < m then t * U ⟨i, h⟩
     else if (i : ℕ) < m + s then hardRemainder t U / s else 0)
  else (if (i : ℕ) = 0 then 1 else 0)

/-- Product prior: U_1, ..., U_m iid from ν. -/
def hardPrior {M : ℝ} (m : ℕ) (ν : BoundedLaw M) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => (ν.law : Measure ℝ)

/-- Mass at the count vector c of the Poissonized counts of p(U), mixed over U ~ π. -/
def hardCountMixture (d m s : ℕ) (t M : ℝ) (π : Measure (Fin m → ℝ)) (c : Fin d → ℕ) : ℝ≥0∞ :=
  ∫⁻ U, (Measure.pi fun i => poissonMeasure (Real.toNNReal (M * hardVec d m s t U i))) {c} ∂π

/-- Parameter choices of the proof of Theorem 3.2 (printed p.9). -/
def hardM (α : ℝ) (d : ℕ) : ℕ := if α < 1 then d - 1 else d / 2
def hardS (α : ℝ) (d : ℕ) : ℕ := if α < 1 then 1 else d / 2
def hardK (d : ℕ) : ℕ := Nat.ceil (4 * Real.log (Real.exp 1 * d))
def hardRatio (α : ℝ) : ℝ := (2 + 4 * α) * Real.exp (|1 - α| / 2)

/-- t = (m μ + m^{1/α} s^{1-1/α} ((a₁ - e^{8|1-α|ε} a₀)/(e^{8|1-α|ε} - 1))^{1/α})⁻¹,
where μ is the common mean and a_b the α-th moments. -/
def hardT (α : ℝ) (d : ℕ) (ε μ a₀ a₁ : ℝ) : ℝ :=
  ((hardM α d : ℝ) * μ + Real.rpow (hardM α d) (1 / α) * Real.rpow (hardS α d) (1 - 1 / α) *
    Real.rpow ((a₁ - Real.exp (8 * |1 - α| * ε) * a₀) / (Real.exp (8 * |1 - α| * ε) - 1)) (1 / α))⁻¹

/-- h_b = log(f_b)/(1-α), f_b = m t^α a_b + s^{1-α}(1 - m t μ)^α (printed p.10). -/
def hardLevel (α : ℝ) (m s : ℕ) (t μ a : ℝ) : ℝ :=
  Real.log (m * Real.rpow t α * a + Real.rpow s (1 - α) * Real.rpow (1 - m * t * μ) α) / (1 - α)

/-- Right side of the Condition (1) estimate (printed p.11). -/
def concBound (α : ℝ) (m s : ℕ) (t ε : ℝ) : ℝ :=
  24 * m * t ^ 2 + 4 * Real.rpow (5 / 4) (2 * α) / (min |1 - α| 1 / 4) ^ 2 *
    (m * Real.rpow t (2 * α) / (Real.rpow s (2 - 2 * α) * ε ^ 2) +
      α ^ 2 * Real.rpow 4 (max (1 - α) 0) * m * t ^ 2 / ε ^ 2)

/-- Twice the Condition (2) total-variation estimate (printed pp.11-12), in l1 form. -/
def tvBound (m K : ℕ) (t M : ℝ) : ℝ :=
  4 * (24 * m * t ^ 2 + 2 * Real.sqrt (M * m * t ^ 2)) +
    2 * m * (2 * Real.exp 1 * M * t * K) ^ K

end WangRenyiEntropy.Noninteger


