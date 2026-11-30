-- Prove2me | Definitions.hex_4f.hex_55.Def_BailOutVFIface
-- name    : BailOutVFIface
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:33.554131+00:00
-- url     : https://prove2.me/theorems/4f55d729-0eb4-58fd-a250-2a8265350854
-- title:
--   Exponential sums, affine extensions and Stieltjes discounting for the bail-out verification
-- statement:
--   Auxiliary definitions for the Itô-free verification argument of the bail-out dividend problem.
--
--   1. Exponential sums $\sum_{k=0}^N a_k e^{ky}$ and their image $\sum_k a_k(\psi(k)-q)e^{ky}$ under $\Gamma-q$, where $\psi$ is the Laplace exponent.
--   2. Affine-plus-exponential functions $\alpha y+\beta+\sum_k a_ke^{ky}$ and affine extensions beyond a level $M$ with slope $s$.
--   3. The right limit $A_{t+}$ of a path extended by $0$ on $(-\infty,0)$, and the discounted Stieltjes integrals $\int_{(s,\infty)}e^{-qt}\,dA_t$.
--   4. A constant controlling $|\Gamma D|$ by the $C^2$ norm of $D$.
--   5. The one-step property used in time-grid telescoping, and the event that the controlled reserve exceeds a level $C$ before time $T$.
--
--   These objects are shared by the proofs of the verification theorem and of Theorem 1.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Sections 4-5 (Theorem 1, Proposition 4)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

/-!
# VF interface: shared definitions for the Itô-free verification theorem (bail-out problem)

Only definitions live here (no theorems); module files `Solutions/VF_*.lean` import this file.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- exponential sum `∑_{k=0}^N a_k e^{k y}` -/
noncomputable def expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * Real.exp ((k : ℕ) * y)

/-- `(Γ - q)` applied to an exponential sum, via the Laplace exponent of the triplet:
`∑_k a_k (ψ(k) - q) e^{k y}` -/
noncomputable def expSumL (T : LevyTriplet) (q : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) * Real.exp ((k : ℕ) * y)

/-- affine function plus exponential sum: `α y + β + ∑_k a_k e^{k y}` -/
noncomputable def affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  α * y + β + expSum a y

/-- extension of `g` beyond `M` by an affine function of slope `s` -/
noncomputable def linExt (g : ℝ → ℝ) (M s : ℝ) (y : ℝ) : ℝ :=
  if y ≤ M then g y else g M + s * (y - M)

/-- the right-continuous version `A_{t+}` of a path `A : ℝ≥0 → ℝ` (extended by `0` on `t < 0`) -/
noncomputable def rlim (A : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  Function.rightLim (pathExt A) t

/-- discounted Stieltjes integral of `A` over a set `s ⊆ ℝ`: `∫_s e^{-qt} dA_t ∈ [0, ∞]` -/
noncomputable def discOn (q : ℝ) (A : ℝ≥0 → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in s, ENNReal.ofReal (Real.exp (-q * t)) ∂(pathMeasure A)

/-- generic constant bounding the generator by the `C²`-size of a function -/
noncomputable def genConst (T : LevyTriplet) : ℝ :=
  T.σ ^ 2 / 2 + |T.c| + 3 * (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal

/-- the one-step property used in the time-grid telescoping: for short steps `[s,t]`, indicator
`V` and position `Z ∈ [0, C]` known at time `s`,
`e^{-q(t-s)} E[V G(Z + X_t - X_s)] - E[V g(Z)] ≤ 2 ε (t - s)`. -/
def StepProp (Lv : SpectrallyNegativeLevy P 𝓕) (q C ε : ℝ) (g G : ℝ → ℝ) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (s t : ℝ≥0), s < t → (t : ℝ) - s < h₀ →
    ∀ (V Z : Ω → ℝ), Measurable[𝓕 s] V → Measurable[𝓕 s] Z →
      (∀ ω, V ω = 0 ∨ V ω = 1) → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) →
      Integrable (fun ω => V ω * G (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
      Real.exp (-(q * ((t : ℝ) - s))) *
          ∫ ω, V ω * G (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P -
        ∫ ω, V ω * g (Z ω) ∂P ≤ ((t : ℝ) - s) * (2 * ε)

/-- the event that the post-decision reserve exceeds `C` at some time in `[0, T]` -/
def exceedSet (Lv : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (π : Policy Ω) (T C : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ C < controlledRight Lv x π t ω}

end AvramDividend.BailOut.VF


