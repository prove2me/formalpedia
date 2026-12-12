-- Prove2me | Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
-- name    : SymBoolFunc_AngularCount
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:29:07.654699+00:00
-- url     : https://prove2.me/theorems/096ace5a-2441-5fa4-b652-ff8b349198d9
-- title:
--   Proposition 5.8 data: circular distance, constants $C_T,C_A,C_B,C_h$, $J=2C_dM^2\ell$, and $N_{\rm all}(\theta)$
-- statement:
--   Objects of Sections 5.4–5.5.
--
--   - **`circDist z x`** $=|\arg(z/x)|$, the angular distance between two points of $\mathbb T$.
--   - **`circProj a`** $=\hat a=a/|a|$, the radial projection to $\mathbb T$.
--   - **`StandingConsts`**: a structure of four positive reals $C_T,C_A,C_B,C_h$.
--   - **`Jpar Λ_* n`** $=J=2C_dM^2\ell$.
--   - **`StandingBoundsHold K`**: the statement of Proposition 5.8 (*Standing bounds*) for given constants $K=(C_T,C_A,C_B,C_h)$. For large $\Lambda$ (eventually in $\Lambda_*$, then in $n$), every standing datum, central data $(y,P)$ with $d=\deg P$, working block $t$ (so $u=n-2t$) and short annihilator $A$ satisfy:
--     1. (a) $d\le C_dM^2\ell$, $\deg A<2d$, $2d\le J\le u_0/4<u/4$, and $\max(1,\log\|A\|_1)\le C_h\ell$;
--     2. (b) $T\le C_TM^2\ell^2/u\le\ell$, where $T$ is the total drift of $P$;
--     3. (c) for every $x\in\mathbb T$ and $s\ge0$, the number of roots $\lambda$ of $P$ (with multiplicity) with $|\arg(\hat\lambda/x)|\le s$ is at most $A_\theta s+B_\theta$, and the same holds for the reciprocals $1/\lambda$, where $A_\theta=C_AM^2\ell$, $B_\theta=C_BM\ell$;
--     4. for $a_1\le a_2$, the number of roots with angle in $[a_1,a_2]$ is at most $A_\theta(a_2-a_1)+2B_\theta$.
--   - **`sbLg`** $=\log C_d+3$ and **`sbCT`** $=4C_d(\log C_d+3)$, explicit values entering the drift constant $C_T$.
--   - **`standingConsts`**: constants $(C_T,C_A,C_B,C_h)$ for which `StandingBoundsHold` holds, chosen by Hilbert's $\varepsilon$-operator; the corresponding existence theorem (Proposition 5.8) guarantees that the property holds.
--   - **`Nall P θ`** $=N_{\rm all}(\theta)$, the number of roots of $P$, with multiplicity, of angle below $\theta$.
--
--   Proposition 5.8 collects the a priori bounds on the recurrence used in Sections 6–10: the size of the annihilator, the total drift and the angular density of the roots. The count $N_{\rm all}$ is the quantity bounded by Lemmas 8.1–8.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.4 (Lemma 5.7), Section 5.5 (Proposition 5.8 and the definition of $N_{\rm all}$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- The angular distance between two points of the unit circle. -/
noncomputable def circDist (z x : ℂ) : ℝ := |Complex.arg (z / x)|

/-- The radial projection `λ̂ = λ/|λ|` to the unit circle. -/
noncomputable def circProj (a : ℂ) : ℂ := a / (‖a‖ : ℂ)

/-- The absolute constants `C_T, C_A, C_B, C_h` of Proposition `prop:standing-bounds`. -/
structure StandingConsts where
  CT : ℝ
  CA : ℝ
  CB : ℝ
  Ch : ℝ
  CT_pos : 0 < CT
  CA_pos : 0 < CA
  CB_pos : 0 < CB
  Ch_pos : 0 < Ch

/-- The parameter `J = 2 C_d M² ℓ` of Proposition `prop:standing-bounds`(a). -/
noncomputable def Jpar (Λs : ℝ) (n : ℕ) : ℝ := 2 * CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n

/-- The statement of Proposition `prop:standing-bounds` for given constants. -/
def StandingBoundsHold (K : StandingConsts) : Prop :=
  ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
    (W : WorkingBlock C) (A : ShortAnnihilator C),
    -- (a)
    ((C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n ∧ A.A.natDegree < 2 * C.d ∧
      (2 * C.d : ℝ) ≤ Jpar Λs n ∧ Jpar Λs n ≤ uZero Λs n / 4 ∧ uZero Λs n / 4 < W.u / 4 ∧
      max 1 (Real.log (coeffL1Norm A.Ac)) ≤ K.Ch * ellOf n) ∧
    -- (b)
    (totalDrift C.Pc ≤ K.CT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ∧
      K.CT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ≤ ellOf n) ∧
    -- (c)
    (∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 ≤ s →
      ((C.Pc.roots.filter (fun a ↦ circDist (a / ‖a‖) x ≤ s)).card : ℝ) ≤
          K.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n * s + K.CB * scaleM Λs n * ellOf n ∧
      ((C.Pc.roots.filter (fun a ↦ circDist (a⁻¹ / ‖a⁻¹‖) x ≤ s)).card : ℝ) ≤
          K.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n * s + K.CB * scaleM Λs n * ellOf n) ∧
    (∀ a₁ a₂ : ℝ, a₁ ≤ a₂ →
      ((C.Pc.roots.filter (fun a ↦ a₁ ≤ rootAngle a ∧ rootAngle a ≤ a₂)).card : ℝ) ≤
        K.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n * (a₂ - a₁) +
          2 * (K.CB * scaleM Λs n * ellOf n))

/-- `L = log C_d + 3`. -/
noncomputable def sbLg : ℝ := Real.log CDeg + 3

/-- `C_T = 4 C_d L`. -/
noncomputable def sbCT : ℝ := 4 * CDeg * sbLg

/-- The constants of Proposition `prop:standing-bounds`, fixed once. -/
noncomputable def standingConsts : StandingConsts :=
  @Classical.epsilon StandingConsts ⟨⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩⟩
    StandingBoundsHold

/-- `N_all(θ)`: the number of roots of `P`, with multiplicity, of angle below `θ`. -/
noncomputable def Nall (P : ℂ[X]) (θ : ℝ) : ℕ := (P.roots.filter (fun a ↦ rootAngle a < θ)).card

end SymBoolFunc


