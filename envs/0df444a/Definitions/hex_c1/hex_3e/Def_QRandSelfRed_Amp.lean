-- Prove2me | Definitions.hex_c1.hex_3e.Def_QRandSelfRed_Amp
-- name    : QRandSelfRed_Amp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:29.874683+00:00
-- url     : https://prove2.me/theorems/c13e3cda-aaf3-510d-bf0b-8af24bcac352
-- title:
--   Amplification recipes in A, A† and the standard QSVT phase primitives, their unitary and use count (Lemma 3.6)
-- statement:
--   A recipe for Lemma 3.6 (p. 16) is a word over: a use of $A$, a use of $A^\dagger$, the source phase $e^{i\theta\Pi_{\rm src}}=I+(e^{i\theta}-1)|0\rangle\langle0|$, the flag phase $e^{i\theta\Pi_{\rm flag}}=I+(e^{i\theta}-1)\Pi_{\rm flag}$ and a global phase; these generate the projector-controlled rotations $e^{i\varphi(2\Pi-I)}$ of QSVT. `ampMat i₀ A P steps` is the resulting unitary (first step applied first), for a source vector $|i_0\rangle$, unitary $A$ and projector $P=\Pi_{\rm flag}$; `ampUses` counts the uses of $A$ and $A^\dagger$. A recipe does not depend on $A$ or $P$.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.6, p. 16

import Definitions.hex_67.hex_34.Def_QRandSelfRed_Basics

/-!
# Amplification recipes built from `A`, `A†` and the standard QSVT primitives (Lemma 3.6)

arXiv:2609.39823v1, Lemma 3.6 (p. 16), the fixed-point amplitude amplification of
[GSL+19, Theorem 27].

A recipe is a word over the primitives: a use of `A`, a use of `A†`, the source phase
`e^{iθ Π_src} = I + (e^{iθ} − 1)|0⟩⟨0|`, the flag phase `e^{iθ Π_flag} = I + (e^{iθ} − 1)Π_flag`,
and a global phase. These generate the projector-controlled phase rotations
`e^{iφ(2Π − I)}` of QSVT. A recipe is a syntactic object: it does not depend on `A` or
`Π_flag`, which are supplied to its semantics `ampMat`. The first step of the list is applied
first. `ampUses` counts the uses of `A` and `A†`.
-/

namespace QRandSelfRed

open Matrix

/-- Primitive steps of an amplification recipe. -/
inductive AmpStep where
  | useA
  | useAdj
  | phaseSrc (θ : ℝ)
  | phaseFlag (θ : ℝ)
  | globalPhase (θ : ℝ)

/-- The matrix of one step for the unitary `A`, the target projector `P` and the source
vector `|i₀⟩`. -/
noncomputable def AmpStep.mat {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (A P : Matrix ι ι ℂ) : AmpStep → Matrix ι ι ℂ
  | .useA => A
  | .useAdj => Aᴴ
  | .phaseSrc θ => 1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) • Matrix.single i₀ i₀ 1
  | .phaseFlag θ => 1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) • P
  | .globalPhase θ => Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)

/-- The unitary of a recipe, `Amp(A, Π_flag)`. -/
noncomputable def ampMat {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (A P : Matrix ι ι ℂ) :
    List AmpStep → Matrix ι ι ℂ
  | [] => 1
  | s :: ss => ampMat i₀ A P ss * s.mat i₀ A P

/-- Indicator of a use of `A` or `A†`. -/
def AmpStep.isUse : AmpStep → Bool
  | .useA => true
  | .useAdj => true
  | _ => false

/-- Number of uses of `A` and `A†` in a recipe. -/
def ampUses (steps : List AmpStep) : ℕ := steps.countP AmpStep.isUse

end QRandSelfRed


