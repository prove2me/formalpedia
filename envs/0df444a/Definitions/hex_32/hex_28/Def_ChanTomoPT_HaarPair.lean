-- Prove2me | Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair
-- name    : ChanTomoPT_HaarPair
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:37.089065+00:00
-- url     : https://prove2.me/theorems/322813e3-5586-5216-af6c-bb97aef4f385
-- title:
--   Lipschitz functions of two unitaries, independent Haar pairs, and the moments $\operatorname{tr}|F|^2$, $\operatorname{tr}|F|^4$
-- statement:
--   For functions $f(U_x,U_y)$ of two unitaries: $f$ is $L$-Lipschitz with respect to the $\ell_2$-sum of the Frobenius norms if $|f(U_x,U_y)-f(U_x',U_y')|\le L\sqrt{\|U_x-U_x'\|_F^2+\|U_y-U_y'\|_F^2}$; $\mathbb E[f(U_x,U_y)]$ is the expectation for independent Haar-random $U_x,U_y$ (product of normalized Haar measures). $\operatorname{tr}(|F|^2)=\operatorname{tr}(F^\dagger F)$ and $\operatorname{tr}(|F|^4)=\operatorname{tr}((F^\dagger F)^2)$.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.3, p. 39; Lemmas 5.6-5.18, pp. 47-62; Eq. (160), p. 71

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

open Matrix MeasureTheory

namespace ChanTomoPT

/-!
# Functions of two independent Haar unitaries (Section 5 and Lemma 7.3)

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, Lemma 5.3 (p. 39), Lemmas 5.6, 5.9, 5.12,
5.15, 5.18 (pp. 47–62), Lemma 7.3 (p. 66) and Theorem 7.10 (p. 71).

Haar-random unitaries are drawn from the published normalized Haar probability measure
`QAdvFew.PoQOracle.Supplement.haarU`; "independent `U_x, U_y`" is the product measure.
-/

/-- `f(U_x, U_y)` is `L`-Lipschitz with respect to the `ℓ₂`-sum of the Frobenius norms:
`|f(U_x, U_y) − f(U′_x, U′_y)| ≤ L √(‖U_x − U′_x‖_F² + ‖U_y − U′_y‖_F²)` for all unitaries
(Lemma 5.3, p. 39; Eq. (160), p. 71). -/
def PairLipschitz {X : Type} [Fintype X] [DecidableEq X] (L : ℝ)
    (f : Matrix.unitaryGroup X ℂ → Matrix.unitaryGroup X ℂ → ℝ) : Prop :=
  ∀ Ux Uy Ux' Uy' : Matrix.unitaryGroup X ℂ,
    |f Ux Uy - f Ux' Uy'| ≤ L * Real.sqrt (
      frobNorm ((Ux : Matrix X X ℂ) - (Ux' : Matrix X X ℂ)) ^ 2 +
      frobNorm ((Uy : Matrix X X ℂ) - (Uy' : Matrix X X ℂ)) ^ 2)

/-- The law of two independent Haar-random unitaries `U_x, U_y ∼ U_X`. -/
noncomputable def haarPair (X : Type) [Fintype X] [DecidableEq X] :
    Measure (Matrix.unitaryGroup X ℂ × Matrix.unitaryGroup X ℂ) :=
  (QAdvFew.PoQOracle.Supplement.haarU X).prod (QAdvFew.PoQOracle.Supplement.haarU X)

/-- `E[f(U_x, U_y)]` for independent Haar-random `U_x, U_y` (a Bochner integral; the functions of
the paper are continuous on the compact group, hence integrable). -/
noncomputable def haarPairExp {X : Type} [Fintype X] [DecidableEq X]
    (f : Matrix.unitaryGroup X ℂ → Matrix.unitaryGroup X ℂ → ℝ) : ℝ :=
  ∫ p, f p.1 p.2 ∂haarPair X

/-- `f` is integrable for independent Haar-random `U_x, U_y`. -/
def HaarPairIntegrable {X : Type} [Fintype X] [DecidableEq X]
    (f : Matrix.unitaryGroup X ℂ → Matrix.unitaryGroup X ℂ → ℝ) : Prop :=
  Integrable (fun p => f p.1 p.2) (haarPair X)

/-- `tr(|F|²) = tr(F† F)` (Lemmas 5.6–5.18). -/
noncomputable def trAbsSq {m : Type} [Fintype m] (F : Matrix m m ℂ) : ℝ :=
  (Matrix.trace (Fᴴ * F)).re

/-- `tr(|F|⁴) = tr((F† F)²)` (Lemmas 5.6–5.18). -/
noncomputable def trAbsFourth {m : Type} [Fintype m] (F : Matrix m m ℂ) : ℝ :=
  (Matrix.trace ((Fᴴ * F) * (Fᴴ * F))).re

end ChanTomoPT


