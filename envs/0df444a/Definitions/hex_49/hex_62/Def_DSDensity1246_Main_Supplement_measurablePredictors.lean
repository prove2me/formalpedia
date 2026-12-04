-- Prove2me | Definitions.hex_49.hex_62.Def_DSDensity1246_Main_Supplement_measurablePredictors
-- name    : DSDensity1246_Main_Supplement_measurablePredictors
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T15:19:16.008344+00:00
-- url     : https://prove2.me/theorems/4962254f-67eb-57af-992a-fe9b9fc352b5
-- title:
--   Measurability of the one-inclusion predictors for a data law (hypothesis of the measurable form of Theorem 3)
-- statement:
--   A measurability condition relating a data law $D$ on $\mathcal X\times\mathcal Y$ (a probability measure together with its $\sigma$-algebra) to a choice $C$ of list orientations of the one-inclusion graphs of a class $H\subseteq\mathcal Y^{\mathcal X}$.
--
--   For a training sample $S\in(\mathcal X\times\mathcal Y)^n$ let $\mu_{C,S}$ be the one-inclusion list predictor of §5.1.1 built from $C$. The pair $(D,C)$ satisfies the condition when, for every $n$, the error event
--
--   $$
--   E_n=\big\{(S,(x,y))\in(\mathcal X\times\mathcal Y)^n\times(\mathcal X\times\mathcal Y)\;:\;y\notin\mu_{C,S}(x)\big\}
--   $$
--
--   is measurable for the product of the $\sigma$-algebra of $D$.
--
--   The paper fixes no $\sigma$-algebra and does not discuss measurability. This is the standard assumption under which its probabilistic arguments (exchangeability of the sample and the test point, Fubini, concentration of the validation error) are literally valid. It is a condition on the pair (law, orientation choice) because the members of $H$ are arbitrary functions and the orientations are arbitrary choices, so a condition on the law alone (for instance a standard Borel space) does not make these events measurable. It holds whenever $\mathcal X\times\mathcal Y$ is countable and $D$ carries the $\sigma$-algebra of all sets.
-- source:
--   Chirag Pabbaraju, STOC 2027 submission #1246 (October 2026), p. 19, Theorem 3; proof pp. 19-20; §3, p. 12; §5.1.1, pp. 17-18

import Definitions.hex_b6.hex_be.Def_DSDensity1246_Main_Supplement_predictor

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
namespace DSDensity1246.Main.Supplement

/-- **Measurability of the one-inclusion predictors for a data law.** For every sample size `n`,
the event "the one-inclusion predictor trained on the sample `S` errs at the test example `z`" is
a measurable subset of `(X × Y)ⁿ × (X × Y)`, for the product of the σ-algebra carried by `D`.
Pabbaraju, *The Optimal Sample Complexity of Multiclass and List Learning*, STOC 2027 submission
#1246, §3, p.12 and §5.1.1, pp.17–20.

**Formalization Note.** The paper fixes no σ-algebra and does not discuss measurability; this is
the standard measurability assumption under which its probabilistic arguments (exchangeability
of the sample and the test point, Fubini, concentration of the validation error) are literally
valid. It is a hypothesis on the pair (law, orientation choice): the hypotheses in `H` are
arbitrary functions, and the orientations are arbitrary choices, so a condition on the law alone
(for instance a standard Borel space) does not make these events measurable. It holds, for
example, whenever `X × Y` is countable and `D` carries the σ-algebra of all sets. -/
def PredictorsMeasurable {X Y : Type*} {ℓ : ℕ} {H : Set (X → Y)}
    (D : DataLaw (X × Y)) (C : OrientationChoice X Y ℓ H) : Prop :=
  letI : MeasurableSpace (X × Y) := D.1
  ∀ n : ℕ, MeasurableSet
    {p : (Fin n → X × Y) × (X × Y) |
      p.2.2 ∉ (oneInclusionPredictor C (List.ofFn p.1) p.2.1).1}

end DSDensity1246.Main.Supplement


