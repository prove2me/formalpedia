-- Prove2me | Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
-- name    : StratMisrep_Regions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:14.865677+00:00
-- url     : https://prove2.me/theorems/7d48bd99-0757-5699-b329-52d85c96c6ef
-- title:
--   No-tension, no-effort and efficient regions; the three-region form of Proposition 1
-- statement:
--   For an open interval $(a, b)$:
--   - **no-tension**: $Q(\theta) = U(\theta) = Q_E(\theta)$ and $U'(\theta) < \eta$ for every $\theta \in (a,b)$;
--   - **no-effort**: $Q(\theta) = U(\theta)$ and $U'(\theta) = \eta$ for every $\theta \in (a,b)$, and $\int_a^b Q\, dF = \int_a^b Q_E\, dF$;
--   - **efficient**: $Q(\theta) = Q_E(\theta) > U(\theta)$ and $U'(\theta) = \eta$ for every $\theta \in (a,b)$.
--
--   An interval belongs to exactly one region when it satisfies one predicate and not the other two. The form of Proposition 1 has cutoffs $\underline\theta \le \theta^{(1)} \le \theta^{(2)} \le \bar\theta$ with $(\underline\theta, \theta^{(1)})$ no-tension, $(\theta^{(1)}, \theta^{(2)})$ no-effort and $(\theta^{(2)}, \bar\theta)$ efficient.
--
--   **Formalization Note** $U'(\theta)$ is the right derivative: in the no-tension region it exists and is $< \eta$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 1, p. 11; Cases 1–3, p. 27; Proposition 1, p. 14

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE

namespace StratMisrep

open MeasureTheory

/-- **No-tension region** (arXiv:2603.04173v1, Theorem 1 (1), p. 11): `Q(θ) = U(θ) = Q_E(θ)` and
`U′(θ) < η` for every type `θ ∈ (a, b)`.

**Formalization Note** `U′(θ)` is the right derivative (footnote 7): it exists and is `< η`. -/
def NoTension (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo a b, Q θ = U θ ∧ U θ = QE D n k θ ∧
    ∃ d : ℝ, d < η ∧ HasDerivWithinAt U d (Set.Ici θ) θ

/-- **No-effort region** (Theorem 1 (2), p. 11): `Q(θ) = U(θ)` and `U′(θ) = η` for every type
`θ ∈ (a, b)`, and `∫_a^b Q dF = ∫_a^b Q_E dF`.

**Formalization Note** `U′(θ) = η` is the right derivative. -/
def NoEffort (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ θ ∈ Set.Ioo a b, Q θ = U θ ∧ HasDerivWithinAt U η (Set.Ici θ) θ) ∧
    ∫ θ in Set.Ioo a b, Q θ ∂D.law = ∫ θ in Set.Ioo a b, QE D n k θ ∂D.law

/-- **Efficient region** (Theorem 1 (3), p. 11): `Q(θ) = Q_E(θ) > U(θ)` and `U′(θ) = η` for
every type `θ ∈ (a, b)`.

**Formalization Note** `U′(θ) = η` is the right derivative. -/
def Efficient (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo a b, Q θ = QE D n k θ ∧ U θ < QE D n k θ ∧ HasDerivWithinAt U η (Set.Ici θ) θ

/-- The interval `(a, b)` belongs to **exactly one** of the three regions (Theorem 1, p. 11). -/
def ExactlyOneRegion (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (a b : ℝ) : Prop :=
  (NoTension D η n k Q U a b ∧ ¬ NoEffort D η n k Q U a b ∧ ¬ Efficient D η n k Q U a b) ∨
    (¬ NoTension D η n k Q U a b ∧ NoEffort D η n k Q U a b ∧ ¬ Efficient D η n k Q U a b) ∨
    (¬ NoTension D η n k Q U a b ∧ ¬ NoEffort D η n k Q U a b ∧ Efficient D η n k Q U a b)

/-- The **three-region form of Proposition 1** (arXiv:2603.04173v1, Proposition 1, p. 14): cutoffs
`θ̲ ≤ θ⁽¹⁾ ≤ θ⁽²⁾ ≤ θ̄` with `(θ̲, θ⁽¹⁾)` the no-tension region, `(θ⁽¹⁾, θ⁽²⁾)` the no-effort
region and `(θ⁽²⁾, θ̄)` the efficient region. -/
def PropOneForm (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (θ1 θ2 : ℝ) : Prop :=
  D.lo ≤ θ1 ∧ θ1 ≤ θ2 ∧ θ2 ≤ D.hi ∧ NoTension D η n k Q U D.lo θ1 ∧
    NoEffort D η n k Q U θ1 θ2 ∧ Efficient D η n k Q U θ2 D.hi

end StratMisrep


