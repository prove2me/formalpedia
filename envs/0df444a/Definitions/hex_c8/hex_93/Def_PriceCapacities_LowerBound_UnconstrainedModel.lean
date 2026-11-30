-- Prove2me | Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
-- name    : PriceCapacities_LowerBound_UnconstrainedModel
-- status  : Definition
-- author  : @sudarshan.shy
-- created : 2026-11-28T01:44:48.751895+00:00
-- url     : https://prove2.me/theorems/c89358bc-0414-5be9-a538-ad688c96bfe3
-- title:
--   Unconstrained coreset costs and one-cell hardness
-- statement:
--   Unconstrained costs use the nearest center for each input point. Finite Euclidean inputs have unit weights, and representatives may have arbitrary locations and nonnegative weights. The one-cell model uses one representative of each antipodal pair of sign vectors and compares a rational-weight target to weighted even kernels in mean absolute error.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Sections 11.1 and 11.4. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_3b.hex_a3.Def_PriceCapacities_LowerBound_WeightedSubsetModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

namespace WeightedPointSet

variable {X : Type u}

end WeightedPointSet

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

end CapacitatedCoresets
end
end

section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u}

def finiteMin {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := sInf (Set.range f)

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

end Assignment

def ordinaryCost (P : WeightedPointSet X) {k : ℕ} (c : X → Fin k → ℝ) : ℝ :=
  P.sum (fun x => finiteMin (c x))

def unconstrainedCost {d k : ℕ} (P : WeightedPointSet (Euclidean d)) (z : ℝ)
    (C : Fin k → Euclidean d) : ℝ := ordinaryCost P (euclideanCost z C)

def IsUnconstrainedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    |unconstrainedCost Q z C - unconstrainedCost P z C| ≤
      ε * unconstrainedCost P z C

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I : Type*} [Fintype I]

def absProjection (θ y : I → ℝ) : ℝ := |dot θ y|

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

def average {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def evenKernel {I : Type*} [Fintype I] (α ell β : ℝ) (u v : I → ℝ) : ℝ :=
  (β ^ α - (β - 2 * ell * |dot u v|) ^ α) / 2

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

def baselineRate (k : ℕ) (ε : ℝ) : ℝ := (k : ℝ) * ε ^ (-2 : ℝ)

def DistinctUnconstrainedHardInstance (k : ℕ) (z ε bound : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : Finset (Euclidean d),
    ∀ Q : WeightedPointSet (Euclidean d),
      IsUnconstrainedCoreset (WeightedPointSet.ofFinset P) Q k z ε →
        bound ≤ (Q.supportSize : ℝ)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

abbrev PatternIndex (r : ℕ) := Fin r → Bool

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

def cubeRep (r : ℕ) (s : PatternIndex r) : Euclidean (r + 1) :=
  Fin.cases (1 / Real.sqrt (r + 1 : ℕ))
    (fun i => cubeSign (s i) / Real.sqrt (r + 1 : ℕ))

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def cellTarget (r : ℕ) (α ell δ A : ℝ) (w : PatternIndex r → ℚ)
    (v : Euclidean (r + 1)) : ℝ :=
  ∑ x, (w x : ℝ) / 2 *
    (A ^ α - (A - 2 * ell * δ * absProjection (cubeRep r x) v) ^ α)

def CellAdmissible (r : ℕ) (ell c₀ : ℝ) (β : ℝ) (u : Euclidean (r + 1)) : Prop :=
  ell ^ 2 ≤ β ∧ β ≤ 8 * ell ^ 2 ∧ normSq u ≤ c₀ ^ 2

def CellHardness (r : ℕ) (α ell c₀ Wmax η : ℝ) (m₀ : ℕ)
    (S : Euclidean (r + 1) → ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ m₀ →
    ∀ (weight : Y → ℝ) (β : Y → ℝ) (u : Y → Euclidean (r + 1)),
    (∀ y, 0 ≤ weight y) → (∑ y, weight y) ≤ Wmax →
    (∀ y, CellAdmissible r ell c₀ (β y) (u y)) →
    η < average (fun θ : PatternIndex r =>
      |(∑ y, weight y * evenKernel α ell (β y) (u y) (cubeRep r θ)) - S (cubeRep r θ)|)

def cellLog (C : ℝ) (J r : ℕ) (δ : ℝ) : ℝ :=
  Real.log (C * J * Fintype.card (PatternIndex r) * (r + 1 : ℕ) / δ)

def cellThreshold (C : ℝ) (J r : ℕ) (δ : ℝ) : ℕ :=
  Nat.floor ((Fintype.card (PatternIndex r) : ℝ) /
    (100 * (r + 1 : ℕ) * cellLog C J r δ))

def cellSignal (α ell δ A : ℝ) : ℝ := α * ell * δ * A ^ (α - 1)

def cellForcedError (r : ℕ) (α ell δ A : ℝ) : ℝ :=
  cellSignal α ell δ A * Real.sqrt (Fintype.card (PatternIndex r)) /
    (100 * ((r + 1 : ℕ) : ℝ) ^ 3)

end CapacitatedCoresets
end
end


