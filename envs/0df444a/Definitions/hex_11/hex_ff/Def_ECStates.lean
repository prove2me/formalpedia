-- Prove2me | Definitions.hex_11.hex_ff.Def_ECStates
-- name    : ECStates
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:43.983574+00:00
-- url     : https://prove2.me/theorems/11ff6dff-a132-598a-b8a8-64038f5f1845
-- title:
--   Entanglement cost and Schmidt number
-- statement:
--   For a bipartite state $\gamma$, average the marginal entropy over a finite pure-state ensemble with mean $\gamma$. The infimum of these averages in bits is the entanglement of formation $E_F$. The regularized cost is
--   $$
--   E_C(\gamma)=\inf_{m\ge1} E_F(\gamma^{\otimes m})/m .
--   $$
--   Minimizing the largest Schmidt rank in the ensemble gives the Schmidt number. The ceiling of its base-two logarithm counts whole Bell pairs. Products group together all of Alice's systems and all of Bob's systems.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, pp. 2–4, Eq. (1), Theorem 1 and the one-shot Schmidt-number formula.

import Mathlib.Data.Nat.Log
import Definitions.hex_ca.hex_a2.Def_ECBase02

-- EntanglementCost.States
/-!
# Formation and regularized cost

Equation (1) of entanglement_cost.tex. The infimum ranges over **all** finite
pure ensembles of the specified density matrix. The block index n stands
for n+1 copies. Both parties' registers are grouped before taking a marginal.
-/

noncomputable section
namespace EntanglementCost

open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix Kronecker ComplexOrder

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

/-- A unit vector projector. Unit norm follows from the state's trace. -/
def IsPure (ρ : DensityMatrix I) : Prop :=
  ∃ v : I → ℂ, ρ.matrix = Matrix.vecMulVec v (star v)

/-- Partial trace over Bob. -/
def alice (ρ : DensityMatrix (A × B)) : DensityMatrix A where
  matrix := ∑ b : B, ρ.matrix.submatrix (·, b) (·, b)
  positive := Matrix.posSemidef_sum _ fun b _ => ρ.positive.submatrix (·, b)
  normalized := by
    rw [Matrix.trace_sum]
    change (∑ b, ∑ a, ρ.matrix (a,b) (a,b)) = 1
    rw [Finset.sum_comm]
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using ρ.normalized

/-- Product across the cut AC : BD. -/
def joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    DensityMatrix ((A × C) × (B × D)) :=
  (ρ.tensor σ).reindex (Equiv.prodProdProdComm A B C D)

/-- Actual positive tensor powers, with the first copy at index zero. -/
def copies (ρ : DensityMatrix (A × B)) :
    (n : ℕ) → DensityMatrix (PositiveTensorIndex A n × PositiveTensorIndex B n)
  | 0 => ρ
  | n + 1 => joint (copies ρ n) ρ

/-- Finite pure decompositions. Zero weights are allowed. -/
structure Decomposition (ρ : DensityMatrix (A × B)) where
  Label : Type
  [finite : Fintype Label]
  p : Label → ℝ
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1
  state : Label → DensityMatrix (A × B)
  pure : ∀ j, IsPure (state j)
  average : DensityMatrix.mixture p nonneg total state = ρ

attribute [instance] Decomposition.finite

/-- Mean entropy of Alice's share in natural units. -/
def Decomposition.mean {ρ : DensityMatrix (A × B)} (e : Decomposition ρ) : ℝ :=
  ∑ j, e.p j * (alice (e.state j)).vonNeumann

/-- Convex roof before conversion to bits. -/
def formationNats (ρ : DensityMatrix (A × B)) : ℝ :=
  sInf (Set.range (@Decomposition.mean A B _ _ _ _ ρ))

/-- Entanglement of formation in ebits. -/
def formation (ρ : DensityMatrix (A × B)) : ℝ :=
  formationNats ρ / Real.log 2

/-- Regularized entanglement of formation in ebits per copy, as in (1). -/
def cost (ρ : DensityMatrix (A × B)) : ℝ :=
  sInf (Set.range (fun n => formation (copies ρ n) / ((n + 1 : ℕ) : ℝ)))

/-- The normalized projection associated with a channel by Lemma 4. -/
def projection [Nonempty I] (T : KrausChannel I A B) : DensityMatrix (A × B) :=
  T.stinespringChannel.output (maximallyMixed I)

end EntanglementCost

end

-- EntanglementCost.Exact
/-! The Schmidt-number formula in the introduction, in whole Bell pairs. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

/-- Least rank bound on the pure states of a finite decomposition. -/
def schmidtNumber (ρ : DensityMatrix (A × B)) : ℕ :=
  sInf {r : ℕ | ∃ e : Decomposition ρ, ∀ j, (alice (e.state j)).matrix.rank ≤ r}

/-- Integer convention of the manuscript. This uses the external
identification of one-way exact LOCC cost with log Schmidt number. -/
def oneShot (ρ : DensityMatrix (A × B)) : ℕ :=
  Nat.clog 2 (schmidtNumber ρ)

/-- Unit vector projector for column j of an orthonormal basis. -/
def column (U : unitary (Matrix I I ℂ)) (j : I) : DensityMatrix I :=
  pureState (fun i => (U : Matrix I I ℂ) i j) (EntropyMixtures.unitaryWeights_col_sum U j)

end EntanglementCost

end

-- EntanglementCost.Witness
/-! The dimensions are quantified along with the two density matrices. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy
open scoped Matrix

/-- A bipartite state with both finite bases retained. -/
structure PairState where
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [da : DecidableEq A]
  [db : DecidableEq B]
  state : DensityMatrix (A × B)

attribute [instance] PairState.fa PairState.fb PairState.da PairState.db

/-- Dimension of the joint Hilbert space, before embedding into qubits. -/
def PairState.dim (ρ : PairState) : ℕ := Fintype.card (ρ.A × ρ.B)

/-- A density matrix proportional to an orthogonal projection of rank r. -/
def IsFlat {I : Type} [Fintype I] [DecidableEq I] (ρ : DensityMatrix I) (r : ℕ) : Prop :=
  ∃ M : Matrix I I ℂ, M.IsHermitian ∧ M * M = M ∧ M.rank = r ∧
    ρ.matrix = ((1 / (r : ℝ) : ℝ) : ℂ) • M

end EntanglementCost

end


