-- Prove2me | Definitions.hex_8d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegreeSteps
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegreeSteps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:32.541064+00:00
-- url     : https://prove2.me/theorems/8d1a2a93-9ff4-5f8e-bed1-8f16f05e92d1
-- title:
--   Statements Sublattice Degree Steps
-- statement:
--   Definitions and structural lemmas for Statements Sublattice Degree Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSublatticeDegreeSteps.lean

import Mathlib
import Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def SublatticeExtension.Statement : Prop :=
  ∀ (E E' : Type) [AddCommGroup E] [AddCommGroup E'] (R R' : ℕ) (φ : E →+ EuclideanSpace ℝ (Fin R))
    (φ' : E' →+ EuclideanSpace ℝ (Fin R')) [DiscreteTopology (imageLattice φ)]
    [DiscreteTopology (imageLattice φ')] [IsZLattice ℝ (imageLattice φ')] (ψ : E' →+ E),
    Function.Injective φ → Function.Injective φ' → Function.Injective ψ → (∀ x, ‖φ (ψ x)‖ ≤ ‖φ' x‖) →
    ∃ Ψ : EuclideanSpace ℝ (Fin R') →ₗ[ℝ] EuclideanSpace ℝ (Fin R),
      (∀ x, Ψ (φ' x) = φ (ψ x)) ∧ (∀ y, ‖Ψ y‖ ≤ ‖y‖) ∧ Function.Injective Ψ
def SpanningExtension.Statement : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ι : Type) [Fintype ι]
    (v : ι → V) (S : Set V), LinearIndependent ℝ v → Submodule.span ℝ S = ⊤ →
    ∃ w : Fin (Module.finrank ℝ V - Fintype.card ι) → V, (∀ j, w j ∈ S) ∧ LinearIndependent ℝ (Sum.elim v w)
def CovolumeLeGram.Statement : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n)), (∀ i, x i ∈ L) →
    LinearIndependent ℝ x → Fintype.card ι = n → ZLattice.covolume L ≤ Real.sqrt (Matrix.gram ℝ x).det
def GramContraction.Statement : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Ψ : EuclideanSpace ℝ ι →ₗ[ℝ] V) (u : ι → EuclideanSpace ℝ ι) (w : κ → V),
    (∀ y, ‖Ψ y‖ ≤ ‖y‖) →
      (Matrix.gram ℝ (Sum.elim (Ψ ∘ u) w)).det ≤ (Matrix.gram ℝ u).det * ∏ j, ‖w j‖ ^ 2
example : DiscreteTopology (imageLattice SublatticeDegree.φ1) := inferInstance
example : IsZLattice ℝ (imageLattice SublatticeDegree.φ1) := inferInstance
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


