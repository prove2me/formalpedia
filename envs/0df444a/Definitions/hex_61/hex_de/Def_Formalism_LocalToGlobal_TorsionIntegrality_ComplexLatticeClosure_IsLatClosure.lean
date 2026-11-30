-- Prove2me | Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:45.531289+00:00
-- url     : https://prove2.me/theorems/61de1f74-7bd7-5e69-bf17-ea49afdd01b8
-- title:
--   Is Lat Closure
-- statement:
--   Definitions and structural lemmas for Is Lat Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/IsLatClosure.lean

import Definitions.hex_2b.hex_b8.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsTwoTorsionOffKernels
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Th1.F2
open NumberField
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 (latI UniqInv CMConjSet)
def IsLatClosure : Prop :=
  ∀ a b : ℂ, ((starRingEnd ℂ) a * b).im ≠ 0 → IsLat (AddSubgroup.closure {a, b})
def IsLatSmul : Prop := ∀ (Λ : AddSubgroup ℂ) (c : ℂ), c ≠ 0 → IsLat Λ → IsLat (c • Λ)
def HasCMSmul : Prop := ∀ (d : ℕ) (Λ : AddSubgroup ℂ) (c : ℂ), HasCM d Λ → HasCM d (c • Λ)
def LatILat : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) [Fact d.Prime], d % 4 = 3 → ∀ x : K, x ^ 2 = -(d : K) →
    Module.finrank ℚ K = 2 → ∀ (φ : K →+* ℂ) (𝔞 : Ideal (𝓞 K)) (δ : ℂ), 𝔞 ≠ ⊥ → δ ≠ 0 →
      IsLat (latI φ 𝔞 δ) ∧ HasCM d (latI φ 𝔞 δ)
def LamConjLat : Prop :=
  ∀ (D : D7), UniqInv → CMConjSet D → ∀ (cc : Ideal (𝓞 D.host.K)), TaylorLogMetric.IsCurveIdeal D cc → ∀ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D cc δ) M → ∀ ρ : M →ₐ[ℚ] ℂ,
      IsLat (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) ∧ HasCM D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ))
def LamConjTheta : Prop :=
  ∀ (D : D7), UniqInv → CMConjSet D → ∀ (cc : Ideal (𝓞 D.host.K)), TaylorLogMetric.IsCurveIdeal D cc → ∀ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D cc δ) M → ∀ ρ : M →ₐ[ℚ] ℂ,
      ∃ G, IsTheta0 D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G ∧
        (∀ G', IsTheta0 D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G' → G' = G) ∧
        0 < normSq1 (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G
end Formalism.L2.Th1.F2


