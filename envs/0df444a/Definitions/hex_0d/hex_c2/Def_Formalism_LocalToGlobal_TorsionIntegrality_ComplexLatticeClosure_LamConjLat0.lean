-- Prove2me | Definitions.hex_0d.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:54:59.485966+00:00
-- url     : https://prove2.me/theorems/0dc2886d-7d54-45ce-a981-2b06ff41db26
-- title:
--   Lam Conj Lat0
-- statement:
--   Definitions and structural lemmas for Lam Conj Lat0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LamConjLat0.lean

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 (latI)
def LamOfLat : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), cc ≠ ⊥ → δ ≠ 0 →
    IsLat (TaylorLogMetric.lamOf D cc δ) ∧ HasCM D.host.d (TaylorLogMetric.lamOf D cc δ)
def LatIConj : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) [Fact d.Prime], d % 4 = 3 → ∀ x : K, x ^ 2 = -(d : K) →
    Module.finrank ℚ K = 2 → ∀ (φ : K →+* ℂ) (𝔞 : Ideal (𝓞 K)) (δ : ℂ), 𝔞 ≠ ⊥ → TaylorLogMetric.discr (latI φ 𝔞 δ) = 1 →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], TaylorLogMetric.g2 (latI φ 𝔞 δ) ∈ M → TaylorLogMetric.g3 (latI φ 𝔞 δ) ∈ M → ∀ ρ : M →ₐ[ℚ] ℂ,
      IsLat (TaylorLogMetric.lamConj M ρ (latI φ 𝔞 δ)) ∧ HasCM d (TaylorLogMetric.lamConj M ρ (latI φ 𝔞 δ))
def LamConjLat0 : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)), TaylorLogMetric.IsCurveIdeal D cc → ∀ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D cc δ) M → ∀ ρ : M →ₐ[ℚ] ℂ,
      IsLat (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) ∧ HasCM D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ))
def LamConjTheta0 : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)), TaylorLogMetric.IsCurveIdeal D cc → ∀ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D cc δ) M → ∀ ρ : M →ₐ[ℚ] ℂ,
      ∃ G, IsTheta0 D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G ∧
        (∀ G', IsTheta0 D.host.d (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G' → G' = G) ∧
        0 < normSq1 (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc δ)) G
end Formalism.L2.Th1.F2


