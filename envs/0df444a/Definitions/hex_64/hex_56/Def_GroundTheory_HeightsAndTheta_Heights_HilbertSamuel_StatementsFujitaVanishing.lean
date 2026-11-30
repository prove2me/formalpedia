-- Prove2me | Definitions.hex_64.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaVanishing
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaVanishing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:42:03.2232+00:00
-- url     : https://prove2.me/theorems/6456cf26-369d-516a-81aa-2ccc382ef383
-- title:
--   Statements Fujita Vanishing
-- statement:
--   Definitions and structural lemmas for Statements Fujita Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFujitaVanishing.lean

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def FujitaVanishing.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (H : K → ℤ)
    (M : Type) [AddCommGroup M] [Module (MRingOver F ι) M] [Module F M] [IsScalarTower F (MRingOver F ι) M]
    (𝓜 : (K → ℤ) → Submodule F M),
    IsFieldIntersection I → IsMultiHomogIdeal V → H1GenAmple F V H →
    Module.Finite (MRingOver F ι) M → KH.IsMGraded F ι 𝓜 → V ≤ Module.annihilator (MRingOver F ι) M →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ N : K → ℤ, KH.NefOnF I V N →
      ∀ i : ℕ, 1 ≤ i → Subsingleton (KH.cechHc ι 𝓜 (m • H + N) i)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


