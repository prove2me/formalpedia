-- Prove2me | Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:48:43.573225+00:00
-- url     : https://prove2.me/theorems/6597da32-58b3-540a-bee5-eb59e2422670
-- title:
--   Mem L2 Automorphic Character
-- statement:
--   Definitions and structural lemmas for Mem L2 Automorphic Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
namespace GlobalTheory.AutMult.Model
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
end General
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
def constEmb (θ : InfF D) (A : CptF V) : finVec V θ A (charRep 1) →ₗ[ℂ] (GA D V → ℂ) :=
  LinearMap.pi fun _ => (finVec V θ A (charRep 1)).subtype
end GlobalTheory.AutMult.Model
end


