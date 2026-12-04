-- Prove2me | Definitions.hex_4d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactHighestWeightUniqueOfIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactHighestWeightUniqueOfIrreducible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:49:13.132513+00:00
-- url     : https://prove2.me/theorems/4d5ff98e-2960-57fe-8642-5447b524a628
-- title:
--   Compact Highest Weight Unique Of Irreducible
-- statement:
--   Definitions and structural lemmas for Compact Highest Weight Unique Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactHighestWeightUniqueOfIrreducible.lean

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
namespace GlobalTheory.HDUniq
noncomputable def height (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, ((i : ℕ) : ℝ) • LinearMap.proj i
end GlobalTheory.HDUniq


