-- Prove2me | Definitions.hex_a3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionEqSumKFiniteModuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionEqSumKFiniteModuleStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:00:45.436684+00:00
-- url     : https://prove2.me/theorems/a3b2d5ea-ed4e-57df-95a5-691885be2408
-- title:
--   Complexified Derived Action Eq Sum KFinite Module Statement
-- statement:
--   Definitions and structural lemmas for Complexified Derived Action Eq Sum KFinite Module Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionEqSumKFiniteModuleStatement.lean

import Mathlib
import Definitions.hex_e7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionEqSumKFiniteModule
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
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


