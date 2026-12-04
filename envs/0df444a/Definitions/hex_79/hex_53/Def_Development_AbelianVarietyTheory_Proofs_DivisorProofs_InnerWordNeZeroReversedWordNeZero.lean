-- Prove2me | Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerWordNeZeroReversedWordNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerWordNeZeroReversedWordNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:46:01.22553+00:00
-- url     : https://prove2.me/theorems/79538b2d-e825-50b2-b62b-89cd1cecf336
-- title:
--   Inner Word Ne Zero Reversed Word Ne Zero
-- statement:
--   Definitions and structural lemmas for Inner Word Ne Zero Reversed Word Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerWordNeZeroReversedWordNeZero.lean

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
namespace GlobalTheory.SignInnerAdjoint
end GlobalTheory.SignInnerAdjoint


