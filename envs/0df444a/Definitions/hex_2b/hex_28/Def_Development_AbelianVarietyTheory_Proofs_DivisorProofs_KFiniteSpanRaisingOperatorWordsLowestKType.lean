-- Prove2me | Definitions.hex_2b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteSpanRaisingOperatorWordsLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteSpanRaisingOperatorWordsLowestKType
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:32.094001+00:00
-- url     : https://prove2.me/theorems/2b28811e-6c04-552d-83d3-855d2edc7999
-- title:
--   KFinite Span Raising Operator Words Lowest KType
-- statement:
--   Definitions and structural lemmas for KFinite Span Raising Operator Words Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteSpanRaisingOperatorWordsLowestKType.lean

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_ed.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaisingWordSpanStableOfLoweringKillStatement
import Definitions.hex_9f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRepStatement
import Definitions.hex_ee.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypeSpaceHolomorphicKModuleKilledStatement
import Theorems.hex_73.hex_65.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_root
import Theorems.hex_59.hex_fc.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_root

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
namespace GlobalTheory
end GlobalTheory


