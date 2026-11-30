-- Prove2me | Definitions.hex_21.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallSizeCanonicalFlagPiecesProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallSizeCanonicalFlagPiecesProperties
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:39:28.461288+00:00
-- url     : https://prove2.me/theorems/21f3eacb-bc70-5ddd-8da2-e2f038ec086a
-- title:
--   Small Size Canonical Flag Pieces Properties
-- statement:
--   Definitions and structural lemmas for Small Size Canonical Flag Pieces Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmallSizeCanonicalFlagPiecesProperties.lean

import Mathlib
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistableStatement
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep Formalism.HN
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.FlagPieces
end GlobalTheory.FlagPieces


