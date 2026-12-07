-- Prove2me | Definitions.hex_9f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:08:57.915134+00:00
-- url     : https://prove2.me/theorems/9fcbf257-d161-5ec7-ac07-3205bf8adc33
-- title:
--   Witt Tower Restriction Unipotent Radical Invariant
-- statement:
--   Definitions and structural lemmas for Witt Tower Restriction Unipotent Radical Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionUnipotentRadicalInvariant.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_6b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbeddingStatement
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalStabiliserScalesRestrictionStatement
import Definitions.hex_63.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalLeviScalingIsotropicFrameStatement
import Definitions.hex_6c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviScalingStatement
import Definitions.hex_01.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnipRes
end GlobalTheory.UnipRes


