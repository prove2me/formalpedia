-- Prove2me | Definitions.hex_6f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRootHaar
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRootHaar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:34.212863+00:00
-- url     : https://prove2.me/theorems/6f0ebf99-dbb2-43d1-83ff-35a569925a90
-- title:
--   Exists Root Haar
-- statement:
--   Definitions and structural lemmas for Exists Root Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRootHaar.lean

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_3e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsQuotMeas
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
open scoped ENNReal
namespace GlobalTheory.Amp.RootQuot
variable {k r : ℕ}
end GlobalTheory.Amp.RootQuot


