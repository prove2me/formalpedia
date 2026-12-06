-- Prove2me | Definitions.hex_1c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeSignatureIndepAndClassNumberItems
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeSignatureIndepAndClassNumberItems
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:06:04.262586+00:00
-- url     : https://prove2.me/theorems/1c06cfa8-18c9-5d40-86db-2a52d0c6265d
-- title:
--   Volume Signature Indep And Class Number Items
-- statement:
--   Definitions and structural lemmas for Volume Signature Indep And Class Number Items, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeSignatureIndepAndClassNumberItems.lean

import Mathlib
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianClassNumberItemsAllRanksStatement
import Definitions.hex_f5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignaturesStatement
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Glob
end GlobalTheory.Glob


