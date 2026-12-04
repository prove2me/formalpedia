-- Prove2me | Definitions.hex_15.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:02:00.262503+00:00
-- url     : https://prove2.me/theorems/1537a8e1-f9c0-53d7-8d2b-fefb495fb469
-- title:
--   Wach NCokernel Killed By Power
-- statement:
--   Definitions and structural lemmas for Wach NCokernel Killed By Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachNCokernelKilledByPower.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisationStatement
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturatedStatement
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationImageFreeAndSpansStatement
import Definitions.hex_bc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationGammaStableAndSubOneMemPiSmulStatement
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPowerStatement
import Definitions.hex_2f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.CokerFin
end GlobalTheory.NL.CokerFin


