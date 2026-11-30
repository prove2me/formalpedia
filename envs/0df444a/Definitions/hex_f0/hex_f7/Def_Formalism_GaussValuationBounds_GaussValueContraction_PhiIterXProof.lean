-- Prove2me | Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
-- name    : Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:24:09.579339+00:00
-- url     : https://prove2.me/theorems/f0f70b11-3b8d-41e2-a24f-a87e7991fe53
-- title:
--   Phi Iter XProof
-- statement:
--   Definitions and structural lemmas for Phi Iter XProof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/PhiIterXProof.lean

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_93.hex_8f.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FrobIterQModPrimeHolds
import Definitions.hex_ac.hex_70.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FiniteCocyclesLeCocycles
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
import Definitions.hex_c5.hex_12.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.NOK
open PowerSeries
end Formalism.NOK


