-- Prove2me | Definitions.hex_d8.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ClozelCohC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ClozelCohC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:30:00.095266+00:00
-- url     : https://prove2.me/theorems/d8978074-bb43-5746-b1a5-2fb5b58a3b60
-- title:
--   Clozel Coh C
-- statement:
--   Definitions and structural lemmas for Clozel Coh C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ClozelCohC.lean

import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_48.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomological
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_20.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_Wigner
import Definitions.hex_f1.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_DualIff
import Definitions.hex_91.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_MsetSep
import Definitions.hex_27.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIso
import Definitions.hex_cd.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_CohTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible


