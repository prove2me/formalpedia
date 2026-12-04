-- Prove2me | Definitions.hex_b4.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_ExpMat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_ExpMat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:52.951925+00:00
-- url     : https://prove2.me/theorems/b4e08da1-e668-5e37-90a6-6a556be09f45
-- title:
--   Exp Mat
-- statement:
--   Definitions and structural lemmas for Exp Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/ExpMat.lean

import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct


