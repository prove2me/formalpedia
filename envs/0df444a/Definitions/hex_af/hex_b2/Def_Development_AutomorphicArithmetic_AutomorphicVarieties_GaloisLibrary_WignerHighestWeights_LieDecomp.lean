-- Prove2me | Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:34.666957+00:00
-- url     : https://prove2.me/theorems/afb218f6-5a75-5cf7-beec-0da64ad7513a
-- title:
--   Lie Decomp
-- statement:
--   Definitions and structural lemmas for Lie Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/LieDecomp.lean

import Definitions.hex_0e.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_HolEq
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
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


