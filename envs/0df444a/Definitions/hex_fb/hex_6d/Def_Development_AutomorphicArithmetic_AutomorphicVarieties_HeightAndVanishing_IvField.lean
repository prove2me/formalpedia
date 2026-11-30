-- Prove2me | Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_IvField
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_IvField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:21.938138+00:00
-- url     : https://prove2.me/theorems/fb6deaab-20f6-5685-a746-b05908905768
-- title:
--   Iv Field
-- statement:
--   Definitions and structural lemmas for Iv Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/IvField.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_bb.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LayerLevel
import Definitions.hex_42.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_AbLevel
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_3b.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_layerex
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


