-- Prove2me | Definitions.hex_1e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_RedUnique
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_RedUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:22:22.840473+00:00
-- url     : https://prove2.me/theorems/1eed110c-86fb-55fa-b2e1-bc0b55a8065a
-- title:
--   Red Unique
-- statement:
--   Definitions and structural lemmas for Red Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/RedUnique.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal UpperTheory.V.Base
namespace UpperTheory.V.Sd.Tw
variable {K : Type} [Field K] [NumberField K]
end UpperTheory.V.Sd.Tw


