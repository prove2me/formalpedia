-- Prove2me | Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutationAtSmallPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutationAtSmallPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T15:19:06.666366+00:00
-- url     : https://prove2.me/theorems/cd983cd0-9526-5693-bdbb-67fc6ecd8f3d
-- title:
--   Commutation At Small Place
-- statement:
--   Definitions and structural lemmas for Commutation At Small Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutationAtSmallPlace.lean

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_7c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalElementsCommuteDistinctFinitePlacesStatement
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalAtPlaceConjProductStatement
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelElementLocalCoprimeActsTriviallyStatement
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCosetProductsCommuteSplitPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeCommFrame
end GlobalTheory.HeckeCommFrame
end


