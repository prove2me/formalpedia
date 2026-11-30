-- Prove2me | Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:35:31.841264+00:00
-- url     : https://prove2.me/theorems/6c8154c2-b664-4fad-906c-dfbcfbabb0a7
-- title:
--   Congruence Length Finset Sup Eq Sum
-- statement:
--   Definitions and structural lemmas for Congruence Length Finset Sup Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CongruenceLengthFinsetSupEqSum.lean

import Mathlib
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
namespace GlobalTheory.CongruenceLengthSum
variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]
end GlobalTheory.CongruenceLengthSum


