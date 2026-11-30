-- Prove2me | Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T18:28:39.569146+00:00
-- url     : https://prove2.me/theorems/a22ff219-c394-5110-9158-6ed34d439f54
-- title:
--   Mfac Map Domain Add
-- statement:
--   Definitions and structural lemmas for Mfac Map Domain Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean

import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
section Disj
variable {k σ τ : Type} [Field k] [DecidableEq σ] [DecidableEq τ]
end Disj
end Formalism.MainNotions.G.SymmetricFormBlocks
end


