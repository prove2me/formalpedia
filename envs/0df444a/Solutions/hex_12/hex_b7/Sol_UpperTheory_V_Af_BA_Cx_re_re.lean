-- Prove2me | solution 1 for UpperTheory.V.Af.BA.Cx.re_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:04:35.651463+00:00
-- url     : https://prove2.me/submissions/1b9cd766-88e8-48ec-aaa4-c6963d3bb8d8

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.Af.BA.Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)
namespace UpperTheory.V.Af.BA.Cx
theorem _root_.solution {p q r : ℕ} (f : Fin (p + 1) → Fin (q + 1)) (f' : Fin (q + 1) → Fin (r + 1)) (t : K.Tup r) :
    K.re f (K.re f' t) = K.re (f' ∘ f) t := rfl
end UpperTheory.V.Af.BA.Cx
