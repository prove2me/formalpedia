-- Prove2me | solution 1 for Formalism.MainNotions.S.TieN.rel_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:29.587945+00:00
-- url     : https://prove2.me/submissions/fa9514c5-b593-4699-98f7-e45401ff0fa2

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TieN
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.MainNotions.S.TieN
theorem _root_.solution {D : D7} {X : TermTie D} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {u u' : D.what₂.Word} (Z : TermLoc D X δ M u u')
    {γ : D.s.Term u u'} {w : Point D.host.E (D.R.rS + 1)} (h : D.s.ptOf γ = w)
    (hw : Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0) : D.s.Gterm γ ≠ 0 ∧ D.s.relevant γ := by
  exact (Z.G_pt γ).2 (by rw [h]; exact hw)
end Formalism.MainNotions.S.TieN
