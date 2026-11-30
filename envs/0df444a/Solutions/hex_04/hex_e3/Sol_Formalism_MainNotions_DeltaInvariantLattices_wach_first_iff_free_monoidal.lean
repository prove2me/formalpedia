-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.wach_first_iff_free_monoidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:44:05.106114+00:00
-- url     : https://prove2.me/submissions/2d181286-7f80-48e8-9861-2aedfe41237c

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) :
    P1 D HW F ↔ WachLatticeFreeGlobal D HW F ∧ WachLatticeMonoidalGlobal D HW F := by
  constructor
  · intro h
    exact ⟨fun l _ K s LL g => (h l K s LL g).1, fun l _ K s LL g => (h l K s LL g).2⟩
  · rintro ⟨a, b⟩ l _ K s LL g
    exact ⟨a l K s LL g, b l K s LL g⟩
end Formalism.MainNotions.DeltaInvariantLattices
