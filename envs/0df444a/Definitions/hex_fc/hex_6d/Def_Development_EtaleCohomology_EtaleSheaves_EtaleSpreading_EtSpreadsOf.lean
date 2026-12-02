-- Prove2me | Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
-- name    : Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:45:31.711431+00:00
-- url     : https://prove2.me/theorems/fc6d3186-899e-5a92-a3cd-777996659dd1
-- title:
--   Et Spreads Of
-- statement:
--   Definitions and structural lemmas for Et Spreads Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreadsOf.lean

import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
namespace LateralTheory.E.SpreadPf.Cut
def FP : MorphismProperty CommRingCat.{0} := fun _ _ f => f.hom.FinitePresentation
def FPSpreads : Prop := MorphismProperty.PreIndSpreads.{0} FP
def EtStage : Prop := ∀ {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}
  (_ : IsColimit c) (j : J) {T' T : CommRingCat.{0}} (f' : D.obj j ⟶ T') (f : c.pt ⟶ T) (g : T' ⟶ T),
  FP f' → IsPushout (c.ι.app j) f' f g → Et f →
  ∃ (k : J) (T'' : CommRingCat.{0}) (f'' : D.obj k ⟶ T'') (g'' : T'' ⟶ T),
    IsPushout (c.ι.app k) f'' f g'' ∧ Et f''
end LateralTheory.E.SpreadPf.Cut


