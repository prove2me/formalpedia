-- Prove2me | Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
-- name    : Development_EtaleCohomology_EtaleSheaves_IECompPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:01.706159+00:00
-- url     : https://prove2.me/theorems/f01b87f0-55fd-5edd-a49f-ec31819843ce
-- title:
--   IEComp Pf
-- statement:
--   Definitions and structural lemmas for IEComp Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECompPf.lean

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.E.IECompPf
open LateralTheory.E.t_E3Cut
def UnderFA : Prop := ∀ X : CommRingCat.{0}, IsFinitelyAccessibleCategory.{0} (Under X)
def EtSpreads : Prop := MorphismProperty.PreIndSpreads.{0} Et
end LateralTheory.E.IECompPf


