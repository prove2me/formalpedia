-- Prove2me | Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:47:35.694004+00:00
-- url     : https://prove2.me/theorems/6c2afbd6-c199-5653-abf5-7b0ae1de5b8a
-- title:
--   En Ge PProd Rat
-- statement:
--   Definitions and structural lemmas for En Ge PProd Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnGePProdRat.lean

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_bd.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_JpSubstExpand
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
def geP {τ : Type} (a : MvPolynomial τ Y.Kc) (g : ℝ) : Prop := ∀ n, Y.geC (MvPolynomial.coeff n a) g
end Formalism.MainNotions.FormalGroupSystem.Pf


