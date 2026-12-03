-- Prove2me | solution 1 for Formalism.L2.Col.Fields.absNorm_conjO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:34:51.206012+00:00
-- url     : https://prove2.me/submissions/6cc42cac-3885-44fb-a83a-c9d04ef485e1

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Fields
variable (X : Fields)
namespace Formalism.L2.Col.Fields
theorem _root_.solution (a : 𝓞 X.E) :
    Ideal.absNorm (Ideal.span {X.conjO a}) = Ideal.absNorm (Ideal.span {a}) := by
  have e : Ideal.span {X.conjO a} = Ideal.map X.conjOEquiv (Ideal.span {a}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [e, Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ X.conjOEquiv rfl).toEquiv.symm
end Formalism.L2.Col.Fields
