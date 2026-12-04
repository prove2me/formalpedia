-- Prove2me | solution 1 for Formalism.L2.DIV.splitOver_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:38:26.639849+00:00
-- url     : https://prove2.me/submissions/c44c7c75-41dc-4815-8588-ed5eb3dc9fef

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.Col
variable {K V I I' : Type} [Field K] [AddCommGroup V] [Module K V] (a : I → Module.End K V)
  (b : I' → Module.End K V)
namespace Formalism.L2.DIV
theorem _root_.solution (ha : SplitOver a) (hb : SplitOver b) : SplitOver (Sum.elim a b) := by
  intro i
  cases i with
  | inl i => exact ha i
  | inr i => exact hb i
end Formalism.L2.DIV
