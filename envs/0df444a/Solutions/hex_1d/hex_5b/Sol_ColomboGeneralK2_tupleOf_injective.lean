-- Prove2me | solution 1 for ColomboGeneralK2.tupleOf_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:52.841244+00:00
-- url     : https://prove2.me/submissions/6c03b08b-5baa-4ade-8afc-1c58e4342735

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat} (S : LabelSet m s) :
    Function.Injective (tupleOf S) := by
  intro σ τ h
  ext q
  have hq := congrArg (fun y : InjectiveTuple m s ↦ y.1 q) h
  exact congrArg Fin.val ((sortedPairEquiv S.1
    (Finset.mem_powersetCard.mp S.2).2).injective (Subtype.ext hq))
end ColomboGeneralK2
