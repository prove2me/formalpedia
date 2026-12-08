-- Prove2me | solution 2 for LateralTheory.E.LeafSpreadSeparatedPf.ci_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:41:53.471351+00:00
-- url     : https://prove2.me/submissions/5529790c-afc7-4351-81ec-58f4c887212c

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf
theorem solution {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (w : f ≫ g = p) (t : T ⟶ Z) :
    IsClosedImmersion (BC f g p w t) ↔ IsClosedImmersion (BC f g (f ≫ g) rfl t) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsClosedImmersion; try unfold rfl; first | tauto | simp_all | grind | aesop)
