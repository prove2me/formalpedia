-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Good.mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:50:44.066947+00:00
-- url     : https://prove2.me/submissions/13348ec0-c46f-418c-9c20-12b0df94cf53

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Theorems.hex_be.hex_54.Thm_LateralTheory_CohomologicalPurity_Bd_Tri_sub
import Theorems.hex_04.hex_55.Thm_LateralTheory_CohomologicalPurity_Bd_Good_mk_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd
namespace Good
theorem _root_.solution (hG : Good i l r I) {n : ℤ} {a a' : Cocycle A I n} {c c' : Cochain B I n}
    {b b' : Cocycle D I (n + 1)} (h : Tri i l r a c b) (h' : Tri i l r a' c' b')
    (ha : a - a' ∈ coboundaries A I n) : CohomologyClass.mk b = CohomologyClass.mk b' := by
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub]
  exact hG.mk_zero (h.sub h') ha
end Good
end LateralTheory.CohomologicalPurity.Bd
