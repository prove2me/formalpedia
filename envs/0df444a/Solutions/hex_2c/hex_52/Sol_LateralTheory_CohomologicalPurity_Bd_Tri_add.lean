-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Tri.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:24.984279+00:00
-- url     : https://prove2.me/submissions/a402da8c-371d-4344-9c8a-ccd680df5685

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Theorems.hex_52.hex_b2.Thm_LateralTheory_CohomologicalPurity_Bd_pb_add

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
namespace Tri
theorem _root_.solution {n : ℤ} {a a' : Cocycle A I n} {c c' : Cochain B I n} {b b' : Cocycle D I (n + 1)}
    (h : Tri i l r a c b) (h' : Tri i l r a' c' b') : Tri i l r (a + a') (c + c') (b + b') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [pb_add, h1, h1', Cocycle.coe_add]
  · rw [Cocycle.coe_add, pb_add, h2, h2', δ_add]
  · rw [Cocycle.coe_add, pb_add, h3, h3', add_zero]
end Tri
end LateralTheory.CohomologicalPurity.Bd
