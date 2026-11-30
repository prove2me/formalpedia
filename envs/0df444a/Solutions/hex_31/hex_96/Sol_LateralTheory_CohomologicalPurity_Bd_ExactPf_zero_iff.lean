-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:06.741407+00:00
-- url     : https://prove2.me/submissions/40003def-1e40-4536-ae65-6845ba5f81e7

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {K L : Cx R} {n : ℤ} (m : ℤ) (hm : m + 1 = n) (x : Cocycle K L n) :
    CohomologyClass.mk x = 0 ↔ ∃ e : Cochain K L m, δ m n e = x.1 := by
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff x m hm]
end LateralTheory.CohomologicalPurity.Bd.ExactPf
