-- Prove2me | solution 1 for LateralTheory.E.E4.isIntegral_adjoin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:30.726617+00:00
-- url     : https://prove2.me/submissions/a95c55a8-8ac3-4621-92ae-a7b6f9cdd580

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution {k L : Type} [Field k] [Field L] [Algebra k L] (s : L) (x : L)
    (hx : IsIntegral (Algebra.adjoin k {s}) x) : IsIntegral (IntermediateField.adjoin k {s}) x := by
  obtain ⟨p, hm, hp⟩ := hx
  let ι : Algebra.adjoin k {s} →+* IntermediateField.adjoin k {s} :=
    Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k {s}) |>.toRingHom
  refine ⟨p.map ι, hm.map _, ?_⟩
  rw [eval₂_map]
  exact hp
end LateralTheory.E.E4
