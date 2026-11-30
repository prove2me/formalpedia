-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Pic.exists_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:46.100371+00:00
-- url     : https://prove2.me/submissions/3dc05688-2a67-435c-9cb9-3aa548a08b5d

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (X : Scheme.{u})
variable {X}
open GroundTheory.Arith.SchemeCoh.Pic
namespace GroundTheory.Arith.SchemeCoh.Pic
theorem _root_.solution (p : Pic X) : ∃ (L : X.Modules) (hL : IsInvertibleSheaf L), mk L hL = p := by
  obtain ⟨v, L, hL, hv⟩ := p
  refine ⟨L, hL, Subtype.ext (Units.ext ?_)⟩
  exact hv
end GroundTheory.Arith.SchemeCoh.Pic
