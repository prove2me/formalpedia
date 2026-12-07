-- Prove2me | solution 2 for GroundTheory.Global.map_toAlgHom_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:03.98781+00:00
-- url     : https://prove2.me/submissions/c0ad2ddc-d2d5-456f-ad16-6e512e6868ef

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
omit [IsAlgClosed Ω]
theorem solution (F₁ : IntermediateField F Ω) (W : WeierstrassCurve F) :
    (W.baseChange F₁).map (algebraMap F₁ Ω) = W.baseChange Ω := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
