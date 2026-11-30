-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.map_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:38.848903+00:00
-- url     : https://prove2.me/submissions/be92729f-ac3e-4822-94e2-2f5a9b35a208

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Theorems.hex_06.hex_78.Thm_GroundTheory_Global_map_bcEmb_genericPoint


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
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) :
    (mulIsogeny E n hn).map σ = mulIsogeny (E.map σ) n hn := by
  let _ := σ.toAlgebra
  let _ := Classical.decEq F'
  apply Subtype.ext
  show Point.map (W' := E) (bcEmb (F' := F') E) (n • genericPoint E) =
    n • genericPoint (E.baseChange F')
  rw [map_zsmul, map_bcEmb_genericPoint]
  rfl
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
