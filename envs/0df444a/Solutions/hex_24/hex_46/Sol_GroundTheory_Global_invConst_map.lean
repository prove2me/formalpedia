-- Prove2me | solution 1 for GroundTheory.Global.invConst_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:52.94196+00:00
-- url     : https://prove2.me/submissions/12efb0b5-1653-427c-b057-e275eb3f9574

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Theorems.hex_3a.hex_9b.Thm_GroundTheory_Global_invConst_isogBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F'] (σ : F →+* F') {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
omit [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F] [DecidableEq F']
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') : invConst (φ.map σ) = σ (invConst φ) := by
  let _ := σ.toAlgebra
  let _ := Classical.decEq F'
  exact invConst_isogBaseChange (F' := F') φ
end GroundTheory.Global
