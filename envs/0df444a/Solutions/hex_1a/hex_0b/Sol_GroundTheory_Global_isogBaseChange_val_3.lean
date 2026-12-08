-- Prove2me | solution 3 for GroundTheory.Global.isogBaseChange_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:48.756734+00:00
-- url     : https://prove2.me/submissions/a131edca-f575-4a28-82b1-bf8630a73bde

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable [DecidableEq F'] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
theorem solution (φ : Isogeny E E') :
    (isogBaseChange (F' := F') φ).1 = Point.map (W' := E') (bcEmb (F' := F') E) φ.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
