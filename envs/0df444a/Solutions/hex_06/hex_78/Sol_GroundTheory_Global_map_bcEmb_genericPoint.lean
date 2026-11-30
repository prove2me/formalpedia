-- Prove2me | solution 1 for GroundTheory.Global.map_bcEmb_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:54:14.641522+00:00
-- url     : https://prove2.me/submissions/73896bb3-2062-4f76-938b-eaedc1f2d174

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Theorems.hex_5a.hex_92.Thm_GroundTheory_Arith_Abelian_map_liftPoint_genericPoint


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
variable (E : WeierstrassCurve F) [E.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution [DecidableEq F'] :
    Point.map (bcEmb (F' := F') E) (genericPoint E) =
      (genericPoint (E.baseChange F') :
        (E.baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) :=
  map_liftPoint_genericPoint E _ _
end GroundTheory.Global
