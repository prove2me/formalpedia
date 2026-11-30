-- Prove2me | solution 1 for GroundTheory.Global.frobeniusIsogeny_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:35.489121+00:00
-- url     : https://prove2.me/submissions/596c62ea-e451-4f15-af4b-fed89ff704bc

import Mathlib
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius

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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
  [CharP F p]
namespace GroundTheory.Global
theorem _root_.solution {L : Type*} [Field L] [Algebra F L] [CharP L p] [DecidableEq L]
    (P : (E.baseChange L).toAffine.Point) (hP : IsGenPt E P) :
    (frobeniusIsogeny E p).app P hP = frobeniusPoint E p L P :=
  map_genEval_frobeniusGenPt E p P hP
end GroundTheory.Global
