-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.endConst_latticeEndEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:01.989451+00:00
-- url     : https://prove2.me/submissions/fc2b0251-6727-4c78-983b-ca943f5ed595

import Mathlib
import Definitions.hex_97.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Theorems.hex_77.hex_39.Thm_GroundTheory_Global_Elliptic_homConst_latticeEndEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
universe u
variable {E : WeierstrassCurve ℂ} [E.IsElliptic]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : PeriodPair) (α : latticeEnd L) :
    endConst (weierstrassCurve L) (latticeEndEquiv L α) = α :=
  homConst_latticeEndEquiv L α
end GroundTheory.Global.Elliptic
