-- Prove2me | solution 1 for Besicovitch.isOpen_rootBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:55.611155+00:00
-- url     : https://prove2.me/submissions/2f4032a2-220b-4940-b29e-378327d6b31f

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution (x y : X) (r : ℝ) :
    IsOpen (rootBallUnion x y r) :=
  Metric.isOpen_ball.union Metric.isOpen_ball
end Besicovitch
