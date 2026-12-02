-- Prove2me | Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls
-- name    : Besicovitch_BPC_RootBalls
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:12:24.784353+00:00
-- url     : https://prove2.me/theorems/cc1e3ef5-6b8c-5b0b-b217-337efddf6822
-- title:
--   Root Balls
-- statement:
--   Definitions and structural lemmas for Root Balls, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/RootBalls.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
set_option autoImplicit false
@[expose] public section
@[expose] public section
namespace Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
def rootBallUnion (x y : X) (r : ℝ) : Set X :=
  Metric.ball x r ∪ Metric.ball y r
end Besicovitch


