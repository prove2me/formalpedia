-- Prove2me | solution 2 for BornVolume.measurable_gBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:51.26787+00:00
-- url     : https://prove2.me/submissions/e6152719-9a55-4b17-8692-68b49f248f8f

module
public import Definitions.hex_b5.hex_c5.Def_BornVolumeLean_Volume_MomentMarginalUniform
public import Definitions.hex_13.hex_05.Def_BornVolumeLean_MeasureTheory_PiCurry
public import Definitions.hex_03.hex_4b.Def_BornVolumeLean_Volume_MomentBridgeN
set_option autoImplicit false
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open BornVolume
theorem solution : Measurable gBlock := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gBlock; first | fun_prop | continuity | measurability | simp_all | aesop)
