-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_vertical_center_eval_right_block08
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T12:43:14.018974+00:00
-- url     : https://prove2.me/submissions/e765d94f-ee84-4269-b2de-121985c74698

import Mathlib
import Definitions.hex_17.hex_94.Def_TaoFivePrimes_RHHighVerticalCenterValuesRight
import Definitions.hex_5d.hex_d9.Def_TaoFivePrimes_RHHighVerticalJetsRight
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem solution :
 ((List.range 1).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHHighVerticalCenter.evaluate RHHighVerticalCenterValuesRight.values (128+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 1).map (fun i=>(List.range 8).map (fun k=>
  RHHighContourCoefficientData.decode (((((RHHighVerticalJetsRight.rows)[(8*(128+i)+k)/512]?).getD [])[((8*(128+i)+k)%512)]?).getD 0)))) := by decide +kernel
#print axioms solution
