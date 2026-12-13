-- Prove2me | solution 2 for Reformulated.AutPerF.OCK.coe_ofInteger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:05.997499+00:00
-- url     : https://prove2.me/submissions/953e6ce3-163b-48d3-a080-f9756e00d9dd

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal Filter Topology
open Reformulated Reformulated.AutPerF
universe u v
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
theorem solution (x : unitBall K) :
    (OCK.ofInteger K x : CK K) = algebraMap K (CK K) x := by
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
  | (try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
