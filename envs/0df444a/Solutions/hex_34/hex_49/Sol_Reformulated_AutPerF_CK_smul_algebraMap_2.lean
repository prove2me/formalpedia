-- Prove2me | solution 2 for Reformulated.AutPerF.CK.smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:23.210684+00:00
-- url     : https://prove2.me/submissions/52821e97-5f7c-4448-812e-961c91d767fe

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
theorem solution (g : GalK K) (x : K) :
    g • algebraMap K (CK K) x = algebraMap K (CK K) x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
