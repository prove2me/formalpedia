-- Prove2me | solution 2 for GroundTheory.PAdicHodge.frobeniusEquiv_symm_iterate_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:05.920343+00:00
-- url     : https://prove2.me/submissions/c1768b42-86e5-4ba0-80ee-2ffb5012c77c

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
omit [CompleteSpace K] [IsDiscreteValuationRing (normInteger K)] [CharZero K]
theorem solution {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    (a : R) (n : ℕ) : ((frobeniusEquiv R p).symm^[n] a) ^ p ^ n = a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
