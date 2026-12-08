-- Prove2me | solution 3 for GroundTheory.PAdicHodge.frobeniusEquiv_symm_iterate_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:48.196477+00:00
-- url     : https://prove2.me/submissions/daa74058-6394-447f-8d8a-47e5b5157d95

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold frobeniusEquiv; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
