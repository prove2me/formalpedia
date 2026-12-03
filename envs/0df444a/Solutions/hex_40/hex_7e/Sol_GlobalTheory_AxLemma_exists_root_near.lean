-- Prove2me | solution 1 for GlobalTheory.AxLemma.exists_root_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:45:56.486698+00:00
-- url     : https://prove2.me/submissions/4d0de2cb-9bad-413d-89ba-cee18a9a1364

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
import Theorems.hex_61.hex_69.Thm_GlobalTheory_RootNormPowerBound_exists_root_norm_sub_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.AxLemma
theorem _root_.solution [IsAlgClosed K] (p : K[X]) (hp : 0 < p.natDegree) (x : K) :
    ∃ b ∈ p.roots, ‖p.leadingCoeff‖ * ‖b - x‖ ^ p.natDegree ≤ ‖p.eval x‖ := by
  first
  | exact @_root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le
  | exact _root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le
  | (apply _root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le <;> assumption)
  | (intros; apply _root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le <;> assumption)
  | (intros; apply @_root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.RootNormPowerBound.exists_root_norm_sub_pow_le ..)
end GlobalTheory.AxLemma
