-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_coeff_prim_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:12.798875+00:00
-- url     : https://prove2.me/submissions/b5a112a0-5830-4407-9893-d50fd61518a5

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff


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
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (n : ℕ) : ‖T.coeff (ξ : Γ) n‖ ≤ 1 :=
  T.mem_int_iff.1 ξ.2 n
end GroundTheory.PAdicHodge.TeichLift
