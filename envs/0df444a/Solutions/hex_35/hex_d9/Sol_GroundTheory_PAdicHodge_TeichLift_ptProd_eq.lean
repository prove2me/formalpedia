-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptProd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:40.859643+00:00
-- url     : https://prove2.me/submissions/8e85de00-28f8-4f4d-939f-21fed6d6313b

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_42.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_unitProd_mul_inv
import Theorems.hex_86.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_eq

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (l : List T.Pt) : T.ptProd ρ0 l = T.normProd ρ0 l * T.unitProdInv ρ0 l := by
  rw [normProd_eq, mul_assoc, unitProd_mul_inv, mul_one]
end GroundTheory.PAdicHodge.TeichLift
