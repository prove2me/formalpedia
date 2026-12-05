-- Prove2me | solution 1 for GlobalTheory.LevelType.IsLift.apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:30.154334+00:00
-- url     : https://prove2.me/submissions/84bbff71-d35f-490e-bd66-404386d3ffb7

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Theorems.hex_60.hex_3e.Thm_GlobalTheory_LevelType_IsLift_inv_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]
namespace GlobalTheory.LevelType
namespace IsLift
theorem _root_.solution (hp : resCard F = p) {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL n F) W}
    {v : W} (hv : ∀ h ∈ KOne F n, π h v = v) {g : GL n (ZMod p)} {h h' : GL n F} (H : IsLift g h) (H' : IsLift g h') :
    π h v = π h' v := by
  have hk := H.inv_mul_mem hp H'
  calc π h v = π h (π (h⁻¹ * h') v) := by rw [hv _ hk]
    _ = π (h * (h⁻¹ * h')) v := by rw [map_mul π h (h⁻¹ * h'), Module.End.mul_apply]
    _ = π h' v := by rw [mul_inv_cancel_left]
end IsLift
end GlobalTheory.LevelType
