-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.NU_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:56.843405+00:00
-- url     : https://prove2.me/submissions/722e8224-d22f-4683-b25c-f72ad59295f2

import Mathlib
import Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
import Theorems.hex_5a.hex_e2.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_ne_zero_of_not_NU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
variable {K : Type*} [Field K] (S : JSetup K)
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
theorem _root_.solution {x y : K} (hxO : x ∈ S.O) (hx : ¬ S.NU x) (h : S.NU (x * y)) : S.NU y := by
  have hx0 : x ≠ 0 := S.ne_zero_of_not_NU hx
  have hxi : x⁻¹ ∈ S.O := S.hinv x hxO hx
  obtain ⟨a, ha, hxa⟩ := h
  refine ⟨x⁻¹ * a, S.O.mul_mem hxi ha, ?_⟩
  calc y = x⁻¹ * (x * y) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    _ = S.p * (x⁻¹ * a) := by rw [hxa]; ring
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
