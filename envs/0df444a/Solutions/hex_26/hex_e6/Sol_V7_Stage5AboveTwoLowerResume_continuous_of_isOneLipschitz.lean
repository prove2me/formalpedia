-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.continuous_of_isOneLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:43:13.481406+00:00
-- url     : https://prove2.me/submissions/9ae60188-c1eb-4594-aacb-36a10a687d18

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p : ℝ} (hp : 1 ≤ p)
    {ell : Point d → ℝ} (hlip : IsOneLipschitz p ell) : Continuous ell := by
  let K : NNReal := ⟨lpAmbientConstant p d, lpAmbientConstant_nonneg p d⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (hlip x y).trans (lpNorm_le_ambientConstant hp (x - y))
end V7.Stage5AboveTwoLowerResume
