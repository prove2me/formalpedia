-- Prove2me | solution 2 for GlobalTheory.CompanLoc.smul_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:38.726616+00:00
-- url     : https://prove2.me/submissions/7547af15-c113-455e-9d39-4873707a7504

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
import Theorems.hex_3f.hex_d0.Thm_Reformulated_AutPerF_CK_smul_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {W : Type*} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W] (c : 𝓞 E) (w : W) :
    c • w = (c : E) • w := by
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
