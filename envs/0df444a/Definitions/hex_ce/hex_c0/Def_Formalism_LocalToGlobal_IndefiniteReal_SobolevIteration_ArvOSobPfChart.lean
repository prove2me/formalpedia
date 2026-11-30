-- Prove2me | Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:50.507134+00:00
-- url     : https://prove2.me/theorems/cec0595d-bd84-51bb-851c-9b2a3eab0aea
-- title:
--   Arv OSob Pf Chart
-- statement:
--   Definitions and structural lemmas for Arv OSob Pf Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfChart.lean

import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul
import Theorems.hex_d6.hex_95.Thm_Formalism_IndefR_Tow_SobPf_zero_mem_lieG
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped NNReal
namespace Formalism.IndefR.Tow.SobPf
namespace Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
def lieSub (G : Matrix (Fin n) (Fin n) ℂ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := lieG G
  add_mem' := by
    intro X Y hX hY
    have hX' : Xᴴ * G + G * X = 0 := hX
    have hY' : Yᴴ * G + G * Y = 0 := hY
    show (X + Y)ᴴ * G + G * (X + Y) = 0
    rw [conjTranspose_add, add_mul, mul_add]
    calc _ = (Xᴴ * G + G * X) + (Yᴴ * G + G * Y) := by abel
      _ = 0 := by rw [hX', hY', add_zero]
  zero_mem' := zero_mem_lieG G
  smul_mem' := by
    intro c X hX
    have h := CCRuleCW.lie_smul G X hX c
    rw [Complex.coe_smul] at h
    exact h
end Chart
end Formalism.IndefR.Tow.SobPf
end


