-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.sh_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:23.766189+00:00
-- url     : https://prove2.me/submissions/10c1d187-bbdd-41dd-834f-1812d9387e12

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank
import Theorems.hex_05.hex_9c.Thm_GlobalTheory_PhiGam_PolarCount_vv_ne
import Theorems.hex_87.hex_d9.Thm_GlobalTheory_PhiGam_PolarCount_vv_eq
import Theorems.hex_f4.hex_fb.Thm_GlobalTheory_PhiGam_PolarCount_coe_smul
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_PhiGam_PolarCount_mem_sh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution {a b : ℤ} (h : a ≤ b) (N : Submodule k⟦X⟧ V) : sh b N ≤ sh a N := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_sh.1 hx
  obtain ⟨m, rfl⟩ := Int.le.dest h
  refine mem_sh.2 ⟨(PowerSeries.X ^ m : k⟦X⟧) • y, N.smul_mem _ hy, ?_⟩
  rw [← coe_smul, smul_smul, zpow_add₀ vv_ne, zpow_natCast, vv_eq, map_pow]
end GlobalTheory.PhiGam.PolarCount
