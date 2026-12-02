-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.foldLin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:41.805272+00:00
-- url     : https://prove2.me/submissions/25c4239d-4fb5-4c95-b392-7532c6b8db0c

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Theorems.hex_00.hex_b0.Thm_Formalism_IndefR_Tow_SobPf_one_mem_UH
import Theorems.hex_d6.hex_95.Thm_Formalism_IndefR_Tow_SobPf_zero_mem_lieG
import Theorems.hex_a0.hex_61.Thm_Formalism_IndefR_Tow_SobPf_expS_mem_UH
import Theorems.hex_1a.hex_17.Thm_P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f
import Theorems.hex_8e.hex_c9.Thm_Formalism_IndefR_Tow_OrbStPf_word_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution : FoldLin := by
  intro n H _ _ G π hπ l hl c u v hu hv
  have h := OrbStPf.word_lin (one_mem_UH G) (mul_mem_UH₂ G) hπ.2.1 (fun Y hY t => expS_mem_UH hY t) hπ.1 l hl
    (zero_mem_lieG G) hv hu c
  unfold dL
  rw [add_comm (c • u), h, add_comm]
end Formalism.IndefR.Tow.SobPf
