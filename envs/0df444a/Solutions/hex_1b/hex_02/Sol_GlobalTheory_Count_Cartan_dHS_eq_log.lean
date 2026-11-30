-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dHS_eq_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:04:06.984083+00:00
-- url     : https://prove2.me/submissions/ec995fd1-c9ce-4bd4-841f-326de194019f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_80.hex_66.Thm_GlobalTheory_Count_Cartan_dHS_polar
import Theorems.hex_01.hex_d8.Thm_Formalism_REAL_mul_exp_neg_polarLog_mem_compact
import Theorems.hex_ca.hex_f8.Thm_Formalism_REAL_polar_decomposition_eq
import Theorems.hex_5b.hex_4c.Thm_Formalism_REAL_polar_log_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    dHS g = Real.sqrt (hs (polarLog g)) := by
  have hk := mul_exp_neg_polarLog_mem_compact hg
  have hL : (polarLog g).IsHermitian := polar_log_hermitian g
  conv_lhs => rw [polar_decomposition_eq (g := g)]
  exact dHS_polar hk.1 hL
end GlobalTheory.Count.Cartan
