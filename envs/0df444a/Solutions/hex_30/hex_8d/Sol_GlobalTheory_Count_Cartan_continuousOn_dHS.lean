-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.continuousOn_dHS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:10:31.650162+00:00
-- url     : https://prove2.me/submissions/cb430d56-f16f-48b3-be4c-9a3868edf7cf

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_1b.hex_02.Thm_GlobalTheory_Count_Cartan_dHS_eq_log
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_32.hex_8b.Thm_Formalism_REAL_continuousOn_polarLog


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
theorem _root_.solution (ε : Fin n → Bool) : ContinuousOn (dHS (n := n)) {g | inUJ ε g} := by
  have hcs : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => hs M) := by
    unfold hs
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem i j).norm).pow 2
  have h : ContinuousOn (fun g => Real.sqrt (hs (polarLog g))) {g | inUJ ε g} :=
    (Real.continuous_sqrt.comp hcs).comp_continuousOn (continuousOn_polarLog ε)
  exact h.congr fun g hg => dHS_eq_log hg
end GlobalTheory.Count.Cartan
