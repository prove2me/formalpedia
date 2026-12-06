-- Prove2me | solution 2 for GlobalTheory.T.mulVec_sub_mem_latticeCompletion_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:22.851249+00:00
-- url     : https://prove2.me/submissions/b96a4640-6db0-457d-a345-707d5aafd89d

import Mathlib
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecSubMemLatticeCompletionOfLattice
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_25.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecSubMemLatticeCompletionOfLatticeStatement
import Theorems.hex_67.hex_fb.Thm_GlobalTheory_LevExt_mulVec_sub_mem_hatV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) {k : ℕ} (L L' : Lt D.host.E k) (m : Matrix (Fin k) (Fin k) (AfE D)), (∀ x ∈ L, m *ᵥ toAf x - toAf x ∈ hatV L') → ∀ u ∈ hatV L, m *ᵥ u - u ∈ hatV L' := by
  first | exact @GlobalTheory.LevExt.mulVec_sub_mem_hatV | exact GlobalTheory.LevExt.mulVec_sub_mem_hatV | (intros; apply GlobalTheory.LevExt.mulVec_sub_mem_hatV <;> assumption)
end _root_.GlobalTheory.T
