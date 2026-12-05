-- Prove2me | solution 1 for GlobalTheory.T.smul_mem_hermitianLatticeAdelicCompletion_of_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:31.899881+00:00
-- url     : https://prove2.me/submissions/13992376-4f69-4749-9bf2-67f55de0ede4

import Mathlib
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLe
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_12.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement
import Theorems.hex_6f.hex_d8.Thm_GlobalTheory_LevkSmul_smul_mem_hatV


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
theorem _root_.solution : ∀ (D : D7) {k : ℕ} (L L' : Lt D.host.E k) (c : D.host.E), (∀ x ∈ L, c • x ∈ L') → ∀ u ∈ hatV L, ((1 : Af D.host.F) ⊗ₜ[D.host.F] c) • u ∈ hatV L' := by
  first | exact @GlobalTheory.LevkSmul.smul_mem_hatV | exact GlobalTheory.LevkSmul.smul_mem_hatV | (intros; apply GlobalTheory.LevkSmul.smul_mem_hatV <;> assumption)
end _root_.GlobalTheory.T
