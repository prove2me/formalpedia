-- Prove2me | solution 1 for GlobalTheory.LineForm.TopInt.part_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:11:36.347486+00:00
-- url     : https://prove2.me/submissions/43694123-d97a-4b47-a437-7e531bc2e366

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Theorems.hex_16.hex_89.Thm_GlobalTheory_LineForm_TopInt_reDens_add
import Theorems.hex_f5.hex_3a.Thm_GlobalTheory_LineForm_TopInt_part_eq
import Theorems.hex_29.hex_75.Thm_GlobalTheory_LineForm_TopInt_good_lin
import Theorems.hex_88.hex_8c.Thm_GlobalTheory_LineForm_TopInt_glueMeas_mono
import Theorems.hex_c2.hex_0e.Thm_GlobalTheory_LineForm_TopInt_G_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal
open GlobalTheory.CxForm GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.TopInt
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M]
variable [BorelSpace M] [SecondCountableTopology M]
namespace GlobalTheory.LineForm.TopInt
theorem _root_.solution {α β : A.Fld} (hα : A.IsForm α) (hβ : A.IsForm β) (ε : ℤˣ) :
    A.part (α + β) ε ≤ A.part α ε + A.part β ε := by
  rw [part_eq A (α + β) ε (fun i v => ((ε : ℤ) : ℝ) * A.reDens α i v + ((ε : ℤ) : ℝ) * A.reDens β i v)
      fun i v => by rw [reDens_add, mul_add],
    part_eq A α ε (fun i v => ((ε : ℤ) : ℝ) * A.reDens α i v) fun _ _ => rfl,
    part_eq A β ε (fun i v => ((ε : ℤ) : ℝ) * A.reDens β i v) fun _ _ => rfl,
    ← G_add A (good_lin A hα _) (good_lin A hβ _)]
  exact glueMeas_mono A fun i y => ENNReal.ofReal_add_le
end GlobalTheory.LineForm.TopInt
