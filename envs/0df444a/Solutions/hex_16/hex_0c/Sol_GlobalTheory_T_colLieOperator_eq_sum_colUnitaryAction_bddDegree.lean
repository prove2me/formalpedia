-- Prove2me | solution 1 for GlobalTheory.T.colLieOperator_eq_sum_colUnitaryAction_bddDegree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:33.501458+00:00
-- url     : https://prove2.me/submissions/cd1ab8f3-15a0-48f9-8813-b227caaebd72

import Mathlib
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_4d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegreeStatement
import Theorems.hex_58.hex_5f.Thm_GlobalTheory_DefLift_colLie_eq_sum_colSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (ι : Type) [Fintype ι] (m n d : ℕ) (τ : ι) (k l : Fin n), ∃ (s : Finset (Matrix.unitaryGroup (Fin n) ℂ)) (c : Matrix.unitaryGroup (Fin n) ℂ → ℂ), ∀ P : Pol ι m n, P.totalDegree ≤ d → ∑ g ∈ s, c g • colSub m τ g P = colLie m τ k l P := by
  first | exact @GlobalTheory.DefLift.colLie_eq_sum_colSub | exact GlobalTheory.DefLift.colLie_eq_sum_colSub | (intros; apply GlobalTheory.DefLift.colLie_eq_sum_colSub <;> assumption)
