-- Prove2me | solution 1 for GlobalTheory.FactorDegreeZero.differentiableOn_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:41:54.186804+00:00
-- url     : https://prove2.me/submissions/682382de-eda1-4cab-b5ab-be4d88d8e2f5

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FactorDegreeZero
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : ∀ i j, DifferentiableOn ℂ (fun b => τ b i j) U) (x : Fl g) :
    DifferentiableOn ℂ (transl τ x) (cov U g) := by
  have hper : DifferentiableOn ℂ (fun b => per (τ b) x) U := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (hτ j i).const_mul _).add_const _
  exact differentiableOn_fst.prodMk (differentiableOn_snd.add
    (hper.comp differentiableOn_fst fun P hP => hP.1))
end GlobalTheory.FactorDegreeZero
