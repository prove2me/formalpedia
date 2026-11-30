-- Prove2me | solution 1 for GlobalTheory.FactorThetaChar.differentiableOn_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:40.341509+00:00
-- url     : https://prove2.me/submissions/8223baf0-c6b1-4b02-8a8d-6348883eec95

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_66.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvexStatement
import Definitions.hex_d6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundaryStatement
import Definitions.hex_34.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolutionStatement
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivialStatement
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivialStatement
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystem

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
open GlobalTheory GlobalTheory.FactorThetaChar
namespace GlobalTheory.FactorThetaChar
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap U τ) (x : Fl g) :
    DifferentiableOn ℂ (transl τ x) (cov U g) := by
  have hd : ∀ i k, DifferentiableOn ℂ (fun P : Pt E g => τ P.1 i k) (cov U g) := fun i k =>
    (hτ.2.1 i k).comp differentiableOn_fst fun P hP => hP.1
  refine differentiableOn_fst.prodMk (differentiableOn_snd.add ?_)
  refine differentiableOn_pi.2 fun i => ?_
  simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
  exact (DifferentiableOn.fun_sum fun k _ => (hd k i).const_mul _).add_const _
end GlobalTheory.FactorThetaChar
