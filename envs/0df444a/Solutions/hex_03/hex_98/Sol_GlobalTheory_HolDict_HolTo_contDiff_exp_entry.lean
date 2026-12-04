-- Prove2me | solution 1 for GlobalTheory.HolDict.HolTo.contDiff_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:03:16.912237+00:00
-- url     : https://prove2.me/submissions/ebc27912-d552-42c4-a968-3c81d22a715d

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.HolDict.HolTo
theorem _root_.solution (X : Mt n) (a b : Fin n) :
    ContDiff ℝ ∞ fun t : ℝ => NormedSpace.exp (t • X) a b := by
  letI : NormedRing (Mt n) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Mt n) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Mt n) := FiniteDimensional.complete ℝ _
  let L : Mt n →ₗ[ℝ] ℂ := { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [contDiff_iff_contDiffAt]
  intro t
  have hl : AnalyticAt ℝ (fun s : ℝ => s • X) t :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) X).analyticAt t
  have he : AnalyticAt ℝ (fun s : ℝ => NormedSpace.exp (s • X)) t :=
    AnalyticAt.comp (f := fun s : ℝ => s • X) (NormedSpace.exp_analytic (𝕂 := ℝ) _) hl
  exact (AnalyticAt.comp (f := fun s : ℝ => NormedSpace.exp (s • X))
    ((LinearMap.toContinuousLinearMap L).analyticAt _) he).contDiffAt
end GlobalTheory.HolDict.HolTo
