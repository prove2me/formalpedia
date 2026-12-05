-- Prove2me | solution 1 for GlobalTheory.SgnFun.prod_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:19:22.428614+00:00
-- url     : https://prove2.me/submissions/14db759b-3c66-41fb-ae7e-60c0e2593668

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_ce.hex_58.Thm_GlobalTheory_SgnFun_oneP_sgn_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem solution (hL : SgnLaw θ true V) {k : ℕ} (τs : Fin k → D.what₂.Tau)
    (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ) (g : GA D (sgn true V)) (t : Fin k → ℝ) :
    ofSgn true V (g * (List.ofFn fun i => oneP θ (sgn true V) (τs i) (Xs i) (t i)).prod) =
      ofSgn true V g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod := by
  rw [map_mul, map_list_prod, List.map_ofFn]
  congr 2
  exact congrArg List.ofFn (funext fun i => oneP_sgn_true hL _ _ _)
