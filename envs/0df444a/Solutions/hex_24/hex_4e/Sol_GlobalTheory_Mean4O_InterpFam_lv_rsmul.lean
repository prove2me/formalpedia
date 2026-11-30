-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.lv_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:57:05.477636+00:00
-- url     : https://prove2.me/submissions/3d493570-04cf-4ab7-8af4-33bc6cdc714e

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_51.hex_58.Thm_P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {P : LocPot X} {j : Fin A.n} {y : Fin e → ℂ} (hP : TwiceDifferentiableInChart A P j y) (c : ℝ) (w : Fin e → ℂ) :
    leviAt A (P.rsmul c) j y w = c * leviAt A P j y w :=
  ReciprocityTheory.AnForm.P.TailChernBound.levi_smul' c hP w
end GlobalTheory.Mean4O.InterpFam
