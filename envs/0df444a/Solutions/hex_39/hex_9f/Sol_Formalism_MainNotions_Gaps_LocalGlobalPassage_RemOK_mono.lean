-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.RemOK.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:51:57.179134+00:00
-- url     : https://prove2.me/submissions/b616e4c8-6177-4b96-bad5-bc0ae64438f0

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
namespace RemOK
theorem _root_.solution {n : ℕ} {v : HeightOneSpectrum (𝓞 K)} {M Th : Submodule (𝓞 K) (Fin n → K)} {E' E : ℕ} {ρ : ℝ}
    (hE : E' ≤ E) (h : RemOK v M Th E' ρ) : RemOK v M Th E ρ := by
  intro W
  refine (h W).trans ?_
  have h1 : (E' : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have h2 : (0 : ℝ) ≤ (finrank K W : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]
end RemOK
end Formalism.MainNotions.Gaps.LocalGlobalPassage
