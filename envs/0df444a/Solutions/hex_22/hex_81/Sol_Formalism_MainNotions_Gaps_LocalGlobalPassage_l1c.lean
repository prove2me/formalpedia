-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:43.818058+00:00
-- url     : https://prove2.me/submissions/addb1bcf-87f2-4e4c-9c8a-ce5279f7a8e8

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
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution : CompletionSpanContainment (K := K) (F := F) v := by
  intro A W hW
  unfold locKC
  rw [Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  have h : Submodule.span K (A : Set F) ≤
      ((Submodule.span (v.adicCompletion K) (bcC v '' (A : Set F))).restrictScalars K).comap (bcC v) := by
    rw [Submodule.span_le]
    intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  exact h (hW hw)
end Formalism.MainNotions.Gaps.LocalGlobalPassage
