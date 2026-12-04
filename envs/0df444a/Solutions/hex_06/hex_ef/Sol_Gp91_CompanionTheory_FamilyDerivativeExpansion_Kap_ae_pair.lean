-- Prove2me | solution 1 for Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap.ae_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:39:02.018153+00:00
-- url     : https://prove2.me/submissions/a2f37488-1d10-450e-81d4-ee05540c8dbb

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_36.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_6f.hex_c6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrepDiscreteSeriesSumStatement
import Definitions.hex_71.hex_43.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorRawOfFrepStatement
import Definitions.hex_f5.hex_eb.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsKTypeNonzeroBesselStatement
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_f2.hex_08.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSumDecompositionStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_d2.hex_df.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimate
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.CompanionTheory Gp91.CompanionTheory.FamilyDerivativeExpansion Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap
namespace Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap
theorem _root_.solution {k r : ℕ} {U V : Set (Mx k r)} {μ ν : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hμ : PI.BesselPeriodGGP.IsHaarOn U μ) (hν : PI.BesselPeriodGGP.IsHaarOn V ν) :
    ∀ᵐ p ∂(μ.prod ν), Matrix.of p.1 ∈ U ∧ Matrix.of p.2 ∈ V := by
  haveI := hμ.1
  haveI := hν.1
  have h1 : ∀ᵐ x ∂μ, Matrix.of x ∈ U := ae_iff.2 hμ.2.2.1
  have h2 : ∀ᵐ x ∂ν, Matrix.of x ∈ V := ae_iff.2 hν.2.2.1
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
end Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap
