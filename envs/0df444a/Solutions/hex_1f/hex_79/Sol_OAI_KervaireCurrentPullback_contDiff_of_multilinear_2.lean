-- Prove2me | solution 2 for OAI.KervaireCurrentPullback.contDiff_of_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T21:06:01.413501+00:00
-- url     : https://prove2.me/submissions/82aa24b1-6ba8-46ef-899f-64682c964eda

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/CurrentPullback.lean:L30-L46
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireCurrentPullback.contDiff_of_multilinear. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback

-- ---- from OAI.GroupTheory.Kervaire.CurrentPullback ----
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff

namespace KervaireCurrentPullback

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The finite-dimensional alternating-map subspace is split by a continuous linear map.
This lets ordinary multilinear calculus establish smooth pullback without a manifold API. -/
lemma contDiff_of_multilinear {n : ℕ} [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    {f : E → F [⋀^Fin n]→L[ℝ] H}
    (hf : ContDiff ℝ ∞ (fun x ↦ (f x).toContinuousMultilinearMap)) :
    ContDiff ℝ ∞ f := by
  let : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H) :=
    FiniteDimensional.of_injective ((ContinuousMultilinearMap.toMultilinearMapLinear : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H →ₗ[ℝ] _))
      ContinuousMultilinearMap.toMultilinearMap_injective
  let L : (F [⋀^Fin n]→L[ℝ] H) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H := toContinuousMultilinearMapCLM ℝ
  obtain ⟨R, hR⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr toContinuousMultilinearMap_injective)
  let R' := R.toContinuousLinearMap
  convert R'.contDiff.comp hf using 1
  funext x
  exact (DFunLike.congr_fun hR (f x)).symm

end KervaireCurrentPullback

open MeasureTheory NormedSpace
open scoped ContDiff

namespace KervaireUnitaryTangent

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  [StarRing B] [ContinuousStar B] [StarModule ℝ B]

end KervaireUnitaryTangent

open Module Set ContinuousAlternatingMap
namespace KervaireAlternatingSpan
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end KervaireAlternatingSpan

namespace KervaireHorizontalCurrent
open MeasureTheory ContinuousAlternatingMap VectorField
open KervaireUnitaryHaarCurrent KervaireUnitaryTangent KervaireCurrentPullback
open scoped ContDiff
variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
  [CompactSpace (unitary B)] [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]
  {μ : Measure (unitary B)} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

attribute [local instance] OAI.KervaireHorizontalCurrent.instNormedAlgebraRat_oAI
end KervaireHorizontalCurrent

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireCurrentPullback
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff


theorem solution : type_of% @_root_.OAI.KervaireCurrentPullback.contDiff_of_multilinear := @_root_.OAI.KervaireCurrentPullback.contDiff_of_multilinear
