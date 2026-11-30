-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilUnimod.map_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:46:49.187068+00:00
-- url     : https://prove2.me/submissions/fd27e341-b0c8-4386-bb3f-65e4da79cd09

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.CompanionTheory.NilUnimod
theorem _root_.solution (μ : Measure H) [μ.IsHaarMeasure] (g : H) :
    Measure.map (· * g) μ = Measure.modularCharacter g • μ := by
  have h := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) μ) μ
  rw [← Measure.modularCharacterFun_eq_haarScalarFactor μ g] at h
  exact h
end GlobalTheory.CompanionTheory.NilUnimod
