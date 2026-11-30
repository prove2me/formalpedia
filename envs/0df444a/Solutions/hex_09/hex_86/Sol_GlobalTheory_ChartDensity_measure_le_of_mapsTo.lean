-- Prove2me | solution 1 for GlobalTheory.ChartDensity.measure_le_of_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:08:54.325933+00:00
-- url     : https://prove2.me/submissions/2d291c8b-fb01-4d38-96d0-69de5f99730a

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
namespace GlobalTheory.ChartDensity
theorem _root_.solution {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} {μ : Measure (PI.MtM m)}
    (hμ : PI.IsHaarOnM S μ) {s : Matrix (Fin m) (Fin m) ℂ} (hs : s ∈ S) {B C : Set (PI.MtM m)}
    (h : ∀ x ∈ B, PI.lmulQ s x ∈ C) : μ B ≤ μ C := by
  have hc : Continuous (PI.lmulQ s) :=
    Continuous.matrix_mul (A := fun _ => s) (B := fun x : PI.MtM m => Matrix.of x) continuous_const continuous_id
  calc μ B ≤ μ (PI.lmulQ s ⁻¹' C) := measure_mono h
    _ ≤ μ.map (PI.lmulQ s) C := Measure.le_map_apply hc.measurable.aemeasurable C
    _ = μ C := by rw [hμ.2.2.2 s hs]
end GlobalTheory.ChartDensity
