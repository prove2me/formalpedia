-- Prove2me | solution 1 for CVQKD.Discrete.row_error
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:47.750036+00:00
-- url     : https://prove2.me/submissions/2e8b1803-70c0-4f26-b90c-6ab2e30b9e1e

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_54.hex_79.Thm_CVQKD_Discrete_assembled_difference
import Theorems.hex_89.hex_d8.Thm_CVQKD_Discrete_coherent_test
import Theorems.hex_a9.hex_64.Thm_CVQKD_Discrete_tested_meas
import Theorems.hex_9c.hex_61.Thm_CVQKD_Discrete_tested_square

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
omit [Fintype J]

theorem solution [IsFiniteMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) (W : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (j : J) (r : Words n m) :
    (∫⁻ y : Outcome n, mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j))) ≤
      ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, mass (W
        (testedRow T L (U j) (fun x => F x - G x) r y x)) ∂volume ∂μ := by
  let V := testedRow T L (U j) (fun x => F x - G x) r
  have hm := W.continuous.comp_aestronglyMeasurable
    (tested_meas T L (Wave.diff hf.1 hg.1) (U j) r)
  have he : AEMeasurable (Function.uncurry (fun x y => mass (W (V y x)))) (μ.prod volume) :=
    (hm.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_lintegral_swap he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [tested_square T L hf (U j) r,tested_square T L hg (U j) r,
    assembled_difference T L U hb hf hg j r] with y h1 h2 h3
  have hv : MemLp (V y) 2 μ := by
    refine (h1.sub h2).ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hy : y ∈ T.accepted r <;> simp [V,testedRow,rotatedRow,hy]
  have hw := W.comp_memLp' hv
  have hi : Integrable (fun x => ‖W (V y x)‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hw.1).mp hw
  change mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j)) ≤
    ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (‖W (V y x)‖^2) ∂μ
  rw [h3,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc)]
  exact ENNReal.ofReal_le_ofReal (coherent_test hb hv W hc)
