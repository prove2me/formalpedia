-- Prove2me | solution 1 for CVQKD.Energy.integrable_weightedDensity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:02.742081+00:00
-- url     : https://prove2.me/submissions/12c6dac3-86d2-4a40-ac6f-ce67ddd02575

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_aa.hex_70.Thm_CVQKD_Energy_integrable_opticalDensity_volume

noncomputable section

/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem solution {a : Amplitudes M → ℝ} (ha : Measurable a)
    (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1) (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (weightedDensity M a ρ) volume := by
  apply ((integrable_opticalDensity_volume ρ).norm.const_mul
    ((Real.pi ^ Fintype.card M)⁻¹)).mono' (stronglyMeasurable_weightedDensity ha ρ).aestronglyMeasurable
  filter_upwards with α
  change ‖(a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity ρ α‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hb α).1 (by positivity))]
  exact mul_le_mul_of_nonneg_right
    (by simpa using (mul_le_mul_of_nonneg_right (hb α).2
      (show 0 ≤ (Real.pi ^ Fintype.card M)⁻¹ from by positivity))) (norm_nonneg _)
