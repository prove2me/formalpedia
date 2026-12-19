-- Prove2me | solution 1 for CVQKD.Operator.normalizedGaussianDomination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:04.997874+00:00
-- url     : https://prove2.me/submissions/8da2f4d7-561d-435e-9e84-6d96bbbd54a6

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_63.hex_67.Thm_CVQKD_Operator_finiteEnergyOperatorDomination
import Theorems.hex_14.hex_99.Thm_CVQKD_Operator_normalizedGaussianDomination_of_mass_and_domination
import Theorems.hex_88.hex_b0.Thm_CVQKD_Operator_truncatedMeasure_univ

noncomputable section

/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    IsProbabilityMeasure (normalizedMeasure n η) ∧
    Integrable (coherentRankOne n) (normalizedMeasure n η) ∧
    normalizedOperator n η = ∫ A, coherentRankOne n A ∂normalizedMeasure n η ∧
    0 ≤ normalizedOperator n η ∧
    positiveOperatorTrace (normalizedOperator n η) = 1 ∧
    pairCutoffProjection n K ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η ∧
    (Module.finrank ℂ (pairCutoff n K) : ℝ) ≤
      normalizingMass n η / (1 - errorBound n K η) :=
  normalizedGaussianDomination_of_mass_and_domination n hn K hη0 hη1 herr
    (truncatedMeasure_univ hn hη0.le hη1)
    (finiteEnergyOperatorDomination n hn K hη0 hη1).1
