-- Prove2me | solution 1 for CVQKD.Components.finiteUnconditionalColumn_gram
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:45.453725+00:00
-- url     : https://prove2.me/submissions/4c333e73-deeb-4250-9b0c-db4df10687ad

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_6b.hex_fd.Thm_CVQKD_Components_productEveColumn_gram
import Theorems.hex_13.hex_74.Thm_CVQKD_Components_unconditionalEveColumn_gram

noncomputable section

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j k : Fin n → ℕ × ℕ) :
    inner ℂ (finiteUnconditionalColumn n Λ j) (finiteUnconditionalColumn n Λ k) =
      if j = k then (finiteUnconditionalWeight n Λ j : ℂ) else 0 := by
  have h := productEveColumn_gram n (fun _ => unconditionalEveColumn Λ) (fun _ => unconditionalWeight Λ)
    (fun _ j k => by
      by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using unconditionalEveColumn_gram Λ hΛ j k) j k
  by_cases hjk : j = k <;>
    simpa only [hjk, if_true, if_false, finiteUnconditionalColumn, finiteUnconditionalWeight] using h
