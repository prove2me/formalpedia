-- Prove2me | solution 1 for CVQKD.Components.finiteUnconditionalColumn_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:43:46.135462+00:00
-- url     : https://prove2.me/submissions/d7d145ef-e611-4259-8a15-5591e1dc4d68

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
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
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_22.hex_9e.Thm_CVQKD_Components_eveMarginal_entry_finiteProduct
import Theorems.hex_26.hex_d5.Thm_CVQKD_Components_hermitian_eq_of_occupationEntries
import Theorems.hex_b8.hex_0e.Thm_CVQKD_Components_productColumnOperator_entry
import Theorems.hex_c5.hex_c8.Thm_CVQKD_Components_productColumnOperator_hasSum
import Theorems.hex_ae.hex_a8.Thm_CVQKD_Components_twoModeThermalWeight_hasSum
import Theorems.hex_7e.hex_0c.Thm_CVQKD_Components_unconditionalEveColumn_hasSum
import Theorems.hex_f7.hex_cd.Thm_CVQKD_Components_unconditionalEveColumn_norm_sq

noncomputable section

section
/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem unconditionalEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => ‖unconditionalEveColumn Λ k‖ ^ 2) 1 := by
  simp only [unconditionalEveColumn_norm_sq Λ hΛ]
  exact twoModeThermalWeight_hasSum (unconditionalFirstRatio_nonneg Λ hΛ)
    (unconditionalFirstRatio_lt_one Λ hΛ) (unconditionalSecondRatio_nonneg Λ hΛ)
    (unconditionalSecondRatio_lt_one Λ hΛ)
end CVQKD.Components
end

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => rankOneHermitian (finiteUnconditionalColumn n Λ k)) (eveMarginal n Λ) := by
  let v : Fin n → (ℕ × ℕ) → CanonicalCopy 1 := fun _ => unconditionalEveColumn Λ
  have hv (i : Fin n) : HasSum (fun k => ‖v i k‖ ^ 2) 1 := unconditionalEveColumn_norm_hasSum Λ hΛ
  have hs (i : Fin n) : HasSum (fun k => rankOneHermitian (v i k)) (eveMarginal 1 Λ) :=
    unconditionalEveColumn_hasSum Λ hΛ
  have he : productColumnOperator n v = eveMarginal n Λ := by
    apply hermitian_eq_of_occupationEntries
    intro a b
    rw [productColumnOperator_entry n v (fun _ => eveMarginal 1 Λ) hv hs a b,
      eveMarginal_entry_finiteProduct n hn Λ hΛ a b]
  rw [← he]
  exact productColumnOperator_hasSum n v hv
