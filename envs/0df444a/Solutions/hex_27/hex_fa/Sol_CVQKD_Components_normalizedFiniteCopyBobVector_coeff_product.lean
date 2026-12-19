-- Prove2me | solution 1 for CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:53.830776+00:00
-- url     : https://prove2.me/submissions/78500bd3-6d39-45e4-9fc1-4943e16e7a86

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c2.hex_35.Thm_CVQKD_Components_bobNormalizationCoefficient_record_product
import Theorems.hex_c8.hex_bb.Thm_CVQKD_Components_componentVector_coeff_finiteProduct
import Theorems.hex_eb.hex_dd.Thm_CVQKD_Components_conjugateFiniteCopyOutcome_record
import Theorems.hex_92.hex_6e.Thm_CVQKD_Components_opticalCoeff_record_product

noncomputable section

section
/-! Products of the actual Bob-only partial-bra coefficients, followed by
their proved positive probability normalization. Alice is still retained. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem partialBra_column_hasSum {M A C : Type*} [DecidableEq C]
    (x : Space M) (ψ : EveSpace (Occupation M) (EveSpace (Occupation A) (Space C)))
    (a : Occupation A) (e : Occupation C) :
    HasSum (fun b : Occupation M => conj (x b) * ψ b a e) ((eveBra x ψ) a e) := by
  classical
  let q : EveSpace (Occupation A) (Space C) := lp.single 2 a (occupationKet e)
  have h := (lp.summable_inner (𝕜 := ℂ) x (eveCoordinate q ψ)).hasSum
  rw [← lp.inner_eq_tsum, ← inner_eveBra] at h
  simp only [q, lp.inner_single_left, occupationKet_inner_vector,
    eveCoordinate_apply, RCLike.inner_apply'] at h
  exact h

private theorem finiteCopyBobVector_coeff_hasSum (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    HasSum (fun b : Occupation (Fin n) => conj (opticalCoeff (conjugateFiniteCopyOutcome n y) b) *
      componentVector n Λ (finiteCopyOccupationPair n (a,b)) e) (finiteCopyBobVector n Λ y a e) := by
  simpa only [opticalCoherent_apply, finiteCopyBobSplit_apply, finiteCopyBobVector] using
    partialBra_column_hasSum (opticalCoherent (conjugateFiniteCopyOutcome n y))
      (finiteCopyBobSplit n (componentVector n Λ)) a e

private theorem oneCopyBobVector_coeff_hasSum (Λ : ParameterMatrix) (y : Outcome 1)
    (a : Occupation (Fin 1)) (e : Occupation (ABModes 1)) :
    HasSum (fun b : Occupation (Fin 1) => conj (opticalCoeff (conjugateOneCopyOutcome y) b) *
      componentVector 1 Λ (oneCopyOccupationPair (a,b)) e) (oneCopyBobVector Λ y a e) := by
  simpa only [opticalCoherent_apply, oneCopyBobSplit_apply, oneCopyBobVector] using
    partialBra_column_hasSum (opticalCoherent (conjugateOneCopyOutcome y))
      (oneCopyBobSplit (componentVector 1 Λ)) a e

private theorem finiteCopyBobVector_coeff_product (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    finiteCopyBobVector n Λ y a e = ∏ i : Fin n,
      oneCopyBobVector Λ (recordCopy n y i) (outcomeOccupationCopies n a i) (copyOccupationCopies n e i) := by
  have h := finiteCopyBobVector_coeff_hasSum n Λ y a e
  have hi (i : Fin n) := oneCopyBobVector_coeff_hasSum Λ (recordCopy n y i)
    (outcomeOccupationCopies n a i) (copyOccupationCopies n e i)
  have hp := (outcomeOccupationCopies n).hasSum_iff.mpr
    (finiteProduct_hasSum_complex n _ _ hi)
  apply h.unique
  convert hp using 1
  ext b
  rw [opticalCoeff_record_product n, componentVector_coeff_finiteProduct n hn Λ hΛ]
  simp only [Function.comp_def, conjugateFiniteCopyOutcome_record, copyOccupationCopies_pair,
    map_prod, Finset.prod_mul_distrib]
end CVQKD.Components
end

/-! Products of the actual Bob-only partial-bra coefficients, followed by
their proved positive probability normalization. Alice is still retained. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    normalizedFiniteCopyBobVector n Λ y a e = ∏ i : Fin n,
      normalizedOneCopyBobVector Λ (recordCopy n y i)
        (outcomeOccupationCopies n a i) (copyOccupationCopies n e i) := by
  simp only [normalizedFiniteCopyBobVector, normalizedOneCopyBobVector,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [bobNormalizationCoefficient_record_product n Λ hΛ y,
    finiteCopyBobVector_coeff_product n hn Λ hΛ y]
  exact (Finset.prod_mul_distrib).symm
