-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.KPsi_le_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:17.044695+00:00
-- url     : https://prove2.me/submissions/fa5fba89-4b9f-40f0-9587-39ea6b126093

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_bf.hex_bc.Thm_GlobalTheory_Mem_FieldsEx_kummer_le_V
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_16.hex_41.Thm_GlobalTheory_Mem_FieldsEx_map_mem_pow
import Theorems.hex_7f.hex_39.Thm_GlobalTheory_Mem_FieldsEx_mul_mem_pow
import Theorems.hex_dd.hex_ac.Thm_GlobalTheory_Mem_FieldsEx_npow_mem_pow
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_Mem_FieldsEx_prod_mem_pow
import Theorems.hex_f2.hex_2b.Thm_GlobalTheory_Mem_Fld_cycField_le_kummerField
import Theorems.hex_f4.hex_53.Thm_GlobalTheory_Mem_Fld_imField_le_kummerField
import Theorems.hex_b7.hex_ef.Thm_GlobalTheory_Mem_Fld_kummerField_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {P : Pre} (D : FieldDat P) (C : Chars P)
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution (j : ℕ) : D.KPsi j ≤ D.V := by
  refine le_trans (sup_le (sup_le (imField_le_kummerField _ _) (cycField_le_kummerField _ _)) ?_) (kummer_le_V D)
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨i, hz⟩
  have hγ : (D.basis.γ i : P.host.E) ∈ powIdealElts P.host.E (D.basis.h i) :=
    ⟨(D.basis.γ i).ne_zero, D.basis.c i, by
      rw [← coe_toPrincipalIdeal, ← D.basis.pow_eq i, Units.val_pow_eq_pow_val]; rfl⟩
  refine kummerField_mono _ (classNumber_ne_zero _) (orderOf_dvd_card : D.basis.h i ∣ _) (mem_kummerField _ ?_ hz)
  have hσ : ∀ (σ : P.host.E ≃ₐ[ℚ] P.host.E) {x}, x ∈ powIdealElts P.host.E (D.basis.h i) →
      σ x ∈ powIdealElts P.host.E (D.basis.h i) := fun σ _ hx => map_mem_pow (σ : P.host.E →+* P.host.E) hx
  exact prod_mem_pow _ _ fun g _ => mul_mem_pow (npow_mem_pow (hσ _ hγ) _) (npow_mem_pow (hσ _ (hσ _ hγ)) _)
end GlobalTheory.Mem.FieldsEx
