-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.rootOne_mem_ray
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:56:27.518534+00:00
-- url     : https://prove2.me/submissions/39e6e973-4623-426d-8f72-2e12548ad4e9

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
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_Mem_FieldsEx_exists_gens_le
import Theorems.hex_12.hex_ef.Thm_GlobalTheory_Mem_FieldsEx_aut_eq_one
import Theorems.hex_39.hex_18.Thm_GlobalTheory_Mem_BaseExt_isAlgebraic_exp
import Theorems.hex_08.hex_b8.Thm_GlobalTheory_Mem_Fld_IsRayFieldIn_isRayField
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_Mem_Fld_natIdeal_ne_bot
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField
import Theorems.hex_90.hex_69.Thm_GlobalTheory_T_absNorm_modEq_one_of_principal_rayClass
import Theorems.hex_82.hex_7c.Thm_GlobalTheory_T_closure_frobeniusElements_eq_top
import Theorems.hex_0f.hex_e2.Thm_GlobalTheory_T_rootsOfUnity_mem_rayClassField_of_multiple
import Theorems.hex_64.hex_a5.Thm_GlobalTheory_exists_galois_subfield_conj_stable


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
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution [IsTotallyComplex E] (φ : E →+* ℂ) {n p : ℕ} (hn : n ≠ 0) (hp : p ∣ n)
    {M : IntermediateField ℚ ℂ} (hM : IsRayFieldIn φ (natIdeal E n) M) : rootOne p ∈ M := by
  classical
  have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero hn hp
  have := hM.numberField
  obtain ⟨SM, hSM, hle⟩ := exists_gens_le M
  obtain ⟨L, hfd, hgal, hS, -, -⟩ := GlobalTheory.exists_galois_subfield_conj_stable (insert (rootOne p) SM) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [isAlgebraic_exp p, hSM z hz])
  have hML : M ≤ L := hle L fun z hz => hS z (Finset.mem_insert_of_mem hz)
  have : NumberField L := {}
  let := algOf φ M hM.emb_mem
  let := algOf φ L fun x => hML (hM.emb_mem x)
  let : Algebra M L := (IntermediateField.inclusion hML).toRingHom.toAlgebra
  have : IsScalarTower E M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  have hq : natIdeal E n ≤ Ideal.span {(p : 𝓞 E)} :=
    Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast hp)
  have hfin : {v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ natIdeal E n}.Finite :=
    Ideal.finite_factors (natIdeal_ne_bot hn)
  obtain ⟨x, hx⟩ := GlobalTheory.T.rootsOfUnity_mem_rayClassField_of_multiple E M L _ p hp0 hq hM.isRayField
    (GlobalTheory.T.closure_frobeniusElements_eq_top E L _ hfin fun F _ _ _ => aut_eq_one _ hfin F) (GlobalTheory.T.absNorm_modEq_one_of_principal_rayClass E _ p hq)
    ⟨rootOne p, hS _ (Finset.mem_insert_self _ _)⟩
    (Subtype.ext (Complex.isPrimitiveRoot_exp p hp0).pow_eq_one)
  have e : (x : ℂ) = rootOne p := congrArg Subtype.val hx
  exact e ▸ x.2
end GlobalTheory.Mem.FieldsEx
