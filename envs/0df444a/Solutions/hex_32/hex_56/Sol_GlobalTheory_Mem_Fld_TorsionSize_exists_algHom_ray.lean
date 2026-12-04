-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.TorsionSize.exists_algHom_ray
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:30.229155+00:00
-- url     : https://prove2.me/submissions/dd62a4ff-66b8-4b1d-86c1-77dc8a8bfc19

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AbelianUnramIn
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_b7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHost
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_74.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeDvdNatCastMem
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_9a.Thm_GlobalTheory_FieldSize_InRay_weberSet_subset
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_FieldSize_SmallField_exists_isRay_intermediateField
import Theorems.hex_c6.hex_64.Thm_GlobalTheory_Published_latticeCurve_j_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.TorsionSize
namespace GlobalTheory.Mem.Fld.TorsionSize
theorem _root_.solution (hR : RayField) (K : IntermediateField ℚ ℂ) [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (hd : discr K < -4) (L : PeriodPair)
    (hL : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z) (H : IntermediateField ℚ ℂ)
    (hH : H = K ⊔ ℚ⟮(GlobalTheory.latticeCurve L).j⟯) [Algebra K H]
    (hKH : ∀ x : K, ((algebraMap K H x : H) : ℂ) = x) (n : ℕ) (ho : Odd n) (h3 : 3 ≤ n) :
    ∃ (R : IntermediateField K ℂ) (_ : NumberField R) (_ : IsAbelianGalois K R),
      IsRay R (Ideal.span {(n : 𝓞 K)}) ∧ Nonempty (H →ₐ[K] R) := by
  have hn : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨R, _, _, hRay⟩ := SmallField.exists_isRay_intermediateField hR K _ hn
  have hsub := InRay.weberSet_subset K hK hd L hL n ho h3 R hRay
  have hle : H ≤ R.restrictScalars ℚ := by
    rw [hH]
    refine sup_le (fun x hx => R.algebraMap_mem (⟨x, hx⟩ : K)) ?_
    rw [IntermediateField.adjoin_simple_le_iff, GlobalTheory.Published.latticeCurve_j_eq, mul_div_assoc]
    exact mul_mem (ofNat_mem _ 1728) (hsub (Set.mem_insert _ _))
  exact ⟨R, inferInstance, inferInstance, hRay,
    ⟨{ toRingHom := (IntermediateField.inclusion hle).toRingHom
       commutes' := fun x => Subtype.ext (hKH x) }⟩⟩
end GlobalTheory.Mem.Fld.TorsionSize
