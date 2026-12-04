-- Prove2me | solution 1 for GlobalTheory.HeightCounting.HeckeLat.exists_integral_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:30:07.302674+00:00
-- url     : https://prove2.me/submissions/c74d5a6b-d1da-4c49-9356-618bd6c334b5

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
import Theorems.hex_81.hex_9b.Thm_GlobalTheory_HeightCounting_HeckeLat_exists_integral_functional
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat
namespace GlobalTheory.HeightCounting.HeckeLat
theorem _root_.solution {LL : Type} [Field LL] [NumberField LL] (L0 : IntermediateField ℚ LL) {O K : Type}
    [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] (rd : L0 →+* K) :
    ∃ lam : LL →+ K, lam 1 = 1 ∧ (∀ (c : L0) (y : LL), lam ((c : LL) * y) = rd c * lam y) ∧
      ∀ a : 𝓞 LL, ∃ o : O, algebraMap O K o = lam a := by
  letI : Algebra L0 (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp rd).toAlgebra
  haveI : Module.IsTorsionFree L0 (AlgebraicClosure K) := DivisionSemiring.to_moduleIsTorsionFree
  let ι : LL →ₐ[L0] AlgebraicClosure K := IsAlgClosed.lift
  let B := RingOfIntegers.basis LL
  let N : Submodule O (AlgebraicClosure K) := Submodule.span O (Set.range fun i => ι (B i : LL))
  have hint : ∀ a : 𝓞 LL, IsIntegral O (ι (a : LL)) := fun a =>
    ((RingOfIntegers.isIntegral_coe a).map (ι.toRingHom.toIntAlgHom)).tower_top
  have hN : ∀ n ∈ N, IsIntegral O n := by
    have : N ≤ (integralClosure O (AlgebraicClosure K)).toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hint _
    exact fun n hn => this hn
  have hmem : ∀ a : 𝓞 LL, ι (a : LL) ∈ N := by
    intro a
    rw [← B.sum_repr a]
    push_cast
    rw [map_sum]
    refine N.sum_mem fun i _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := fun i => ι (B i : LL)) i)) _
  obtain ⟨r, hr1, hr⟩ := exists_integral_functional (K := K) N (Submodule.fg_span (Set.finite_range _)) 1 one_ne_zero (by
    intro c hc
    have h := hN _ hc
    rw [← Algebra.algebraMap_eq_smul_one, isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective] at h
    exact IsIntegrallyClosed.isIntegral_iff.mp h)
  refine ⟨r.toAddMonoidHom.comp ι.toRingHom.toAddMonoidHom, ?_, fun c y => ?_, fun a => hr _ (hmem a)⟩
  · change r (ι 1) = 1
    rw [map_one, hr1]
  · change r (ι ((c : LL) * y)) = rd c * r (ι y)
    have h : ι (c : LL) = algebraMap K (AlgebraicClosure K) (rd c) := ι.commutes c
    rw [map_mul, h, ← Algebra.smul_def, map_smul, smul_eq_mul]
end GlobalTheory.HeightCounting.HeckeLat
