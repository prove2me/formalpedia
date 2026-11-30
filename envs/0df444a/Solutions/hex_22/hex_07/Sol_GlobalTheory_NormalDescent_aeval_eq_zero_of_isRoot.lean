-- Prove2me | solution 1 for GlobalTheory.NormalDescent.aeval_eq_zero_of_isRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:07:14.652108+00:00
-- url     : https://prove2.me/submissions/879a2d93-eda8-423a-ba06-e41104bfd92f

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.NormalDescent
theorem _root_.solution (φ : A →+* B) (hφ : φ.Finite) (K Ω : Type) [Field K] [Algebra A K] [Field Ω]
    [Algebra A Ω] [Algebra K Ω] [IsScalarTower A K Ω] (b : B) (h : A[X]) (hh : eval₂ φ b h = 0) (μ : Ω)
    (hμ : ((charK φ hφ K b).map (algebraMap K Ω)).IsRoot μ) :
    aeval μ h = 0 := by
  let := φ.toAlgebra
  have : Module.Finite A B := hφ
  have hb : aeval b h = 0 := by
    rw [aeval_def]
    exact hh
  have h1 : aeval ((1 : K) ⊗ₜ[A] b) h = 0 := by
    have e := Polynomial.aeval_algHom_apply
      (Algebra.TensorProduct.includeRight : B →ₐ[A] K ⊗[A] B) b h
    rw [hb, map_zero] at e
    exact e
  have hK : aeval (Algebra.lmul K (K ⊗[A] B) (1 ⊗ₜ b)) (h.map (algebraMap A K)) = 0 := by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap, h1, map_zero]
  have hΩ : aeval ((Algebra.lmul K (K ⊗[A] B) (1 ⊗ₜ b)).baseChange Ω)
      ((h.map (algebraMap A K)).map (algebraMap K Ω)) = 0 := by
    have e := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom K Ω (K ⊗[A] B))
      (Algebra.lmul K (K ⊗[A] B) (1 ⊗ₜ b)) (h.map (algebraMap A K))
    rw [hK, map_zero, ← Polynomial.aeval_map_algebraMap Ω] at e
    exact e
  have hroot : ((Algebra.lmul K (K ⊗[A] B) (1 ⊗ₜ b)).baseChange Ω).charpoly.IsRoot μ := by
    rw [LinearMap.charpoly_baseChange]
    exact hμ
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hroot).exists_hasEigenvector
  have e := Module.End.aeval_apply_of_hasEigenvector
    (p := (h.map (algebraMap A K)).map (algebraMap K Ω)) hv
  rw [hΩ, LinearMap.zero_apply, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.eval_map_algebraMap] at e
  · exact absurd e hv.2
end GlobalTheory.NormalDescent
