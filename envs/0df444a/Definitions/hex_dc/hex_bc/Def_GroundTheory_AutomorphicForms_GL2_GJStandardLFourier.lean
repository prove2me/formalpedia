-- Prove2me | Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:23.050038+00:00
-- url     : https://prove2.me/theorems/dcbccded-f6f4-5f45-b3b9-ae59e7b193e1
-- title:
--   GJStandard LFourier
-- statement:
--   Definitions and structural lemmas for GJStandard LFourier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLFourier.lean

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_82.hex_4c.Thm_GroundTheory_Automorphic_GLnLocal_mem_integralMatrices
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1d.hex_a4.Thm_GroundTheory_LocalField_CongrData_smul
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dd.hex_06.Thm_GroundTheory_LocalField_selfDualMeasure_integers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K) in

def ramifiedPlaces : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors (K := K)
    ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toFinset
instance fact_isOpen_integralMatrices : Fact (∀ v : HeightOneSpectrum (𝓞 K),
    IsOpen (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))) :=
  ⟨RestrictedProduct.isOpen_coe_of_forall (Fin n) (AdelicGLn.mem_integralMatrices_adicCompletion K n)
    (fun _ ↦ Valued.isOpen_valuationSubring _)⟩
instance measurableSpace_finMatRes : MeasurableSpace (Πʳ v : HeightOneSpectrum (𝓞 K),
    [Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))]) :=
  _root_.borel _
instance borelSpace_finMatRes : BorelSpace (Πʳ v : HeightOneSpectrum (𝓞 K),
    [Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))]) :=
  ⟨rfl⟩
variable (K n) in

def finMatHomeomorph : (Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) ≃ₜ
    Πʳ v : HeightOneSpectrum (𝓞 K), [Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))] :=
  (matrixCoordHomeomorph (Fin n) (FiniteAdeleRing (𝓞 K) K)).symm.trans
    (RestrictedProduct.matrixHomeomorph (Fin n) (AdelicGLn.mem_integralMatrices_adicCompletion K n)
      (fun _ ↦ Valued.isOpen_valuationSubring _))
variable (K n) in

def finMatEquiv : (Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) ≃ₜ+
    Πʳ v : HeightOneSpectrum (𝓞 K), [Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))] :=
  { (finMatHomeomorph K n).toEquiv with
    map_add' := fun x y ↦ RestrictedProduct.ext _ _ fun v ↦ by
      ext i j
      rfl
    continuous_toFun := (finMatHomeomorph K n).continuous
    continuous_invFun := (finMatHomeomorph K n).symm.continuous }
variable (K n) in

def finMatHaar : Measure (Πʳ v : HeightOneSpectrum (𝓞 K), [Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))]) :=
  (finiteMeasurePi K (ι := Fin n × Fin n)).map (finMatEquiv K n)
instance isAddHaarMeasure_finMatHaar : (finMatHaar K n).IsAddHaarMeasure := by
  unfold finMatHaar
  infer_instance
theorem coe_integralMatrices_eq_pi {F : Type*} [Field F] [ValuativeRel F] :
    (integralMatrices F n : Set (Matrix (Fin n) (Fin n) F)) =
      (Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin n ↦ (𝒪[F] : Set F) :
        Set (Fin n → Fin n → F)) :=
  Set.ext fun _ ↦ ⟨fun h i _ j _ ↦ (mem_integralMatrices F n).1 h i j,
    fun h ↦ (mem_integralMatrices F n).2 fun i j ↦ h i (Set.mem_univ i) j (Set.mem_univ j)⟩
variable (K n) in

def matVol (v : HeightOneSpectrum (𝓞 K)) : ℝ≥0∞ :=
  matrixMeasure (selfDualMeasure (localAdelicChar K v))
    (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
theorem matVol_eq (v : HeightOneSpectrum (𝓞 K)) :
    matVol K n v = ∏ _i : Fin n, ∏ _j : Fin n,
      selfDualMeasure (localAdelicChar K v) (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
  rw [matVol, coe_integralMatrices_eq_pi, matrixMeasure]
  erw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
theorem matVol_ne_zero (v : HeightOneSpectrum (𝓞 K)) : matVol K n v ≠ 0 := by
  rw [matVol_eq, selfDualMeasure_integers]
  refine Finset.prod_ne_zero_iff.2 fun _ _ ↦ Finset.prod_ne_zero_iff.2 fun _ _ ↦ ?_
  exact ENNReal.coe_ne_zero.2 (selfDualMeasure_coeff_ne_zero _)
theorem matVol_ne_top (v : HeightOneSpectrum (𝓞 K)) : matVol K n v ≠ ⊤ := by
  rw [matVol_eq, selfDualMeasure_integers]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top
variable (K n) in

def locMeas (v : HeightOneSpectrum (𝓞 K)) : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (matVol K n v)⁻¹ • matrixMeasure (selfDualMeasure (localAdelicChar K v))
instance isAddHaarMeasure_matrixMeasure_selfDual (v : HeightOneSpectrum (𝓞 K)) :
    (matrixMeasure (selfDualMeasure (localAdelicChar K v)) :
      Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K))).IsAddHaarMeasure := by
  unfold matrixMeasure
  have h : ∀ _ : Fin n, (Measure.pi fun _ : Fin n ↦
      selfDualMeasure (localAdelicChar K v)).IsAddHaarMeasure := fun _ ↦ inferInstance
  exact Measure.pi.isAddHaarMeasure
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ selfDualMeasure (localAdelicChar K v))
instance isAddHaarMeasure_locMeas (v : HeightOneSpectrum (𝓞 K)) : (locMeas K n v).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 (matVol_ne_top v))
    (ENNReal.inv_ne_top.2 (matVol_ne_zero v))
def entriesAtT (v : HeightOneSpectrum (𝓞 K)) (z : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  Matrix.of fun i j ↦ z (j, i) v
variable (K n) in

def finConstF : ℝ :=
  (finMatHaar K n).real {X | ∀ v, X v ∈
      (integralMatrices (v.adicCompletion K) n : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))} *
    ∏ v ∈ ramifiedPlaces K, ((matVol K n v).toReal)⁻¹
variable (K n) in

def swapCLE : (Fin n × Fin n → mixedSpace K) ≃L[ℝ] (Fin n × Fin n → mixedSpace K) :=
  (LinearEquiv.funCongrLeft ℝ (mixedSpace K) (Equiv.prodComm (Fin n) (Fin n))).toContinuousLinearEquiv
def archMatrixFourier (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ)) : 𝓢(Fin n × Fin n → mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (swapCLE K n) (mixedFourierPiSchwartz K φ)
end GJStandardL
end
end GroundTheory.Automorphic


