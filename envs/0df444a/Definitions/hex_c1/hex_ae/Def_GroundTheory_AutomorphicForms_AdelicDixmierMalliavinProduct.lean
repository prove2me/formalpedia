-- Prove2me | Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
-- name    : GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:34:38.342135+00:00
-- url     : https://prove2.me/theorems/c1aef13c-1746-5fb5-aeeb-c42b4683a280
-- title:
--   Adelic Dixmier Malliavin Product
-- statement:
--   Definitions and structural lemmas for Adelic Dixmier Malliavin Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def IsSmooth (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B) (f : G → ℂ) : Prop :=
  (∀ b : B, letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ fun a : A => f (e.symm (a, b))) ∧
  ∃ V : Subgroup B, IsOpen (V : Set B) ∧ IsCompact (V : Set B) ∧
    ∀ x : G, ∀ v ∈ V, f (x * e.symm (1, v)) = f x
def tensorFun (e : G ≃ₜ* A × B) (u : A → ℂ) (w : B → ℂ) (x : G) : ℂ := u (e x).1 * w (e x).2
theorem continuous_tensorFun (e : G ≃ₜ* A × B) {u : A → ℂ} {w : B → ℂ} (hu : Continuous u)
    (hw : Continuous w) : Continuous (tensorFun e u w) :=
  (hu.comp (continuous_fst.comp e.continuous)).mul (hw.comp (continuous_snd.comp e.continuous))
theorem hasCompactSupport_tensorFun (e : G ≃ₜ* A × B) {u : A → ℂ} {w : B → ℂ}
    (hu : HasCompactSupport u) (hw : HasCompactSupport w) :
    HasCompactSupport (tensorFun e u w) := by
  refine HasCompactSupport.of_support_subset_isCompact ((hu.prod hw).image e.symm.continuous) ?_
  intro x hx
  refine ⟨e x, ?_, e.symm_apply_apply x⟩
  have h1 : u (e x).1 ≠ 0 := left_ne_zero_of_mul hx
  have h2 : w (e x).2 ≠ 0 := right_ne_zero_of_mul hx
  exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
def tensorCc (e : G ≃ₜ* A × B) (u : A → ℂ) (w : B → ℂ) (hu : Continuous u) (hw : Continuous w)
    (huc : HasCompactSupport u) (hwc : HasCompactSupport w) :
    CompactlySupportedContinuousMap G ℂ where
  toFun := tensorFun e u w
  continuous_toFun := continuous_tensorFun e hu hw
  hasCompactSupport' := hasCompactSupport_tensorFun e huc hwc
section Cosets
variable (V : Subgroup B)
def cosetInd (b : B) : B → ℂ := (b • (V : Set B)).indicator 1
theorem isClopen_coset (hVo : IsOpen (V : Set B)) (b : B) : IsClopen (b • (V : Set B)) :=
  ⟨(V.isClosed_of_isOpen hVo).smul b, hVo.smul b⟩
theorem continuous_cosetInd (hVo : IsOpen (V : Set B)) (b : B) : Continuous (cosetInd V b) :=
  (isClopen_coset V hVo b).continuous_indicator continuous_const
theorem hasCompactSupport_cosetInd (hVc : IsCompact (V : Set B)) (b : B) :
    HasCompactSupport (cosetInd V b) :=
  HasCompactSupport.of_support_subset_isCompact (hVc.smul b) (support_indicator_subset)
end Cosets
section Factors
variable [T2Space G]
end Factors
section Haar
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
end Haar
section SumConv
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
def IsSumConv (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (P : (G → ℂ) → Prop) (F : G → ℂ) :
    Prop :=
  ∃ (n : ℕ) (φ ψ : Fin n → CompactlySupportedContinuousMap G ℂ), (∀ i, P (φ i) ∧ P (ψ i)) ∧
    ∀ x, F x = ∑ i, conv μ (φ i) (ψ i) x
variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (P : (G → ℂ) → Prop)
end SumConv
section Conv
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
end Conv
section Main
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
end Main
end ProdSmooth
end
end GroundTheory.Automorphic


