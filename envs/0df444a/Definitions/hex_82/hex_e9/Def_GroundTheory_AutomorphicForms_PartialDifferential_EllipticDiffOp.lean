-- Prove2me | Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:15:28.457036+00:00
-- url     : https://prove2.me/theorems/82e9a4a4-4a57-4591-a537-c25beb928d56
-- title:
--   Elliptic Diff Op
-- statement:
--   Definitions and structural lemmas for Elliptic Diff Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply


set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem contDiff_mul_of_tsupport {Ω : Set E} (hΩ : IsOpen Ω) {a χ : E → ℂ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hχ : ContDiff ℝ ∞ χ) (hχΩ : tsupport χ ⊆ Ω) :
    ContDiff ℝ ∞ (fun x ↦ χ x * a x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hχ.contDiffAt.mul (ha.contDiffAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h ↦ hx (hχΩ h)
    have hev : (fun y ↦ χ y * a y) =ᶠ[nhds x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
def cutMul {Ω : Set E} (hΩ : IsOpen Ω) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (χ : 𝓢(E, ℂ))
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x ↦ χ x * a x) (hχc.mul_right)
    (contDiff_mul_of_tsupport hΩ ha χ.smooth' hχΩ)
end General
section MultiIndex
variable {n : ℕ}
def mabs (α : Fin n → ℕ) : ℕ := ∑ i, α i
def mdirList (α : Fin n → ℕ) : List (EuclideanSpace ℝ (Fin n)) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (α i) (EuclideanSpace.single i 1)
theorem length_mdirList (α : Fin n → ℕ) : (mdirList α).length = mabs α := by
  simp [mdirList, List.length_flatMap, mabs, Fin.sum_univ_def]
def mdir (α : Fin n → ℕ) : Fin (mabs α) → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ (mdirList α).get (Fin.cast (length_mdirList α).symm j)
def mpow (α : Fin n → ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := ∏ i, ξ i ^ α i
def pderiv (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  iteratedFDeriv ℝ (mabs α) f x (mdir α)
end MultiIndex
section OpS
variable {n : ℕ}
def opS (A : Finset (Fin n → ℕ)) (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ α ∈ A, smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
    iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir α ∘ Fin.rev)
def opST (A : Finset (Fin n → ℕ)) (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ α ∈ A, ((-1 : ℂ) ^ mabs α) • (iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)
    (mdir α ∘ Fin.rev) ∘L smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ))
end OpS
section Elliptic
variable {n : ℕ}
end Elliptic
section EllipticT
variable {n : ℕ}
end EllipticT
section DiffOp
variable {n : ℕ}
def diffOp (A : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ A, a α x * pderiv α f x
def diffOpT (A : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ A, (-1 : ℂ) ^ mabs α * pderiv α (fun y ↦ a α y * φ y) x
def prinSymbol (A : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ) (m : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ A with mabs α = m, a α x * (mpow α ξ : ℂ)
end DiffOp
end
end GroundTheory.Automorphic.Sobolev


