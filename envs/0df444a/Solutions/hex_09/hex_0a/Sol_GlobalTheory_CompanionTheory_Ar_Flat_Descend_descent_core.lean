-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.descent_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:10.815184+00:00
-- url     : https://prove2.me/submissions/bfc0fd43-1fb8-41e6-b79e-74641f5af578

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution {K Ω C : Type} [Field K] [Field Ω] [Algebra K Ω] [Field C] [Algebra K C]
    [Nontrivial (Ω ⊗[K] C)] {ι : Type} (S : ι → Subring Ω) (hK : ∀ p k, algebraMap K Ω k ∈ S p)
    (e : ι → Ω) (he : ∀ p, e p ≠ 0) (τ υ : Ω ⊗[K] C) (hτυ : τ * υ = 1) (x y : ι → Ω ⊗[K] C)
    (hx : ∀ p, x p ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ a ∈ S p, ∃ c : C, z = a ⊗ₜ[K] c})
    (hy : ∀ p, y p ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ a ∈ S p, ∃ c : C, z = a ⊗ₜ[K] c})
    (hτ : ∀ p, τ = e p • x p) (hυ : ∀ p, e p • υ = y p)
    (H1 : ∀ a : Ω, a ≠ 0 → (∀ p, a ∈ S p) → ∃ k : K, a = algebraMap K Ω k)
    (H2 : ∀ t : Ω, t ≠ 0 → (∀ p, t / e p ∈ S p ∧ e p / t ∈ S p) → ∀ u : Ω, (∀ p, u / e p ∈ S p) →
      ∃ k : K, u = algebraMap K Ω k * t) :
    ∃ (t : Ω) (c : C), t ≠ 0 ∧ (∀ p, t / e p ∈ S p ∧ e p / t ∈ S p) ∧ τ = t ⊗ₜ[K] c := by
  classical
  let b := Module.Basis.ofVectorSpace K C
  let B := Algebra.TensorProduct.basis Ω b
  have hcoord : ∀ p z, z ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ a ∈ S p, ∃ c : C, z = a ⊗ₜ[K] c} →
      ∀ j, B.repr z j ∈ S p := by
    intro p z hz j
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, c, rfl⟩ := hz
      rw [Algebra.TensorProduct.basis_repr_tmul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact mul_mem ha (hK p _)
    | zero => simp [zero_mem]
    | add u v _ _ hu hv =>
      rw [map_add, Finsupp.add_apply]
      exact add_mem hu hv
  have hτ0 : τ ≠ 0 := fun h => one_ne_zero (by rw [← hτυ, h, zero_mul] : (1 : Ω ⊗[K] C) = 0)
  have hυ0 : υ ≠ 0 := fun h => one_ne_zero (by rw [← hτυ, h, mul_zero] : (1 : Ω ⊗[K] C) = 0)
  have hne : ∀ z : Ω ⊗[K] C, z ≠ 0 → ∃ j, B.repr z j ≠ 0 := by
    intro z hz
    by_contra h
    push_neg at h
    exact hz (B.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨j, hj⟩ := hne τ hτ0
  obtain ⟨k, hk⟩ := hne υ hυ0
  have ht : ∀ l p, B.repr τ l / e p ∈ S p := by
    intro l p
    have : B.repr τ l / e p = B.repr (x p) l := by
      rw [hτ p, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (he p)]
    rw [this]
    exact hcoord p _ (hx p) l
  have hu : ∀ l p, e p * B.repr υ l ∈ S p := by
    intro l p
    have : e p * B.repr υ l = B.repr (y p) l := by
      rw [← hυ p, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [this]
    exact hcoord p _ (hy p) l
  set t := B.repr τ j with ht_def
  set u := B.repr υ k with hu_def
  have hm : ∀ p, t * u ∈ S p := by
    intro p
    have h := mul_mem (ht j p) (hu k p)
    have e1 : B.repr τ j / e p * (e p * B.repr υ k) = t * u := by
      rw [← ht_def, ← hu_def]
      field_simp [he p]
    rwa [e1] at h
  obtain ⟨κ, hκ⟩ := H1 (t * u) (mul_ne_zero hj hk) hm
  have hκ0 : algebraMap K Ω κ ≠ 0 := by
    rw [← hκ]
    exact mul_ne_zero hj hk
  have hr : ∀ p, t / e p ∈ S p ∧ e p / t ∈ S p := by
    intro p
    refine ⟨ht j p, ?_⟩
    have e1 : e p / t = (e p * u) * algebraMap K Ω κ⁻¹ := by
      rw [map_inv₀, ← hκ]
      field_simp [he p, hj, hk]
    rw [e1]
    exact mul_mem (hu k p) (hK p _)
  have hl : ∀ l, ∃ c : K, B.repr τ l = algebraMap K Ω c * t := fun l => H2 t hj hr _ fun p => ht l p
  choose c hc using hl
  refine ⟨t, ∑ l ∈ (B.repr τ).support, c l • b l, hj, hr, ?_⟩
  have hsum : τ = ∑ l ∈ (B.repr τ).support, B.repr τ l • B l := by
    conv_lhs => rw [← B.linearCombination_repr τ]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [TensorProduct.tmul_sum]
  refine hsum.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [hc l, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
