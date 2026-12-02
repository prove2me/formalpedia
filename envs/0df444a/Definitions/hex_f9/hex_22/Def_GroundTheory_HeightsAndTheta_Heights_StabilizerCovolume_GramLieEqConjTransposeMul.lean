-- Prove2me | Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T11:35:44.814306+00:00
-- url     : https://prove2.me/theorems/f922c650-ad62-50cc-bbdc-ad6218fd913e
-- title:
--   Gram Lie Eq Conj Transpose Mul
-- statement:
--   Definitions and structural lemmas for Gram Lie Eq Conj Transpose Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
namespace HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
omit [NumberField Em] [IsCMField Em] in
theorem conj_comp_conj_comp (σ : Em →+* ℂ) : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by
  ext x
  simp
def embEquiv : Ψ ⊕ Ψ ≃ (Em →+* ℂ) :=
  Equiv.ofBijective (Sum.elim A.emb fun τ => (starRingEnd ℂ).comp (A.emb τ)) (by
    constructor
    · rintro (τ | τ) (τ' | τ') h
      · simp only [Sum.elim_inl] at h
        exact congrArg Sum.inl (A.emb_inj h)
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd ⟨τ, h⟩ ((A.cmType (A.emb τ')).1 ⟨τ', rfl⟩)
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd ⟨τ', h.symm⟩ ((A.cmType (A.emb τ)).1 ⟨τ, rfl⟩)
      · simp only [Sum.elim_inr] at h
        have h' : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (A.emb τ)) =
            (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (A.emb τ')) := by rw [h]
        rw [conj_comp_conj_comp, conj_comp_conj_comp] at h'
        exact congrArg Sum.inr (A.emb_inj h')
    · intro σ
      by_cases h : ∃ τ, A.emb τ = σ
      · obtain ⟨τ, rfl⟩ := h
        exact ⟨Sum.inl τ, rfl⟩
      · have h2 : ∃ τ, A.emb τ = (starRingEnd ℂ).comp σ := by
          by_contra h'
          exact h ((A.cmType σ).2 h')
        obtain ⟨τ, hτ⟩ := h2
        refine ⟨Sum.inr τ, ?_⟩
        show (starRingEnd ℂ).comp (A.emb τ) = σ
        rw [hτ, conj_comp_conj_comp])
@[simp] theorem embEquiv_inl (τ : Ψ) : A.embEquiv (Sum.inl τ) = A.emb τ := rfl
@[simp] theorem embEquiv_inr (τ : Ψ) : A.embEquiv (Sum.inr τ) = (starRingEnd ℂ).comp (A.emb τ) := rfl
end HermDatum
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
theorem hodgeInner_add_left (z : (Σ k, ι k) → ℂ) (v v' w : Fin D.N → Em) :
    D.hodgeInner z (v + v') w = D.hodgeInner z v w + D.hodgeInner z v' w := by
  have h : ∀ τ, (fun b => D.herm.emb τ (v b) + D.herm.emb τ (v' b)) =
      (fun b => D.herm.emb τ (v b)) + fun b => D.herm.emb τ (v' b) := by
    intro τ; rfl
  simp only [hodgeInner, Pi.add_apply, map_add, h, Matrix.mulVec_add, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, Complex.add_re, mul_add]
theorem hodgeInner_add_right (z : (Σ k, ι k) → ℂ) (v w w' : Fin D.N → Em) :
    D.hodgeInner z v (w + w') = D.hodgeInner z v w + D.hodgeInner z v w' := by
  have h : ∀ τ, (fun b => D.herm.emb τ (w b) + D.herm.emb τ (w' b)) =
      (fun b => D.herm.emb τ (w b)) + fun b => D.herm.emb τ (w' b) := by
    intro τ; rfl
  simp only [hodgeInner, Pi.add_apply, map_add, h, Matrix.mulVec_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Complex.add_re]
def hodgeAdd (z : (Σ k, ι k) → ℂ) : (Fin D.N → Em) →+ (Fin D.N → Em) →+ ℝ :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (D.hodgeInner z v) (D.hodgeInner_add_right z v))
    (fun v v' => AddMonoidHom.ext fun w => D.hodgeInner_add_left z v v' w)
end FullerData
end GroundTheory.Heights₂.Heights.NineStatements


