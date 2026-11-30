-- Prove2me | Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:06:39.468542+00:00
-- url     : https://prove2.me/theorems/beab4701-7433-5272-b100-392697d16cad
-- title:
--   Clozel Cohomological Of
-- statement:
--   Definitions and structural lemmas for Clozel Cohomological Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/ClozelCohomologicalOf.lean

import Definitions.hex_9f.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_StepFormula
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
namespace PositivityTheory.Rg.Cz
def kap (E : Type) [Field E] [NumberField E] (a : ℕ) (τ : E →+* ℂ) (k : Kinf E a) : Matrix (Fin a) (Fin a) ℂ :=
  k.1.map (coord τ)
abbrev barE (E : Type) [Field E] : (E →+* ℂ) → (E →+* ℂ) := NumberField.ComplexEmbedding.conjugate
def KData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ),
  IsKD (barE E) (kap E a) ∧ CompactSpace (Kinf E a)
def GKData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a),
  IsGK (barE E) (kap E a) (fun τ => cx τ (lieOp π)) (fun k => π.op (.cpt k))
def WhitLie : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a),
  ∃ ℓ : π.V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ τ, IsWh (cx τ (lieOp π)) ℓ
def CharInt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a),
  (CG.mk π).IsRegAlg → ∃ l : (E →+* ℂ) → Fin a → ℤ, (∀ τ, Function.Injective (l τ)) ∧
    ∀ τ, HasChar (cx τ (lieOp π)) fun k => (l τ k : ℂ)
def IsUnitTw {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (π : CuspSub E a) : Prop :=
  ∃ (H : π.V →ₗ⋆[ℂ] π.V →ₗ[ℂ] ℂ) (σ : ℝ), (∀ φ ψ, starRingEnd ℂ (H φ ψ) = H ψ φ) ∧ (∀ φ, φ ≠ 0 → 0 < (H φ φ).re) ∧
    ∀ (X : Lie E a) φ ψ, H (lieOp π X φ) ψ + H φ (lieOp π X ψ) = (σ * ∑ τ : E →+* ℂ, ∑ i, coord τ (X i i)) * H φ ψ
def UnitTw : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ π : CuspSub E a,
  IsUnitTw π
def IsSmall {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (π : CuspSub E a) (Ξ : AlgRep E a) : Prop :=
  (∀ X : Matrix (Fin a) (Fin a) (Cinf E), Ξ.dmat (toL (star X)) = (Ξ.dmat (toL X))ᴴ) ∧
  ∀ τ : E →+* ℂ, ∃ c t : ℝ,
    (∑ i, ∑ j, cx τ (lieOp π) i j * cx τ (lieOp π) j i = algebraMap ℂ _ (c : ℂ)) ∧
    (∑ i, cx τ (lieOp π) i i = algebraMap ℂ _ (t : ℂ)) ∧
    (∑ i, cx τ Ξ.dmat i i = algebraMap ℂ _ (-t : ℂ)) ∧
    ∀ v : Fin Ξ.d → ℂ, (star v ⬝ᵥ ((∑ i, ∑ j, cx τ Ξ.dmat i j * cx τ Ξ.dmat j i) *ᵥ v)).re ≤ c * (star v ⬝ᵥ v).re
def Coef : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
  (l : (E →+* ℂ) → Fin a → ℤ) (s : ℤ), (∀ τ, HasChar (cx τ (lieOp π)) fun k => (l τ k : ℂ)) →
  KTypeData (barE E) (kap E a) (fun k => π.op (.cpt k)) l s →
  ∃ (Ξ : AlgRep E a) (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))),
    IsSmall π Ξ ∧ IsCochain (tensorK π Ξ) ω ∧ ω ≠ 0
def Kuga : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (Ξ : AlgRep E a),
  IsUnitTw π → IsSmall π Ξ → ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))),
    IsCochain (tensorK π Ξ) ω → ω ≠ 0 → IsCohFor π Ξ
end PositivityTheory.Rg.Cz
end


