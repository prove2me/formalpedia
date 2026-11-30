-- Prove2me | Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
-- name    : Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:28.049346+00:00
-- url     : https://prove2.me/theorems/780b3a1c-9b7a-513f-8545-7c36bfbbe23e
-- title:
--   In Cone Refl
-- statement:
--   Definitions and structural lemmas for In Cone Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/InConeRefl.lean

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_79.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_ExplicitFunctionSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
namespace PositivityTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def InCone (abelian₂ η : Fin n → ℝ) : Prop :=
  ∃ c : Fin n → Fin n → ℕ, (∀ a b, c a b ≠ 0 → a < b) ∧ η = abelian₂ + ∑ a, ∑ b, (c a b : ℝ) • Formalism.REAL.root a b
def KeyFor (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) : Prop :=
  ∀ S : Submodule ℂ (L2 ε), FiniteDimensional ℂ S → S ≤ Hlam ε Ψ T.w → Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S →
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module ℂ N) (e : S →ₗ[ℂ] N) (φ : N),
      (∀ S' : Submodule ℂ (L2 ε), S' ≤ S → Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S' → S' ≠ ⊥ →
        ∃ x : S, (x : L2 ε) ∈ S' ∧ e x ≠ 0) ∧
      (∀ (η : Fin n → ℝ) (x : S), Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) η (x : L2 ε) → e x ≠ 0 →
        InCone (lowK ε lam) η) ∧
      ∀ x : S, Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) (lowK ε lam) (x : L2 ε) → ∃ c : ℂ, e x = c • φ
def Key : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam)) (μ : Fin n → ℤ),
    S7.IsHCParam lam → S7.IsMu lam μ → IsPsiFor ε lam T (S7.PsiM T μ) → KeyFor ε lam T (S7.PsiM T μ)
def Hilb : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), S7.IsHCParam lam → IsPsiFor ε lam T Ψ → KeyFor ε lam T Ψ →
      Formalism.MainNotions.S.IsDS ε lam (sigLam ε Ψ T.w) ∧
        ∀ (η : Fin n → ℝ) (S : Submodule ℂ (Hlam ε Ψ T.w)), Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ T.w) η S →
          InCone (lowK ε lam) η
end PositivityTheory.RgDs


