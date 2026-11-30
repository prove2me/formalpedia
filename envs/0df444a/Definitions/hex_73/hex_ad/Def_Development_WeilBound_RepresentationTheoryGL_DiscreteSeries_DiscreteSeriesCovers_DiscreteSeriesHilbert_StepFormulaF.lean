-- Prove2me | Definitions.hex_73.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepFormulaF
-- name    : Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepFormulaF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:31:16.186911+00:00
-- url     : https://prove2.me/theorems/73ade445-4244-5eae-87d9-c8facadf29ae
-- title:
--   Step Formula F
-- statement:
--   Definitions and structural lemmas for Step Formula F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/StepFormulaF.lean

import Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace PositivityTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
def V1 {n : ℕ} (ε : Fin n → Bool) {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) : Submodule ℂ (L2 ε) :=
  (datumV ε Ψ T.w).map (smD ε (rreg ε)).subtype
def StepStable : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), IsPsiFor ε lam T Ψ →
      ∀ g ∈ UJset ε, ∀ x ∈ Hlam ε Ψ T.w, rreg ε g x ∈ Hlam ε Ψ T.w
def StepDatum : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), IsPsiFor ε lam T Ψ →
      Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) (V1 ε Ψ)
def StepMoll : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (W S : Submodule ℂ (L2 ε)), IsClosed (W : Set (L2 ε)) →
    (∀ g ∈ UJset ε, ∀ x ∈ W, rreg ε g x ∈ W) → FiniteDimensional ℂ S → S ≤ W →
      Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S →
      ∃ A : L2 ε →ₗ[ℂ] L2 ε, (∀ k ∈ Kset ε, ∀ x, A (rreg ε k x) = rreg ε k (A x)) ∧
        (∀ x ∈ S, A x = 0 → x = 0) ∧ S.map A ≤ smD ε (rreg ε) ∧ S.map A ≤ W
def StepWtSpan : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (S : Submodule ℂ (L2 ε)), FiniteDimensional ℂ S → S ≤ smD ε (rreg ε) →
    Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S → ∀ (N : Type) [AddCommGroup N] [Module ℂ N] (e : S →ₗ[ℂ] N), e ≠ 0 →
      ∃ (ν : Fin n → ℝ) (x : S), Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) ν (x : L2 ε) ∧ e x ≠ 0
def StepCone : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), S7.IsHCParam lam → IsPsiFor ε lam T Ψ →
      KeyFor ε lam T Ψ → ∀ (η : Fin n → ℝ) (S : Submodule ℂ (L2 ε)), S ≤ Hlam ε Ψ T.w →
        Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) η S → InCone (lowK ε lam) η
def StepLowEq : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), S7.IsHCParam lam → IsPsiFor ε lam T Ψ →
      KeyFor ε lam T Ψ → ∀ S : Submodule ℂ (L2 ε), S ≤ Hlam ε Ψ T.w →
        Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) S → S = V1 ε Ψ
def StepIrred : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), IsPsiFor ε lam T Ψ →
      (∀ g ∈ UJset ε, ∀ x ∈ Hlam ε Ψ T.w, rreg ε g x ∈ Hlam ε Ψ T.w) →
      (∀ S : Submodule ℂ (L2 ε), S ≤ Hlam ε Ψ T.w →
        Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) S → S = V1 ε Ψ) →
      ∀ W : Submodule ℂ (L2 ε), W ≤ Hlam ε Ψ T.w → IsClosed (W : Set (L2 ε)) →
        (∀ g ∈ UJset ε, ∀ x ∈ W, rreg ε g x ∈ W) → W = ⊥ ∨ W = Hlam ε Ψ T.w
def StepFormulaF : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), IsPsiFor ε lam T Ψ →
      (∀ g ∈ UJset ε, ∀ x ∈ Hlam ε Ψ T.w, rreg ε g x ∈ Hlam ε Ψ T.w) →
      (∀ S : Submodule ℂ (L2 ε), S ≤ Hlam ε Ψ T.w →
        Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) S → S = V1 ε Ψ) →
      ∀ g ∈ UJset ε, ∀ v v' : T.V,
        inner ℂ (uniformisationL2 ε Ψ T.w v') (rreg ε g (uniformisationL2 ε Ψ T.w v)) =
          ((‖uniformisationL2 ε Ψ T.w T.w‖ ^ 2 : ℝ) : ℂ) * inner ℂ v' (Ψ g v)
def StepVogan : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam η : Fin n → ℝ), S7.IsHCParam lam → InCone (lowK ε lam) η →
    Formalism.MainNotions.S.vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam) ≤ Formalism.MainNotions.S.vNormSq ε η
end PositivityTheory.RgDs.Hilb


