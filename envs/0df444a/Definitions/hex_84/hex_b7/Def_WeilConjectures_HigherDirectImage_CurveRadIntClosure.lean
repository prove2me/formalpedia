-- Prove2me | Definitions.hex_84.hex_b7.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosure
-- name    : WeilConjectures_HigherDirectImage_CurveRadIntClosure
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:26.627872+00:00
-- url     : https://prove2.me/theorems/84b7b838-eef1-5bd9-b4d8-f78f7e96436b
-- title:
--   $\operatorname{Spec}\bar\kappa\to\operatorname{Spec}\kappa$ for $\kappa$ separably closed
-- statement:
--   For $\kappa$ separably closed, `specBar κ`: $\operatorname{Spec}\bar\kappa\to\operatorname{Spec}\kappa$ is integral, surjective and universally injective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f4.hex_0a.Def_WeilConjectures_HigherDirectImage_CurveRadInt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\operatorname{Spec}\bar\kappa\to\operatorname{Spec}\kappa$ for $\kappa$ separably closed -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (κ : Type u) [Field κ]

/-- The morphism `Spec κ̄ → Spec κ`. -/
abbrev specBar : Spec (.of (AlgebraicClosure κ)) ⟶ Spec (.of κ) :=
  Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ)))

/-- `Spec κ̄ → Spec κ` is integral. Registered as an instance. -/
instance isIntegralHom_specBar : IsIntegralHom (specBar κ) :=
  IsIntegralHom.SpecMap_iff.2 fun x ↦ Algebra.IsIntegral.isIntegral x

/-- `Spec κ̄ → Spec κ` is surjective. Registered as an instance. -/
instance surjective_specBar : Surjective (specBar κ) :=
  ⟨fun _ ↦ ⟨(default : PrimeSpectrum (AlgebraicClosure κ)),
    Subsingleton.elim (α := PrimeSpectrum κ) _ _⟩⟩

/-- `Spec κ̄ → Spec κ` is universally injective. Registered as an instance. -/
instance universallyInjective_specBar [IsSepClosed κ] : UniversallyInjective (specBar κ) := by
  refine ((tfae_universallyInjective (specBar κ)).out 0 1).2 ?_
  intro K _ a b h
  dsimp only at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b]
  congr 1
  have h' := Spec.map_injective h
  exact CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap κ
    (AlgebraicClosure κ) K (congrArg CommRingCat.Hom.hom h'))

variable {κ} [IsSepClosed κ] {Y : Scheme.{u}} (c : Y ⟶ Spec (.of κ))

end WeilConjectures.HigherDirectImage.Res


