-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_trans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:29.217243+00:00
-- url     : https://prove2.me/submissions/01276b13-5e52-4987-a7f3-8a8be8be0871

import Mathlib
import Theorems.hex_e0.hex_6e.Thm_WeilConjectures_Etale_exists_triple_dominating_model
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_trans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayIndependentNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Transitivity of the model-independence isomorphisms -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P₁ P₂ P₃ S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j₁ : X ⟶ P₁) [IsOpenImmersion j₁] (p₁ : P₁ ⟶ S) [IsProper p₁]
    (j₂ : X ⟶ P₂) [IsOpenImmersion j₂] (p₂ : P₂ ⟶ S) [IsProper p₂]
    (j₃ : X ⟶ P₃) [IsOpenImmersion j₃] (p₃ : P₃ ⟶ S) [IsProper p₃]
    [LocallyOfFiniteType (p₁ ≫ w)] [LocallyOfFiniteType (p₂ ≫ w)] [LocallyOfFiniteType (p₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp₁ : LocallyProjective K p₁) (hp₂ : LocallyProjective K p₂) (hp₃ : LocallyProjective K p₃)
    (h₁₂ : j₁ ≫ p₁ = j₂ ≫ p₂) (h₂₃ : j₂ ≫ p₂ = j₃ ≫ p₃) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w j₁ p₁ j₂ p₂ hp₁ hp₂ h₁₂ E hE ≪≫ lerayIndependentNatIso w j₂ p₂ j₃ p₃ hp₂ hp₃ h₂₃ E hE =
      lerayIndependentNatIso w j₁ p₁ j₃ p₃ hp₁ hp₃ (h₁₂.trans h₂₃) E hE := by
  obtain ⟨T, u, a₁, a₂, a₃, hu, ha₁P, ha₂P, ha₃P, ha₁, ha₂, ha₃, e₁₂, e₂₃, H₁, H₂, H₃⟩ :=
    exists_triple_dominating_model w j₁ p₁ j₂ p₂ j₃ p₃ hp₁ hp₂ hp₃ h₁₂ h₂₃
  have : LocallyOfFiniteType ((a₁ ≫ p₁) ≫ w) := by rw [Category.assoc]; infer_instance
  rw [lerayIndependentNatIso_eq_of_dominating w j₁ p₁ j₂ p₂ hp₁ hp₂ h₁₂ u a₁ a₂ ha₁ ha₂ e₁₂ H₁ H₂
      ((a₁ ≫ p₁) ≫ w) E hE,
    lerayIndependentNatIso_eq_of_dominating w j₂ p₂ j₃ p₃ hp₂ hp₃ h₂₃ u a₂ a₃ ha₂ ha₃ e₂₃ H₂ H₃
      ((a₁ ≫ p₁) ≫ w) E hE,
    lerayIndependentNatIso_eq_of_dominating w j₁ p₁ j₃ p₃ hp₁ hp₃ (h₁₂.trans h₂₃) u a₁ a₃ ha₁ ha₃
      (e₁₂.trans e₂₃) H₁ H₃ ((a₁ ≫ p₁) ≫ w) E hE]
  ext1
  simp

end WeilConjectures.Etale
end

end
