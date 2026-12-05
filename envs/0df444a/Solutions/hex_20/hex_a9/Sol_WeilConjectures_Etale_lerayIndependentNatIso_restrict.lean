-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:06.032922+00:00
-- url     : https://prove2.me/submissions/1702ec87-6d9f-4ccd-adfd-0db8613a09e5

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Theorems.hex_78.hex_50.Thm_WeilConjectures_Etale_lerayDominatedNatIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_restrict`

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

private theorem symm_eq_trans_restrict_abs {𝒟 𝒟' 𝒳 𝒮 : Type*} [Category* 𝒟] [Category* 𝒟'] [Category* 𝒳] [Category* 𝒮]
    (F : 𝒟' ⥤ 𝒟) (E : 𝒟 ⥤ 𝒳) {M₁ M₂ N N' : 𝒳 ⥤ 𝒮} (a : E ⋙ M₁ ≅ E ⋙ N) (b : E ⋙ M₂ ≅ E ⋙ N')
    (h : E ⋙ M₁ = E ⋙ M₂) (h' : (F ⋙ E) ⋙ M₁ = (F ⋙ E) ⋙ M₂) :
    (Functor.isoWhiskerLeft F a).symm ≪≫ eqToIso h' ≪≫ Functor.isoWhiskerLeft F b =
      Functor.isoWhiskerLeft F (a.symm ≪≫ eqToIso h ≪≫ b) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp [eqToHom_app]

/-- The model-independence isomorphism is compatible with reindexing the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D D' : Type*} [Category* D] [Category* D'] (F : D' ⥤ D)
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hFE : LerayLevelDiagram (F ⋙ E)) :
    lerayIndependentNatIso w j p k q hp hq h (F ⋙ E) hFE =
      Functor.isoWhiskerLeft F (lerayIndependentNatIso w j p k q hp hq h E hE) := by
  unfold lerayIndependentNatIso
  simp only [lerayDominatedNatIso_restrict _ _ _ _ _ _ F E hE hFE]
  exact symm_eq_trans_restrict_abs F E _ _ _ _

end WeilConjectures.Etale
end

end
