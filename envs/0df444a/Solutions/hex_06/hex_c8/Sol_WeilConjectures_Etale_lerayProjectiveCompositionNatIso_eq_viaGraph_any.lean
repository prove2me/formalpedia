-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_viaGraph_any
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:38:54.939322+00:00
-- url     : https://prove2.me/submissions/396f24a9-239f-4068-aaad-890648ef5d65

import Mathlib
import Theorems.hex_57.hex_a0.Thm_WeilConjectures_Etale_dominated_closure_data
import Theorems.hex_45.hex_11.Thm_WeilConjectures_Etale_dominating_model_factor_graph_gen
import Theorems.hex_17.hex_3e.Thm_WeilConjectures_Etale_lerayCompositionViaGraph_dominated
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_viaGraph_any`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayProjectiveCompositionNatIso lerayCompactificationGraph LerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The Leray composition isomorphism does not depend on the graph datum -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (G' : LerayCompactificationGraph w j p k q (i ≫ r))
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      lerayCompositionViaGraph w j p k q i r hr G' E hE := by

  have : LocallyOfFiniteType (G'.a ≫ p ≫ w) := inferInstance
  obtain ⟨-, H₂, hι, hιa⟩ := dominated_closure_data j G'.u G'.a G'.leftProjective G'.left (G'.a ≫ p ≫ w)
  have hιb : LocallyProjective K (G'.u.imageι ≫ G'.b) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed _ G'.rightProjective
  let G'' : LerayCompactificationGraph w j p k q (i ≫ r) :=
    { T := G'.u.image
      u := G'.u.toImage
      a := G'.u.imageι ≫ G'.a
      b := G'.u.imageι ≫ G'.b
      left := by rw [Scheme.Hom.toImage_imageι_assoc, G'.left]
      right := by rw [Scheme.Hom.toImage_imageι_assoc, G'.right]
      overBase := by rw [Category.assoc, Category.assoc, G'.overBase]
      leftSquare := H₂
      leftProjective := hιa
      rightProjective := hιb }

  have e₁ : lerayCompositionViaGraph w j p k q i r hr G'' E hE =
      lerayCompositionViaGraph w j p k q i r hr G' E hE :=
    lerayCompositionViaGraph_dominated w j p k q i r hr G'' G' G'.u.imageι hι
      (Scheme.Hom.toImage_imageι _) rfl rfl E hE

  obtain ⟨ρ, hρp, hρ, hu, hρa, hρb, -⟩ := dominating_model_factor_graph_gen w j p k q (i ≫ r) hp hq h
    G'.u G'.a G'.b G'.leftProjective G'.overBase G'.left G'.right
  have e₂ : lerayCompositionViaGraph w j p k q i r hr G'' E hE =
      lerayCompositionViaGraph w j p k q i r hr (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) E hE :=
    lerayCompositionViaGraph_dominated w j p k q i r hr G'' _ ρ hρ hu hρa hρb E hE
  rw [lerayProjectiveCompositionNatIso_eq_viaGraph, ← e₂, e₁]

end WeilConjectures.Etale
end

end
