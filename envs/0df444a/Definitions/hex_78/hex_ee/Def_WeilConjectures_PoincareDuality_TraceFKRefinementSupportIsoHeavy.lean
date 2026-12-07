-- Prove2me | Definitions.hex_78.hex_ee.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIsoHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementSupportIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:34:08.568605+00:00
-- url     : https://prove2.me/theorems/78eebc22-a252-50ef-9969-33ecd11917f5
-- title:
--   Supports along a refinement
-- statement:
--   `refinementSupportIso`: $j'_!F\cong r_*j_!F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
import Definitions.hex_fa.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Supports along a refinement -/

open private WeilConjectures.PoincareDuality.TraceFK.bijective_family_of_coordinates WeilConjectures.PoincareDuality.TraceFK.refinement_fibre_unique from Definitions.hex_fa.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK
open private bijective_family_of_coordinates refinement_fibre_unique from Definitions.hex_fa.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso

variable {U P Q : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
  [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
  (h : IsPullback (𝟙 U) j j' r)

variable [IsFinite r] (F : SmallEtaleAbelianSheaf U)

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementSupportMap_isIso_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Q) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (refinementSupportMap j j' h F)) := by
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let X := Φ.obj ((shriek j').obj F)
  let G := (shriek j).obj F
  let e := stalkEquiv (f := r) (s := s) G
  let μ := Φ.map (refinementSupportMap j j' h F)
  have hcoord (t : FibPt r s) : IsIso (μ ≫ stalkMap r s G t) := by
    rcases t with ⟨w, rfl⟩
    change IsIso ((Scheme.pointSmallEtale (w ≫ r)).sheafFiber.map
      (refinementSupportMap j j' h F) ≫ stalkMap r (w ≫ r) ((shriek j).obj F) ⟨w, rfl⟩)
    rw [refinementSupportMap_coordinate j j' h F w]
    infer_instance
  have hb (t : FibPt r s) : Function.Bijective (fun x : ToType X ↦ e (μ x) t) := by
    have hi := hcoord t
    exact (asIso (μ ≫ stalkMap r s G t)).addCommGroupIsoToAddEquiv.bijective
  have hc : (Nonempty (FibPt r s) ∧ Subsingleton (FibPt r s)) ∨ Subsingleton (ToType X) := by
    by_cases hs : s default ∈ Set.range j'
    · exact Or.inl (refinement_fibre_unique j j' h s hs)
    · exact Or.inr (AddCommGrpCat.isZero_iff_subsingleton.mp (isZero_shriekStalkOffOpen j' s hs F))
  have hbij : Function.Bijective μ :=
    (Function.Bijective.of_comp_iff' e.bijective μ).1
      (bijective_family_of_coordinates (0 : ToType X) (e ∘ μ) hb hc)
  exact (ConcreteCategory.isIso_iff_bijective μ).mpr hbij

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementSupportMap_isIso : IsIso (refinementSupportMap j j' h F) := by
  have hQ := isConservative_pointSmallEtale_ulift (fun x : Q ↦ algPt Q x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  apply ((hQ.jointlyReflectIsomorphisms Ab.{1}).isIso_iff _).mpr
  rintro ⟨_, ⟨x⟩⟩
  change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt Q x))).sheafFiber.map
    (refinementSupportMap j j' h F))
  rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
  exact refinementSupportMap_isIso_stalk j j' h F (algPt Q x)

/-- `j'_! F ≅ r_* j_! F` along the refinement. -/
def refinementSupportIso :
    (shriek j').obj F ≅ (smallEtalePushforward r).obj ((shriek j).obj F) :=
  @asIso _ _ _ _ (refinementSupportMap j j' h F) (refinementSupportMap_isIso j j' h F)

end WeilConjectures.PoincareDuality.TraceFK


