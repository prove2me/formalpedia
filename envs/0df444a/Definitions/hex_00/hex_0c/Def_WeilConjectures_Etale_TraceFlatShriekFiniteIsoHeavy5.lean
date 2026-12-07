-- Prove2me | Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:33:53.048224+00:00
-- url     : https://prove2.me/theorems/000c2c70-f32c-5710-be24-c46f40c79839
-- title:
--   $(f\circ a)_!\cong f_*a_!$ for an open immersion followed by a finite map
-- statement:
--   For an open immersion $a:V\to C$ and $f:C\to X$ finite with $f\circ a$ étale, the comparison $(f\circ a)_!\to f_*a_!$ is an isomorphism on every stalk (the stalk matrix is diagonal with invertible entries), hence an isomorphism `shriekCompFiniteIso`. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_2c.hex_a2.Thm_WeilConjectures_Etale_TraceFlat_isIso_of_diagonal_matrix
import Theorems.hex_d9.hex_c6.Thm_WeilConjectures_Etale_TraceFlat_shriekStalkGenerator_hom_ext
import Definitions.hex_ad.hex_a8.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1
import Definitions.hex_2c.hex_0f.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy3
import Definitions.hex_ef.hex_6c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $(f\circ a)_!\cong f_*a_!$ for an open immersion followed by a finite map -/

open private WeilConjectures.Etale.TraceFlat.stalkMap_hom_ext from Definitions.hex_ad.hex_a8.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private stalkMap_hom_ext from Definitions.hex_ad.hex_a8.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)

local notation "h" => finiteShriekSquare a f

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private stalkMap_hom_ext from Definitions.hex_ad.hex_a8.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

section Stalk

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_shriekCompFiniteMap_stalk (G : SmallEtaleAbelianSheaf V) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map ((shriekCompFiniteMap a f).app G)) := by
  classical
  letI : Finite (FibPt f s) := fibPt_finite
  letI : Finite (FibPt (a ≫ f) s) := Finite.of_injective _ (shriekCompLift_injective a f s)
  letI : Fintype (FibPt (a ≫ f) s) := Fintype.ofFinite _
  let i := shriekCompLift a f s
  let H := (shriek a).obj G
  let D (w : FibPt (a ≫ f) s) := (Scheme.pointSmallEtale w.val).sheafFiber.obj G
  let E (t : FibPt f s) := (Scheme.pointSmallEtale t.val).sheafFiber.obj H
  let l := fun w ↦ shriekStalkGenerator (a ≫ f) s w G
  let r := fun t ↦ stalkMap f s H t
  refine WeilConjectures.Etale.TraceFlat.isIso_of_diagonal_matrix D E i (shriekCompLift_injective a f s) _ l r
    (fun h ↦ WeilConjectures.Etale.TraceFlat.shriekStalkGenerator_hom_ext (a ≫ f) s G h)
    (fun h ↦ stalkMap_hom_ext f s H h)
    (shriekCompFiniteMatrixEntry_on a f s G) (shriekCompFiniteMatrixEntry_off a f s G) ?_
  intro t ht
  have hz : t.val default ∉ Set.range a := fun ha ↦ by
    obtain ⟨w, hw⟩ := shriekCompLift_range a f s t ha
    exact ht w hw
  exact (isZero_shriekStalkOffOpen a t.val hz G).eq_of_tgt _ _

end Stalk

set_option backward.isDefEq.respectTransparency.types false in
private theorem isIso_shriekCompFiniteMap : IsIso (shriekCompFiniteMap a f) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X ↦ algPt X t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X t⟩)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (shriekCompFiniteMap a f) ?_
  intro G
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map ((shriekCompFiniteMap a f).app G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X t))).sheafFiber.map
      ((shriekCompFiniteMap a f).app G))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
    exact isIso_shriekCompFiniteMap_stalk a f (algPt X t) G
  exact ((hP.jointlyReflectIsomorphisms Ab.{1}).isIso_iff _).mpr key

/-- `(a ≫ f)_! ≅ f_* ∘ a_!` for an open immersion `a` and a finite `f`. -/
def shriekCompFiniteIso : shriek (a ≫ f) ≅ shriek a ⋙ smallEtalePushforward f :=
  letI := isIso_shriekCompFiniteMap a f
  asIso (shriekCompFiniteMap a f)

end WeilConjectures.Etale.TraceFlat


