-- Prove2me | Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct
-- name    : WeilConjectures_PoincareDuality_TraceFKCompactCoproduct
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:37.774293+00:00
-- url     : https://prove2.me/theorems/1208b7c9-09dd-5f41-90ff-2bbe645e757e
-- title:
--   Functors preserving finite coproducts
-- statement:
--   `preservesSum`: a functor preserving finite coproducts sends a finite sum to the sum of the images.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_82.hex_39.Def_WeilConjectures_PoincareDuality_TraceFKOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functors preserving finite coproducts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A functor preserving finite coproducts commutes with finite sums. -/
private def preservesSum {C D : Type*} [Category* C] [Category* D]
    [HasFiniteCoproducts C] [HasFiniteCoproducts D] {I : Type*}
    (H : C ⥤ D) [PreservesFiniteCoproducts H] (G : I → C)
    [HasCoproduct G] [HasColimitsOfShape (Finset (Discrete I)) C]
    [PreservesColimit (liftToFinsetObj (Discrete.functor G)) H] :
    IsColimit (Cofan.mk (H.obj (∐ G)) (fun i ↦ H.map (Sigma.ι G i)) :
      Cofan fun i ↦ H.obj (G i)) := by
  let F := liftToFinsetObj (Discrete.functor G)
  let c := finiteSubcoproductsCocone G
  let h := isColimitOfPreserves H (isColimitFiniteSubproductsCocone G)
  let K (S : Finset (Discrete I)) := fun i : S ↦ G i.1.as
  let hK (S : Finset (Discrete I)) := isColimitOfHasCoproductOfPreservesColimit H (K S)
  let incl (S : Finset (Discrete I)) (i : S) := H.map (Sigma.ι (K S) i)
  have hleg (S : Finset (Discrete I)) (i : S) :
      incl S i ≫ H.map (c.ι.app S) = H.map (Sigma.ι G i.1.as) := by
    change H.map (Sigma.ι (K S) i) ≫ H.map (Sigma.desc _) = H.map (Sigma.ι G i.1.as)
    rw [← H.map_comp, Sigma.ι_desc]
  let lift (s : Cofan (H.obj ∘ G)) (S : Finset (Discrete I)) :=
    Cofan.IsColimit.desc (hK S) (fun i ↦ s.inj i.1.as)
  have hlift (s : Cofan (H.obj ∘ G)) (S : Finset (Discrete I)) (i : S) :
      incl S i ≫ lift s S = s.inj i.1.as :=
    Cofan.IsColimit.fac (hK S) _ i
  let extend (s : Cofan (H.obj ∘ G)) : Cocone (F ⋙ H) := {
    pt := s.pt
    ι := {
      app := lift s
      naturality := by
        intro S T f
        change H.map (F.map f) ≫ lift s T = lift s S ≫ 𝟙 _
        rw [Category.comp_id]
        apply Cofan.IsColimit.hom_ext (hK S)
        intro i
        change incl S i ≫ H.map (F.map f) ≫ lift s T = incl S i ≫ lift s S
        let k : T := ⟨i.1, f.down.down i.2⟩
        have hi : incl S i ≫ H.map (F.map f) = incl T k := by
          change H.map (Sigma.ι (K S) i) ≫ H.map (Sigma.desc _) =
            H.map (Sigma.ι (K T) k)
          rw [← H.map_comp, Sigma.ι_desc]
          rfl
        rw [reassoc_of% hi, hlift s T k, hlift s S i] } }
  refine Cofan.IsColimit.mk _ (fun s ↦ h.desc (extend s)) ?_ ?_
  · intro s i
    let S : Finset (Discrete I) := {⟨i⟩}
    let k : S := ⟨⟨i⟩, Finset.mem_singleton_self _⟩
    change H.map (Sigma.ι G i) ≫ h.desc (extend s) = s.inj i
    have he : H.map (c.ι.app S) ≫ h.desc (extend s) = lift s S :=
      h.fac (extend s) S
    exact (congrArg (fun f ↦ f ≫ h.desc (extend s)) (hleg S k).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (incl S k ≫ ·) he).trans (hlift s S k)))
  · intro s m hm
    apply h.hom_ext
    intro S
    change H.map (c.ι.app S) ≫ m = H.map (c.ι.app S) ≫ h.desc (extend s)
    have he : H.map (c.ι.app S) ≫ h.desc (extend s) = lift s S :=
      h.fac (extend s) S
    rw [he]
    apply Cofan.IsColimit.hom_ext (hK S)
    intro i
    change incl S i ≫ H.map (c.ι.app S) ≫ m = incl S i ≫ lift s S
    rw [reassoc_of% (hleg S i), hlift]
    exact hm i.1.as

end WeilConjectures.PoincareDuality.TraceFK


