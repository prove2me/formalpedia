-- Prove2me | Definitions.hex_dc.hex_87.Def_FiniteFields_Etale_IndEtaleFlatness
-- name    : FiniteFields_Etale_IndEtaleFlatness
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:51:15.625564+00:00
-- url     : https://prove2.me/theorems/dc87d41f-0561-48ee-b984-30b908c288a7
-- title:
--   Ind-étale ring maps given by a presentation are flat
-- statement:
--   Let $f:A\to B$ be a ring map with an ind-étale presentation (`IndEtalePresentation f`: $B$ is a filtered colimit of étale $A$-algebras). Then $f$ is flat, by the equational criterion of flatness: a relation $\sum_ir_ix_i=0$ in $B$ lifts to a stage, becomes trivial at a later étale (hence flat) stage, and its trivialization maps to $B$.
--
--   **Formalization Note.** A complement to the published file `FiniteFields_Etale_IndEtaleStructural`, holding a single private theorem that the algebraic henselization uses.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra (ind-étale algebras), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_14.hex_d8.Def_FiniteFields_Etale_IndEtaleStructural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ind-étale ring maps given by a presentation are flat -/

open private WeilConjectures.Etale.targetCocone WeilConjectures.Etale.targetUnderlyingIsColimit from Definitions.hex_14.hex_d8.Def_FiniteFields_Etale_IndEtaleStructural

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale
open private targetCocone targetUnderlyingIsColimit from Definitions.hex_14.hex_d8.Def_FiniteFields_Etale_IndEtaleStructural

universe u

variable {A B C E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing E]

private theorem map_smul {X Y : CommAlgCat.{u} A} (q : X ⟶ Y) (a : A) (x : X) :
    q (a • x) = a • q x := by
  simp only [Algebra.smul_def, map_mul, q.hom.commutes]

private theorem jointly_surjective_fin {f : A →+* B} (P : IndEtalePresentation f)
    {n : ℕ} (x : Fin n → B) :
    letI : Algebra A B := f.toAlgebra
    ∃ (j : P.Index) (xj : Fin n → P.diagram.obj j),
      ∀ i, (targetCocone P).ι.app j (xj i) = x i := by
  letI : Algebra A B := f.toAlgebra
  classical
  choose j xj hxj using fun i ↦
    Types.jointly_surjective_of_isColimit (targetUnderlyingIsColimit P) (x i)
  let s : Finset P.Index := Finset.univ.image j
  let q : P.Index := IsFiltered.sup s ∅
  let m (i : Fin n) : j i ⟶ q := IsFiltered.toSup s ∅ (by simp [s])
  refine ⟨q, fun i ↦ P.diagram.map (m i) (xj i), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((targetCocone P).w (m i)) (xj i)).trans (hxj i)

set_option backward.isDefEq.respectTransparency false in
private theorem flat_of_presentation {f : A →+* B} (P : IndEtalePresentation f) : f.Flat := by
  letI : Algebra A B := f.toAlgebra
  rw [RingHom.Flat, Module.Flat.iff_forall_isTrivialRelation]
  intro n r x hrel
  obtain ⟨j, xj, hxj⟩ := jointly_surjective_fin P x
  let z : P.diagram.obj j := ∑ i, r i • xj i
  have hz : (targetCocone P).ι.app j z =
      (targetCocone P).ι.app j (0 : P.diagram.obj j) := by
    dsimp only [z]
    rw [map_sum, map_zero]
    calc
      ∑ i, (targetCocone P).ι.app j (r i • xj i) =
          ∑ i, r i • (targetCocone P).ι.app j (xj i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact map_smul ((targetCocone P).ι.app j) (r i) (xj i)
      _ = ∑ i, r i • x i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun y ↦ r i • y) (hxj i)
      _ = 0 := hrel
  obtain ⟨k, m, hm⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (targetUnderlyingIsColimit P) z (0 : P.diagram.obj j)).mp hz
  change P.diagram.map m z = P.diagram.map m (0 : P.diagram.obj j) at hm
  have hrelk : ∑ i, r i • P.diagram.map m (xj i) = 0 := by
    dsimp only [z] at hm
    rw [map_sum, map_zero] at hm
    simpa only [map_smul] using hm
  letI : Algebra.Etale A (P.diagram.obj k) := P.etale k
  letI : Module.Flat A (P.diagram.obj k) := inferInstance
  obtain ⟨l, a, y, hxy, hra⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrelk
  refine ⟨l, a, fun t ↦ show B from (targetCocone P).ι.app k (y t), ?_, hra⟩
  intro i
  have hw : (targetCocone P).ι.app k (P.diagram.map m (xj i)) =
      (targetCocone P).ι.app j (xj i) :=
    ConcreteCategory.congr_hom ((targetCocone P).w m) (xj i)
  have hsum : (targetCocone P).ι.app k (∑ t, a i t • y t) =
      ∑ t, a i t • (show B from (targetCocone P).ι.app k (y t)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t ht
    exact map_smul ((targetCocone P).ι.app k) (a i t) (y t)
  exact (hxj i).symm |>.trans hw.symm |>.trans (congrArg _ (hxy i)) |>.trans hsum

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

end WeilConjectures.Etale


