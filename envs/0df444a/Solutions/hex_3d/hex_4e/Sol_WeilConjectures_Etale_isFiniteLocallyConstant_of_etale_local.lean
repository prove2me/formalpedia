-- Prove2me | solution 1 for WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:50:09.748835+00:00
-- url     : https://prove2.me/submissions/abb6070f-fa6c-46b9-82c6-903de9527ce7

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Biproduct

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] (G : C ⥤ D) [G.Additive] {n : ℕ} (f : Fin n → C)

end Biproduct

section FLC

variable {X : Scheme.{u}}

/-- Being finite locally constant is étale local -/
theorem _root_.solution {F : SmallEtaleAbelianSheaf X}
    (V : X → Scheme.{u}) (g : ∀ x, V x ⟶ X) [∀ x, Etale (g x)] (hx : ∀ x, x ∈ Set.range (g x))
    (hF : ∀ x, IsFiniteLocallyConstant ((smallEtalePullback (g x)).obj F)) :
    IsFiniteLocallyConstant F := by
  have hF' : ∀ x, Nonempty (FiniteLocallyConstantPresentation
      ((smallEtalePullback (g x)).obj F)) := hF
  let P := fun x ↦ (hF' x).some
  let cover : Scheme.Cover.{u} (Scheme.precoverage @Etale) X :=
    Scheme.Cover.mkOfCovers (Σ x : X, (P x).cover.I₀) (fun i ↦ (P i.1).cover.X i.2)
      (fun i ↦ (P i.1).cover.f i.2 ≫ g i.1)
      (fun x ↦ by
        obtain ⟨v, hv⟩ := hx x
        obtain ⟨j, w, hw⟩ := (P x).cover.exists_eq v
        exact ⟨⟨x, j⟩, w, by rw [Scheme.Hom.comp_apply, hw, hv]⟩)
      (fun i ↦ by
        have : Etale ((P i.1).cover.f i.2) := (P i.1).cover.map_prop i.2
        infer_instance)
  let _ : X.Over X := ⟨𝟙 X⟩
  let ov : cover.Over X := by
    letI (j : cover.I₀) : (cover.X j).Over X := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact ⟨⟨cover, ov, (by let := ov; exact fun j => cover.map_prop j),
    fun i ↦ (P i.1).coefficient i.2, fun i ↦ (P i.1).coefficient_finite i.2,
    fun i ↦ (smallEtalePullbackComp ((P i.1).cover.f i.2) (g i.1)).app F ≪≫
      (P i.1).pullbackIso i.2⟩⟩

end FLC

namespace SplitCover

variable {X Y : Scheme.{u}}
  {π : Y ⟶ X}

end SplitCover

end WeilConjectures.Etale
end

end
