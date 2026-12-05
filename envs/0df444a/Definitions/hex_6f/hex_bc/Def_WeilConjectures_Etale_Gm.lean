-- Prove2me | Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
-- name    : WeilConjectures_Etale_Gm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:24.629871+00:00
-- url     : https://prove2.me/theorems/6fbc5d19-4d69-5bbf-98c1-93217e9695f2
-- title:
--   The sheaves of units and of roots of unity on the small étale site
-- statement:
--   Let $X$ be a scheme in universe $u$.
--
--   - The étale topology on schemes is coarser than the fppf topology, hence subcanonical, and global sections $T\mapsto\Gamma(T,\mathcal O_T)$ form a sheaf of rings for it.
--   - The topology of the small étale site of $X$ is induced from the étale topology on schemes over $X$; the forgetful functors are continuous, so $U\mapsto\Gamma(U,\mathcal O_U)$ is a sheaf on the small étale site.
--   - $\mathbb G_m$ is the abelian sheaf $U\mapsto\Gamma(U,\mathcal O_U)^\times$, written additively and lifted to universe $u+1$. Sections correspond bijectively to units, compatibly with restriction, and $n\cdot s$ corresponds to the $n$-th power.
--   - $\mu_n$ is the kernel of multiplication by $n$ on $\mathbb G_m$, for any natural number $n$ (no invertibility of $n$ on $X$ is assumed).
--
--   The Kummer sequence itself is not part of this bundle.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 28 (tag 03PK), p. 30, and Proposition 17.1 (tag 03OG), p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sheaves of units and of roots of unity on the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

lemma etaleTopology_le_fppfTopology : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology :=
  Precoverage.toGrothendieck_mono
    (Scheme.precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩)

/-- The étale topology on schemes is subcanonical. -/
instance etaleTopology_subcanonical : Scheme.etaleTopology.{u}.Subcanonical := .of_le etaleTopology_le_fppfTopology

/-- Morphisms to `Spec E` correspond naturally to ring homomorphisms from `E` to global sections, by the adjunction between global sections and `Spec`. -/
def gammaCoyonedaIso (E : CommRingCat.{u}) :
    yoneda.obj (Spec E) ≅ Scheme.Γ ⋙ coyoneda.obj (op E) :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso
    ((ΓSpec.adjunction.homEquiv U.unop (op E)).symm.trans Quiver.Hom.opEquiv.symm))
    (by
      intro U V f
      ext x
      change ((ΓSpec.adjunction.homEquiv _ _).symm (f.unop ≫ x)).unop =
        ((ΓSpec.adjunction.homEquiv _ _).symm x).unop ≫ _
      rw [Adjunction.homEquiv_naturality_left_symm]
      rfl)

theorem isSheaf_gamma : Presheaf.IsSheaf Scheme.etaleTopology.{u} Scheme.Γ := fun E ↦
  Presieve.isSheaf_iso _ (gammaCoyonedaIso E)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

variable (X : Scheme.{u})

theorem smallEtaleTopology_eq_inducedTopology : Scheme.smallEtaleTopology X =
    (Scheme.Etale.forget X).inducedTopology (Scheme.etaleTopology.over X) :=
  (MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology (S := X)
    (P := @Etale) (Scheme.precoverage @Etale) inf_le_right).symm.trans
  (MorphismProperty.toGrothendieck_comap_forget_eq_inducedTopology (S := X)
    (P := @Etale) (Scheme.precoverage @Etale) inf_le_right)

instance etaleForget_isContinuous_over : (Scheme.Etale.forget X).IsContinuous (Scheme.smallEtaleTopology X)
    (Scheme.etaleTopology.over X) := by
  rw [smallEtaleTopology_eq_inducedTopology]; infer_instance

/-- The forgetful functor from the small étale site of `X` to schemes. -/
abbrev etaleToScheme : X.Etale ⥤ Scheme.{u} := Scheme.Etale.forget X ⋙ Over.forget X

instance etaleToScheme_isContinuous : (etaleToScheme X).IsContinuous (Scheme.smallEtaleTopology X) Scheme.etaleTopology :=
  Functor.isContinuous_comp _ _ _ (Scheme.etaleTopology.over X) _

theorem isSheaf_gamma_small :
    Presheaf.IsSheaf (Scheme.smallEtaleTopology X) ((etaleToScheme X).op ⋙ Scheme.Γ) :=
  Functor.op_comp_isSheaf_of_isSheaf (etaleToScheme X) (Scheme.smallEtaleTopology X)
    Scheme.etaleTopology _ isSheaf_gamma

/-- The group of units of a commutative ring, written additively and lifted to universe `u + 1`, as a functor. -/
def unitsAb : CommRingCat.{u} ⥤ Ab.{u + 1} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp ⋙
    AddCommGrpCat.uliftFunctor.{u + 1}

instance unitsAb_preservesLimitsOfSize : PreservesLimitsOfSize.{u, u + 1} unitsAb.{u} := by
  unfold unitsAb
  have : PreservesLimitsOfSize.{u, u + 1} (forget₂ CommRingCat.{u} CommMonCat) := inferInstance
  have : PreservesLimitsOfSize.{u, u + 1} CommMonCat.units.{u} := inferInstance
  have : PreservesLimitsOfSize.{u, u + 1} CommGrpCat.toAddCommGrp.{u} :=
    commGroupAddCommGroupEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{u, u + 1} AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
  infer_instance

/-- The presheaf of units on the small étale site: `U ↦ Γ(U, ⊤)ˣ`. -/
def GmPresheaf : X.Etaleᵒᵖ ⥤ Ab.{u + 1} := ((etaleToScheme X).op ⋙ Scheme.Γ) ⋙ unitsAb

theorem isSheaf_Gm : Presheaf.IsSheaf (Scheme.smallEtaleTopology X) (GmPresheaf X) :=
  Presheaf.isSheaf_comp_of_isSheaf (Scheme.smallEtaleTopology X)
    ((etaleToScheme X).op ⋙ Scheme.Γ) unitsAb (isSheaf_gamma_small X)

/-- The sheaf of units on the small étale site of a scheme. -/
def Gm : FiniteFields.Etale.SmallEtaleAbelianSheaf X := ⟨GmPresheaf X, isSheaf_Gm X⟩

/-- The section of the sheaf of units attached to a unit of the ring of global sections. -/
def Gm.mk {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) : ToType ((Gm X).obj.obj (op U)) :=
  ULift.up (Additive.ofMul a)

/-- The unit of the ring of global sections attached to a section of the sheaf of units. -/
def Gm.unit {U : X.Etale} (s : ToType ((Gm X).obj.obj (op U))) : Γ(U.left, ⊤)ˣ :=
  Additive.toMul s.down

@[simp] lemma Gm.unit_mk {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) : Gm.unit X (Gm.mk X a) = a := rfl

@[simp] lemma Gm.mk_unit {U : X.Etale} (s : ToType ((Gm X).obj.obj (op U))) :
    Gm.mk X (Gm.unit X s) = s := rfl

lemma Gm.unit_injective {U : X.Etale} : Function.Injective (Gm.unit X (U := U)) :=
  fun s t h ↦ by rw [← Gm.mk_unit X s, h, Gm.mk_unit]

@[simp] lemma Gm.unit_map {U V : X.Etale} (g : V ⟶ U) (s : ToType ((Gm X).obj.obj (op U))) :
    ((Gm.unit X ((Gm X).obj.map g.op s)) : Γ(V.left, ⊤)) = g.left.appTop (Gm.unit X s) :=
  rfl

@[simp] lemma Gm.unit_nsmul {U : X.Etale} (n : ℕ) (s : ToType ((Gm X).obj.obj (op U))) :
    Gm.unit X (n • s) = Gm.unit X s ^ n :=
  rfl

lemma Gm.nsmul_app {U : X.Etale} (n : ℕ) (s : ToType ((Gm X).obj.obj (op U))) :
    (n • 𝟙 (Gm X)).hom.app (op U) s = n • s := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

/-- The sheaf of `n`-th roots of unity: the kernel of multiplication by `n` on the sheaf of units. -/
abbrev mu (n : ℕ) : FiniteFields.Etale.SmallEtaleAbelianSheaf X := kernel (n • 𝟙 (Gm X))

end WeilConjectures.Etale


