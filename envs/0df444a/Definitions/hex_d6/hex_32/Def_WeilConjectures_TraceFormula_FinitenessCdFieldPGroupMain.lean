-- Prove2me | Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:18.918802+00:00
-- url     : https://prove2.me/theorems/d6321c7a-fd6f-50c6-a42b-32b43154fb91
-- title:
--   Embedding Z/ℓ into a sheaf with a fixed section
-- statement:
--   For $M/E$ finite Galois, a sheaf $N$ on $\operatorname{Spec}E$ and an isomorphism $e$ of $N|_{\operatorname{Spec}M}$ with a constant sheaf $A$:
--   - `W0`, `iW`, `iWinv`, `ptM`: $\operatorname{Spec}M$ as an object of the small étale site of $\operatorname{Spec}E$ in two presentations, and its point;
--   - `secVal`, `secOf`: values in $A$ of sections over $\operatorname{Spec}M$, and sections with given value (`secVal_secOf`);
--   - `gHom`, `psiG`, `iotaC`, `iota`: for a global section $b$ with $\ell b=0$, the morphism $\mathbb Z/\ell\to N$ sending $1$ to $b$, first on presheaves then on the sheafified constant sheaf.
--
--   **Formalization Note.** `LocallyConstant T B` is registered as subsingleton when $B$ is.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_73.hex_04.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Embedding Z/ℓ into a sheaf with a fixed section -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

lemma nsmul_hom_app' {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G) (n : ℕ)
    (U : X.Etale) (t : ToType (F.obj.obj (op U))) :
    (n • f).hom.app (op U) t = n • f.hom.app (op U) t := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

/-- Locally constant maps into a subsingleton form a subsingleton. Registered as an instance. -/
instance instSubsingletonLocallyConstant {T : Type*} [TopologicalSpace T] {B : Type*} [Subsingleton B] :
    Subsingleton (LocallyConstant T B) :=
  ⟨fun f g ↦ LocallyConstant.ext fun _ ↦ Subsingleton.elim _ _⟩

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

/-- `Spec M` as an étale object over `Spec E`, via the terminal object of `Spec M`. -/
abbrev W0 : (SpecK E).Etale := (etaleMap (jM E M)).obj (termObj (SpecK M))

/-- The identity map from `W0 E M` to the étale object `Spec M`. -/
def iW : W0 E M ⟶ etaleObj E M := MorphismProperty.Over.homMk (𝟙 _) (by
  change 𝟙 _ ≫ jM E M = 𝟙 _ ≫ jM E M
  rfl) trivial

/-- The identity map from the étale object `Spec M` to `W0 E M`. -/
def iWinv : etaleObj E M ⟶ W0 E M := MorphismProperty.Over.homMk (𝟙 _) (by
  change 𝟙 _ ≫ (𝟙 _ ≫ jM E M) = jM E M
  rw [Category.id_comp, Category.id_comp]) trivial

lemma iW_iWinv : iW E M ≫ iWinv E M = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact Category.id_comp _

lemma map_iW_iWinv (N : SmallEtaleAbelianSheaf (SpecK E)) (t : ToType (N.obj.obj (op (W0 E M)))) :
    N.obj.map (iW E M).op (N.obj.map (iWinv E M).op t) = t := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, iW_iWinv, op_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma iWinv_iW : iWinv E M ≫ iW E M = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact Category.id_comp _

lemma injective_map_iW (N : SmallEtaleAbelianSheaf (SpecK E)) :
    Function.Injective (N.obj.map (iW E M).op) := by
  intro s t h
  have h' := congrArg (N.obj.map (iWinv E M).op) h
  rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, iWinv_iW, op_id, CategoryTheory.Functor.map_id] at h'

/-- The unique point of `Spec M`. -/
def ptM : SpecK M := ⟨⊥, Ideal.isPrime_bot⟩

lemma surjective_jM : Surjective (jM E M) := ⟨surjective_specMap_algebraMap E M⟩

variable {A : Ab.{1}} {N : SmallEtaleAbelianSheaf (SpecK E)}
  (e : (restr (jM E M)).obj N ≅ LC A)

/-- The value in `A` of a section over `Spec M`, read through `e`. -/
def secVal (s : ToType (N.obj.obj (op (etaleObj E M)))) : ToType A :=
  toLCf (e.hom.hom.app (op (termObj (SpecK M))) (N.obj.map (iW E M).op s)) (ptM M)

lemma secVal_zero : secVal E M e 0 = 0 := by
  simp [secVal]

/-- The section over `Spec M` with constant value `a`, read through `e`. -/
def secOf (a : ToType A) : ToType (N.obj.obj (op (etaleObj E M))) :=
  N.obj.map (iWinv E M).op (e.inv.hom.app (op (termObj (SpecK M))) (LocallyConstant.const _ a))

lemma secVal_secOf (a : ToType A) : secVal E M e (secOf E M e a) = a := by
  simp only [secVal, secOf]
  rw [map_iW_iWinv]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]
  rfl

section Iota

variable (N) (ℓ : ℕ) (b : ToType (N.obj.obj (op (etaleObj E E)))) (hb : ℓ • b = 0)

/-- The group map `ℤ/ℓ → N(Spec E)` sending `1` to `b`. -/
def gHom : ZN.{0} ℓ ⟶ N.obj.obj (op (etaleObj E E)) :=
  AddCommGrpCat.ofHom ((ZMod.lift ℓ ⟨zmultiplesHom _ b, by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact hb⟩).comp
    AddEquiv.ulift.toAddMonoidHom)

lemma gHom_one : gHom E N ℓ b hb (ULift.up 1) = b := by
  simp only [gHom, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply]
  erw [show (AddEquiv.ulift.{0, 1} (ULift.up.{1} (1 : ZMod ℓ)) : ZMod ℓ) = ((1 : ℤ) : ZMod ℓ) from
    Int.cast_one.symm, ZMod.lift_coe]
  simp

/-- The map from the constant presheaf `ℤ/ℓ` to `N` given by `b`. -/
def psiG : (Functor.const (SpecK E).Etaleᵒᵖ).obj (ZN.{0} ℓ) ⟶ N.obj where
  app U := gHom E N ℓ b hb ≫ N.obj.map ((etaleObjSelfIsTerminal E).from U.unop).op
  naturality U V f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc]
    rw [← Functor.map_comp]
    congr 2
    exact Quiver.Hom.unop_inj ((etaleObjSelfIsTerminal E).hom_ext _ _)

/-- The map from the constant sheaf `ℤ/ℓ` to `N` given by `b`. -/
def iotaC : constZN (SpecK E) ℓ ⟶ N :=
  ObjectProperty.homMk (sheafifyLift (Scheme.smallEtaleTopology (SpecK E)) (psiG E N ℓ b hb)
    N.property)

/-- The map from the locally constant sheaf `ℤ/ℓ` to `N` given by `b`. -/
def iota : LC (X := SpecK E) (ZN.{0} ℓ) ⟶ N :=
  (constIsoLC (X := SpecK E) (ZN.{0} ℓ)).inv ≫ iotaC E N ℓ b hb

end Iota

end WeilConjectures.TraceFormula.Finiteness


