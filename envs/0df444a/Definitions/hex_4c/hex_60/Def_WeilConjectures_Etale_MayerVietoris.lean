-- Prove2me | Definitions.hex_4c.hex_60.Def_WeilConjectures_Etale_MayerVietoris
-- name    : WeilConjectures_Etale_MayerVietoris
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:06:32.753703+00:00
-- url     : https://prove2.me/theorems/4c606048-e7b9-5ad7-9feb-b5f4d57d5457
-- title:
--   Mayer–Vietoris sequence for cohomology over an object of a site
-- statement:
--   Let $(C,J)$ be a site as for the free abelian sheaf, and a cartesian square $W=U\times_XV$ with $U\to X$ and $V\to X$ monomorphisms that together cover $X$.
--
--   - A sheaf section over $X$ is determined by its restrictions to $U$ and $V$; sections over $U$ and $V$ agreeing on $W$ glue.
--   - The sequence of free abelian sheaves $0\to\mathbb Z[W]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$, with first map $(p_U,-p_V)$, is short exact.
--   - For an abelian sheaf $G$, write $H^q(T,G)=\operatorname{Ext}^q(\mathbb Z[T],G)$. There are a restriction map $H^q(X,G)\to H^q(U,G)\times H^q(V,G)$ and a boundary $\delta\colon H^q(W,G)\to H^{q+1}(X,G)$, and the sequence $H^q(W,G)\xrightarrow{\delta}H^{q+1}(X,G)\to H^{q+1}(U,G)\times H^{q+1}(V,G)$ is exact.
--   - Consequently, if $H^{q+1}(U,G)$, $H^{q+1}(V,G)$ and $H^q(W,G)$ vanish, then $H^{q+1}(X,G)$ vanishes.
--
--   Only this portion of the long exact sequence is stated.
-- source:
--   Standard; no numbered statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Mayer–Vietoris sequence for cohomology over an object of a site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Glue

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {W U V X : C} {pU : W ⟶ U} {pV : W ⟶ V} {iU : U ⟶ X} {iV : V ⟶ X}

lemma mv_exists_glue (hW : IsPullback pU pV iU iV) [Mono iU] [Mono iV]
    (hcov : Sieve.ofTwoArrows iU iV ∈ J X) (Z : Sheaf J Ab.{u + 1})
    (a : ToType (Z.obj.obj (op U))) (b : ToType (Z.obj.obj (op V)))
    (hab : Z.obj.map pU.op a = Z.obj.map pV.op b) :
    ∃ s, Z.obj.map iU.op s = a ∧ Z.obj.map iV.op s = b := by
  have hS := isSheaf_forget_ab Z _ hcov
  unfold Sieve.ofTwoArrows Sieve.ofArrows at hS
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  obtain ⟨s, hs, -⟩ := hS (fun k ↦ WalkingPair.casesOn k a b) (by
    rintro (_ | _) (_ | _) T g₁ g₂ fac
    · obtain rfl : g₁ = g₂ := (cancel_mono iU).1 fac
      rfl
    · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hW.isLimit _ _ fac
      change Z.obj.map (φ ≫ pU).op a = Z.obj.map (φ ≫ pV).op b
      rw [op_comp, op_comp, Z.obj.map_comp, Z.obj.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact congrArg _ hab
    · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hW.isLimit _ _ fac.symm
      change Z.obj.map (φ ≫ pV).op b = Z.obj.map (φ ≫ pU).op a
      rw [op_comp, op_comp, Z.obj.map_comp, Z.obj.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact congrArg _ hab.symm
    · obtain rfl : g₁ = g₂ := (cancel_mono iV).1 fac
      rfl)
  exact ⟨s, hs WalkingPair.left, hs WalkingPair.right⟩

lemma mv_ext (hcov : Sieve.ofTwoArrows iU iV ∈ J X) (Z : Sheaf J Ab.{u + 1})
    (s t : ToType (Z.obj.obj (op X)))
    (h₁ : Z.obj.map iU.op s = Z.obj.map iU.op t) (h₂ : Z.obj.map iV.op s = Z.obj.map iV.op t) :
    s = t := by
  refine eq_of_locally Z _ hcov s t ?_
  rintro T _ ⟨_, h, _, ⟨k⟩, rfl⟩
  rcases k with _ | _
  · change Z.obj.map (h ≫ iU).op s = Z.obj.map (h ≫ iU).op t
    rw [op_comp, Z.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg _ h₁
  · change Z.obj.map (h ≫ iV).op s = Z.obj.map (h ≫ iV).op t
    rw [op_comp, Z.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg _ h₂

end Glue

lemma biprod_lift_neg_comp_eq_zero {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    {A B₁ B₂ Z : D} (a : A ⟶ B₁) (b : A ⟶ B₂) (h : B₁ ⊞ B₂ ⟶ Z)
    (hh : biprod.lift a (-b) ≫ h = 0) : a ≫ biprod.inl ≫ h = b ≫ biprod.inr ≫ h := by
  rw [biprod.lift_eq, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.neg_comp,
    Category.assoc, Category.assoc, ← sub_eq_add_neg, sub_eq_zero] at hh
  exact hh

section ShortComplex

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]
  {W U V X : C} (pU : W ⟶ U) (pV : W ⟶ V) (iU : U ⟶ X) (iV : V ⟶ X)

lemma mono_freeSheafFunctor_map {T T' : C} (c : T ⟶ T') [Mono c] :
    Mono ((freeSheafFunctor J).map c) := by
  change Mono ((presheafToSheaf J Ab.{u + 1}).map
    (Functor.whiskerRight (uliftYoneda.{u + 1}.map c) AddCommGrpCat.free))
  infer_instance

/-- The Mayer–Vietoris short complex of free abelian sheaves `ℤ[W] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[X]`. -/
abbrev mvShortComplex (fac : pU ≫ iU = pV ≫ iV) : ShortComplex (Sheaf J Ab.{u + 1}) where
  X₁ := freeSheaf J W
  X₂ := freeSheaf J U ⊞ freeSheaf J V
  X₃ := freeSheaf J X
  f := biprod.lift ((freeSheafFunctor J).map pU) (-(freeSheafFunctor J).map pV)
  g := biprod.desc ((freeSheafFunctor J).map iU) ((freeSheafFunctor J).map iV)
  zero := by
    rw [biprod.lift_desc, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp, fac,
      add_neg_cancel]

variable {pU pV iU iV}

lemma mv_compat (fac : pU ≫ iU = pV ≫ iV) {Z : Sheaf J Ab.{u + 1}}
    (h : freeSheaf J U ⊞ freeSheaf J V ⟶ Z) (hh : (mvShortComplex J pU pV iU iV fac).f ≫ h = 0) :
    Z.obj.map pU.op (homFreeSheafEquiv J U Z (biprod.inl ≫ h)) =
      Z.obj.map pV.op (homFreeSheafEquiv J V Z (biprod.inr ≫ h)) := by
  have e : (freeSheafFunctor J).map pU ≫ biprod.inl ≫ h =
      (freeSheafFunctor J).map pV ≫ biprod.inr ≫ h :=
    biprod_lift_neg_comp_eq_zero _ _ _ hh
  rw [← homFreeSheafEquiv_naturality, ← homFreeSheafEquiv_naturality, e]

variable [Mono iU] [Mono iV]

/-- In the Mayer–Vietoris short complex, the free sheaf on `X` is the cokernel of the first map. -/
def mvIsColimit (hW : IsPullback pU pV iU iV) (hcov : Sieve.ofTwoArrows iU iV ∈ J X) :
    IsColimit (CokernelCofork.ofπ _ (mvShortComplex J pU pV iU iV hW.w).zero) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} h hh ↦ (homFreeSheafEquiv J X Z).symm
      (mv_exists_glue hW hcov Z _ _ (mv_compat J hW.w h hh)).choose)
    (fun {Z} h hh ↦ by
      have hs := (mv_exists_glue hW hcov Z _ _ (mv_compat J hW.w h hh)).choose_spec
      apply biprod.hom_ext'
      · erw [biprod.inl_desc_assoc]
        apply (homFreeSheafEquiv J U Z).injective
        rw [homFreeSheafEquiv_naturality, Equiv.apply_symm_apply, hs.1]
      · erw [biprod.inr_desc_assoc]
        apply (homFreeSheafEquiv J V Z).injective
        rw [homFreeSheafEquiv_naturality, Equiv.apply_symm_apply, hs.2])
    (fun {Z} h hh m hm ↦ by
      have hs := (mv_exists_glue hW hcov Z _ _ (mv_compat J hW.w h hh)).choose_spec
      apply (homFreeSheafEquiv J X Z).injective
      rw [Equiv.apply_symm_apply]
      refine mv_ext hcov Z _ _ ?_ ?_
      · rw [hs.1, ← homFreeSheafEquiv_naturality, ← hm]
        erw [biprod.inl_desc_assoc]
      · rw [hs.2, ← homFreeSheafEquiv_naturality, ← hm]
        erw [biprod.inr_desc_assoc])

theorem mvShortComplex_shortExact (hW : IsPullback pU pV iU iV)
    (hcov : Sieve.ofTwoArrows iU iV ∈ J X) :
    (mvShortComplex J pU pV iU iV hW.w).ShortExact := by
  have h := (mvShortComplex J pU pV iU iV hW.w).exact_and_epi_g_iff_g_is_cokernel.2
    ⟨mvIsColimit J hW hcov⟩
  have : Mono pU := PullbackCone.mono_fst_of_is_pullback_of_mono hW.isLimit
  have : Mono ((freeSheafFunctor J).map pU) := mono_freeSheafFunctor_map J pU
  have : Mono ((mvShortComplex J pU pV iU iV hW.w).f) := by
    have : Mono ((mvShortComplex J pU pV iU iV hW.w).f ≫ biprod.fst) := by
      rw [biprod.lift_fst]
      infer_instance
    exact mono_of_mono _ biprod.fst
  have : Epi (mvShortComplex J pU pV iU iV hW.w).g := h.2
  exact { exact := h.1 }

end ShortComplex

section LongExact

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {W U V X : C} {pU : W ⟶ U} {pV : W ⟶ V} {iU : U ⟶ X} {iV : V ⟶ X}
  (G : Sheaf J Ab.{u + 1})

/-- The restriction map from the cohomology over `X` to the product of the cohomology over `U` and over `V`. -/
def mvRes (iU : U ⟶ X) (iV : V ⟶ X) (q : ℕ) :
    Ext (freeSheaf J X) G q →+ Ext (freeSheaf J U) G q × Ext (freeSheaf J V) G q :=
  AddMonoidHom.prod ((Ext.mk₀ ((freeSheafFunctor J).map iU)).precomp G (zero_add q))
    ((Ext.mk₀ ((freeSheafFunctor J).map iV)).precomp G (zero_add q))

lemma mvRes_apply (q : ℕ) (x : Ext (freeSheaf J X) G q) :
    mvRes J G iU iV q x = ((Ext.mk₀ ((freeSheafFunctor J).map iU)).comp x (zero_add q),
      (Ext.mk₀ ((freeSheafFunctor J).map iV)).comp x (zero_add q)) := rfl

variable (fac : pU ≫ iU = pV ≫ iV)

lemma biprodAddEquiv_mk₀_g_comp (q : ℕ) (x : Ext (freeSheaf J X) G q) :
    Ext.biprodAddEquiv ((Ext.mk₀ (mvShortComplex J pU pV iU iV fac).g).comp x (zero_add q)) =
      mvRes J G iU iV q x := by
  ext
  · rw [Ext.biprodAddEquiv_apply_fst, Ext.mk₀_comp_mk₀_assoc, biprod.inl_desc]
    rfl
  · rw [Ext.biprodAddEquiv_apply_snd, Ext.mk₀_comp_mk₀_assoc, biprod.inr_desc]
    rfl

variable [Mono iU] [Mono iV] (hW : IsPullback pU pV iU iV) (hcov : Sieve.ofTwoArrows iU iV ∈ J X)

include hW hcov

/-- The Mayer–Vietoris boundary map from the cohomology over `W` in degree `q` to the cohomology over `X` in degree `q + 1`. -/
def mvDelta (q : ℕ) : Ext (freeSheaf J W) G q →+ Ext (freeSheaf J X) G (q + 1) :=
  (mvShortComplex_shortExact J hW hcov).extClass.precomp G (add_comm 1 q)

theorem mv_exact_delta (q : ℕ) :
    Function.Exact (mvDelta J G hW hcov q) (mvRes J G iU iV (q + 1)) := by
  have hS := mvShortComplex_shortExact J hW hcov
  intro x
  constructor
  · intro hx
    rw [← biprodAddEquiv_mk₀_g_comp J G hW.w, AddEquiv.map_eq_zero_iff] at hx
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS G x hx (add_comm 1 q)
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← biprodAddEquiv_mk₀_g_comp J G hW.w, AddEquiv.map_eq_zero_iff]
    exact hS.comp_extClass_assoc _ (add_comm 1 q)

theorem mv_subsingleton (q : ℕ) (hU : Subsingleton (Ext (freeSheaf J U) G (q + 1)))
    (hV : Subsingleton (Ext (freeSheaf J V) G (q + 1)))
    (hW' : Subsingleton (Ext (freeSheaf J W) G q)) :
    Subsingleton (Ext (freeSheaf J X) G (q + 1)) := by
  suffices h : ∀ x : Ext (freeSheaf J X) G (q + 1), x = 0 from
    ⟨fun x y ↦ (h x).trans (h y).symm⟩
  intro x
  obtain ⟨y, rfl⟩ := ((mv_exact_delta J G hW hcov q) x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

end LongExact

end WeilConjectures.Etale


