-- Prove2me | Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
-- name    : WeilConjectures_Etale_SepClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:00:21.272549+00:00
-- url     : https://prove2.me/theorems/ea4249c3-2089-4110-a48e-255025defa5c
-- title:
--   Étale sheaves and cohomology over a separably closed field
-- statement:
--   Let $K$ be a separably closed field and $S=\operatorname{Spec}K$, a scheme with one point.
--
--   - Every étale $S$-scheme $V$ has, through each of its points $x$, a section $\sigma_x\colon S\to V$; the sections $\sigma_x$ form a covering of $V$.
--   - For a sheaf of sets $P$ on the small étale site of $S$, restriction along the sections is a bijection $P(V)\simeq\prod_{x\in V}P(S)$. A sheaf has a single section over an empty étale scheme (this holds over any base).
--   - A covering sieve of the terminal object contains the identity.
--   - An epimorphism of abelian étale sheaves on $S$ is surjective on sections over every $V$; so global sections preserve epimorphisms and the constant sheaf $\mathbb Z$ is projective.
--   - Hence $H^{n}(S,F)=0$ for every abelian étale sheaf $F$ and every $n\ge1$.
--   - For any morphism $i\colon S\to X$, the direct image $i_*$ on abelian étale sheaves is additive, preserves epimorphisms, finite colimits and finite limits: it is exact.
--
--   The exactness of $i_*$ is stated for any morphism from the spectrum of a separably closed field, not only for geometric points lying over a closed point.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.1 (tag 03QO), p. 83, of which the field case is proved here directly. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale sheaves and cohomology over a separably closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The terminal object of the small étale site of a scheme: the scheme itself with the identity. -/
abbrev termObj (S : Scheme.{u}) : S.Etale := Scheme.Etale.mk (𝟙 S)

/-- The object `termObj S` is terminal in the small étale site of `S`. -/
def termIsTerminal (S : Scheme.{u}) : IsTerminal (termObj S) :=
  IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    (fun U f ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w f))

lemma subsingleton_of_isEmpty {S : Scheme.{u}} {P : S.Etaleᵒᵖ ⥤ Type*}
    (hP : Presieve.IsSheaf (Scheme.smallEtaleTopology S) P) (Z : S.Etale) [IsEmpty Z.left] :
    Subsingleton (P.obj (op Z)) := by
  refine ⟨fun a b ↦ ?_⟩
  have h := hP ⊥ (mem_smallEtaleTopology_of_isEmpty (U := Z) ⊥)
  exact h.isSeparatedFor.ext (fun _ _ hf ↦ hf.elim)

variable {K : Type u} [Field K] [IsSepClosed K]

variable (K) in

/-- The spectrum of the field `K`, as a scheme. -/
abbrev SK : Scheme.{u} := Spec (CommRingCat.of K)

instance SK.instInhabited : Inhabited (SK K) := inferInstanceAs (Inhabited (Spec (CommRingCat.of K)))

instance SK.instSubsingleton : Subsingleton (SK K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))

lemma exists_section (V : (SK K).Etale) (x : V.left) :
    ∃ σ : termObj (SK K) ⟶ V, σ.left (default : SK K) = x := by
  obtain ⟨l, hl, hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom (𝟙 (SK K)) x
    (Subsingleton.elim (α := SK K) _ _)
  exact ⟨MorphismProperty.Over.homMk l hl trivial, hx⟩

/-- A chosen section of an étale scheme over the spectrum of a separably closed field through a given point. -/
def sec (V : (SK K).Etale) (x : V.left) : termObj (SK K) ⟶ V := (exists_section V x).choose

lemma sec_left_default (V : (SK K).Etale) (x : V.left) : (sec V x).left (default : SK K) = x :=
  (exists_section V x).choose_spec

lemma ofArrows_sec_mem (V : (SK K).Etale) :
    Sieve.ofArrows (fun _ : V.left ↦ termObj (SK K)) (sec V) ∈ Scheme.smallEtaleTopology (SK K) V := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, (default : SK K), sec_left_default V x⟩

variable {P : (SK K).Etaleᵒᵖ ⥤ Type*} (hP : Presieve.IsSheaf (Scheme.smallEtaleTopology (SK K)) P)

include hP in

lemma arrows_compatible (V : (SK K).Etale) (t : V.left → P.obj (op (termObj (SK K)))) :
    Presieve.Arrows.Compatible P (sec V) t := by
  intro x y Z gx gy hxy
  have hg : gx = gy := (termIsTerminal (SK K)).hom_ext _ _
  subst hg
  rcases isEmpty_or_nonempty Z.left with hZ | hZ
  · exact (subsingleton_of_isEmpty hP Z).elim _ _
  · obtain ⟨z⟩ := hZ
    have h1 := congr_arg (fun f : Z ⟶ V ↦ f.left z) hxy
    change (sec V x).left (gx.left z) = (sec V y).left (gx.left z) at h1
    have hd : gx.left z = (default : SK K) := Subsingleton.elim (α := SK K) _ _
    rw [hd, sec_left_default, sec_left_default] at h1
    subst h1
    rfl

include hP in

theorem bijective_restrict_sec (V : (SK K).Etale) :
    Function.Bijective (fun s : P.obj (op V) ↦ fun x : V.left ↦ P.map (sec V x).op s) := by
  have hS := hP _ (ofArrows_sec_mem V)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  refine ⟨fun a b hab ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨c, -, hc⟩ := hS (fun x ↦ P.map (sec V x).op a) (arrows_compatible hP V _)
    exact (hc a (fun _ ↦ rfl)).trans (hc b (fun x ↦ (congr_fun hab x).symm)).symm
  · obtain ⟨c, hc, -⟩ := hS t (arrows_compatible hP V t)
    exact ⟨c, funext hc⟩

omit [IsSepClosed K] in

lemma id_mem_of_mem {R : Sieve (termObj (SK K))}
    (hR : R ∈ Scheme.smallEtaleTopology (SK K) (termObj (SK K))) [IsSepClosed K] : R (𝟙 _) := by
  obtain ⟨𝒰, h, hw, le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hR
  obtain ⟨i, y, -⟩ := 𝒰.exists_eq (default : SK K)
  have hg := le _ _ ⟨i⟩
  obtain ⟨σ, -⟩ := exists_section ((𝒰.X i).asOverProp (SK K) (hw i)) y
  have := R.downward_closed hg σ
  rwa [(termIsTerminal _).hom_ext (σ ≫ _) (𝟙 _)] at this

lemma isSheaf_forget {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X) :
    Presieve.IsSheaf (Scheme.smallEtaleTopology X) (F.obj ⋙ forget Ab) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F.obj (forget Ab)).mp F.property)

theorem surjective_app_of_epi {F G : SmallEtaleAbelianSheaf (SK K)} (φ : F ⟶ G) [Epi φ]
    (V : (SK K).Etale) : Function.Surjective (φ.hom.app (op V)) := by
  have hls : Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology (SK K)) φ.hom :=
    (Sheaf.isLocallySurjective_iff_epi' Ab φ).mpr inferInstance
  have hT : Function.Surjective (φ.hom.app (op (termObj (SK K)))) := fun s ↦ by
    obtain ⟨t, ht⟩ := id_mem_of_mem (Presheaf.imageSieve_mem _ φ.hom s)
    exact ⟨t, by simpa using ht⟩
  intro s
  choose t ht using fun x : V.left ↦ hT (G.obj.map (sec V x).op s)
  obtain ⟨u, hu⟩ := (bijective_restrict_sec (isSheaf_forget F) V).2 t
  refine ⟨u, (bijective_restrict_sec (isSheaf_forget G) V).1 (funext fun x ↦ ?_)⟩
  have hux := congr_fun hu x
  simp only at hux
  change G.obj.map (sec V x).op (φ.hom.app (op V) u) = G.obj.map (sec V x).op s
  rw [← NatTrans.naturality_apply]
  change φ.hom.app _ ((F.obj ⋙ forget Ab).map (sec V x).op u) = _
  rw [hux, ht]

instance sheafSections_termObj_preservesEpimorphisms : ((sheafSections (Scheme.smallEtaleTopology (SK K)) Ab.{u + 1}).obj
    (op (termObj (SK K)))).PreservesEpimorphisms where
  preserves φ _ := (AddCommGrpCat.epi_iff_surjective _).mpr (surjective_app_of_epi φ _)

/-- The group of integers, lifted to a higher universe, is a projective abelian group. -/
instance projective_ulift_int : Projective (AddCommGrpCat.of (ULift.{u + 1} ℤ)) where
  factors {E X} f e he := by
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).mp he (f (ULift.up 1))
    refine ⟨AddCommGrpCat.ofHom ((zmultiplesHom E y).comp AddEquiv.ulift.toAddMonoidHom), ?_⟩
    ext ⟨n⟩
    change e (n • y) = f (ULift.up n)
    rw [map_zsmul, hy, ← map_zsmul]
    congr 1
    exact ULift.ext _ _ (by simp)

/-- Over the spectrum of a separably closed field, the constant sheaf of integers is a projective abelian étale sheaf. -/
instance projective_constZ :
    Projective ((constantSheaf (Scheme.smallEtaleTopology (SK K)) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ))) :=
  (constantSheafAdj _ Ab.{u + 1} (termIsTerminal (SK K))).map_projective _ inferInstance

theorem H_eq_zero (F : SmallEtaleAbelianSheaf (SK K)) (n : ℕ)
    (e : SmallEtaleCohomology (SK K) F (n + 1)) : e = 0 :=
  Abelian.Ext.eq_zero_of_projective e

instance subsingleton_smallEtaleCohomology_succ (F : SmallEtaleAbelianSheaf (SK K)) (n : ℕ) :
    Subsingleton (SmallEtaleCohomology (SK K) F (n + 1)) :=
  ⟨fun a b ↦ (H_eq_zero F n a).trans (H_eq_zero F n b).symm⟩

section GeometricPoint

variable {X : Scheme.{u}} (i : SK K ⟶ X)

/-- The direct image along a morphism from the spectrum of a separably closed field is additive. -/
instance pushforward_additive : (smallEtalePushforward i).Additive :=
  have : (smallEtalePushforward i).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint
  Functor.additive_of_preserves_binary_products _

/-- The direct image along a morphism from the spectrum of a separably closed field preserves epimorphisms. -/
instance pushforward_preservesEpimorphisms : (smallEtalePushforward i).PreservesEpimorphisms where
  preserves {F G} φ hφ := by
    have hs : ∀ U, Function.Surjective (((smallEtalePushforward i).map φ).hom.app U) :=
      fun U ↦ surjective_app_of_epi φ _
    have : Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X)
        ((smallEtalePushforward i).map φ).hom :=
      Presheaf.isLocallySurjective_of_surjective _ _ hs
    exact (Sheaf.isLocallySurjective_iff_epi' Ab ((smallEtalePushforward i).map φ)).mp this

/-- The direct image along a morphism from the spectrum of a separably closed field preserves finite colimits. -/
instance pushforward_preservesFiniteColimits :
    PreservesFiniteColimits (smallEtalePushforward i) := by
  have : (smallEtalePushforward i).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (smallEtalePushforward i)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- The direct image along a morphism from the spectrum of a separably closed field preserves finite limits. -/
instance pushforward_preservesFiniteLimits :
    PreservesFiniteLimits (smallEtalePushforward i) :=
  have : (smallEtalePushforward i).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint
  inferInstance

end GeometricPoint

end WeilConjectures.Etale


