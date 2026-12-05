-- Prove2me | Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
-- name    : FiniteFields_Etale_FiniteConstantExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:38:05.287464+00:00
-- url     : https://prove2.me/theorems/e4eb41f1-a057-5157-8012-ef1d30951375
-- title:
--   Presentations of finite locally constant sheaves and extensions
-- statement:
--   Let $X$ be a scheme and $F$ an abelian étale sheaf on $X$.
--
--   A **finite locally constant presentation** of $F$ consists of a jointly surjective étale family $\{U_k\to X\}$, finite abelian groups $A_k$, and isomorphisms $F|_{U_k}\cong\underline{A_k}$ with the constant sheaves.
--
--   - Two presentations, of $F$ and of $G$, have a **common covering**, on each member of which both sheaves are constant.
--   - **Extensions.** Let $0\to F_1\to F_2\to F_3\to0$ be a short exact sequence of abelian étale sheaves on $X$ and suppose $F_1$ and $F_3$ have finite locally constant presentations. Then $F_2$ has one: on a suitable refinement, the sequence is isomorphic to a sequence of constant sheaves attached to an extension of finite abelian groups.
--
--   The bundle contains the structure, the common covering and the construction for extensions, with its proofs.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 64.1 (tag 03RU), p. 100, and Lemma 64.6 (tag 03RX), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Presentations of finite locally constant sheaves and extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

/-- A presentation of an abelian étale sheaf as finite locally constant: a jointly surjective étale covering, finite abelian groups, and isomorphisms of the restrictions with the corresponding constant sheaves. -/
structure FiniteLocallyConstantPresentation {X : Scheme.{u}}
    (F : SmallEtaleAbelianSheaf X) where
  cover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X
  over : cover.Over X
  etale : ∀ j, AlgebraicGeometry.Etale (cover.X j ↘ X) := by
    letI := over
    exact fun j => cover.map_prop j
  coefficient : cover.I₀ → Ab.{u + 1}
  coefficient_finite : ∀ j, Finite (ToType (coefficient j))
  pullbackIso : ∀ j,
    (smallEtalePullback (cover.f j)).obj F ≅
      (constantSheaf (smallEtaleSiteTopology (cover.X j)) Ab.{u + 1}).obj
        (coefficient j)

namespace FiniteLocallyConstantPresentation

variable {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}

/-- The common covering of two presentations: each member of the first covering is covered by the pullback of the second. -/
def commonCover (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X := by
  letI := P.over
  letI := Q.over
  exact P.cover.bind fun i => Q.cover.pullbackCoverOver X (P.cover.f i)

instance commonCover_over (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) : (P.commonCover Q).Over X := by
  letI := P.over
  letI := Q.over
  dsimp [commonCover]
  infer_instance

/-- The projection from a member of the common covering to the corresponding member of the first covering. -/
def commonCoverToLeft (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) (j : (P.commonCover Q).I₀) :
    (P.commonCover Q).X j ⟶ P.cover.X j.1 := by
  letI := P.over
  letI := Q.over
  exact (Q.cover.pullbackCoverOver X (P.cover.f j.1)).f j.2

/-- The projection from a member of the common covering to the corresponding member of the second covering. -/
def commonCoverToRight (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) (j : (P.commonCover Q).I₀) :
    (P.commonCover Q).X j ⟶ Q.cover.X j.2 := by
  letI := P.over
  letI := Q.over
  exact (pullback.snd ((P.cover.f j.1).asOver X) ((Q.cover.f j.2).asOver X)).left

@[reassoc]
lemma commonCoverToRight_f (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) (j : (P.commonCover Q).I₀) :
    P.commonCoverToRight Q j ≫ Q.cover.f j.2 = (P.commonCover Q).f j := by
  letI := P.over
  letI := Q.over
  change _ =
    (pullback.fst ((P.cover.f j.1).asOver X) ((Q.cover.f j.2).asOver X)).left ≫
      P.cover.f j.1
  exact congrArg CategoryTheory.Over.Hom.left
    (show pullback.snd ((P.cover.f j.1).asOver X) ((Q.cover.f j.2).asOver X) ≫
          (Q.cover.f j.2).asOver X =
        pullback.fst ((P.cover.f j.1).asOver X) ((Q.cover.f j.2).asOver X) ≫
          (P.cover.f j.1).asOver X from pullback.condition.symm)

/-- On each member of the common covering, the first sheaf is isomorphic to a finite constant sheaf. -/
def commonCoverLeftIso (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) (j : (P.commonCover Q).I₀) :
    (smallEtalePullback ((P.commonCover Q).f j)).obj F ≅
      (constantSheaf (smallEtaleSiteTopology ((P.commonCover Q).X j)) Ab.{u + 1}).obj
        (P.coefficient j.1) :=
  (smallEtalePullbackComp (P.commonCoverToLeft Q j) (P.cover.f j.1)).app F ≪≫
    (smallEtalePullback (P.commonCoverToLeft Q j)).mapIso (P.pullbackIso j.1) ≪≫
      (smallEtalePullbackConstantIso (P.commonCoverToLeft Q j)).app (P.coefficient j.1)

/-- On each member of the common covering, the second sheaf is isomorphic to a finite constant sheaf. -/
def commonCoverRightIso (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) (j : (P.commonCover Q).I₀) :
    (smallEtalePullback ((P.commonCover Q).f j)).obj G ≅
      (constantSheaf (smallEtaleSiteTopology ((P.commonCover Q).X j)) Ab.{u + 1}).obj
        (Q.coefficient j.2) := by
  rw [← P.commonCoverToRight_f Q j]
  exact
    (smallEtalePullbackComp (P.commonCoverToRight Q j) (Q.cover.f j.2)).app G ≪≫
      (smallEtalePullback (P.commonCoverToRight Q j)).mapIso (Q.pullbackIso j.2) ≪≫
        (smallEtalePullbackConstantIso (P.commonCoverToRight Q j)).app (Q.coefficient j.2)

end FiniteLocallyConstantPresentation

section LocalSectionPullback

variable {X Y : Scheme.{u}} [X.Over Y] (hX : AlgebraicGeometry.Etale (X ↘ Y))

private def smallEtalePullbackDiagonal :
    (⊤_ SmallEtaleSite X) ⟶
      (smallEtaleBaseChange (X ↘ Y)).obj (X.asOverProp Y hX) := by
  let d : (⊤_ SmallEtaleSite X).left ⟶ pullback (X ↘ Y) (X ↘ Y) :=
    pullback.lift (⊤_ SmallEtaleSite X).hom (⊤_ SmallEtaleSite X).hom (by simp)
  refine MorphismProperty.Over.homMk d ?_
  exact pullback.lift_snd _ _ _

private def smallEtalePullbackLocalSectionsMap (F : SmallEtaleAbelianSheaf Y) :
    F.obj.obj (op (X.asOverProp Y hX)) ⟶
      ((smallEtalePullback (X ↘ Y)).obj F).obj.obj (op (⊤_ SmallEtaleSite X)) :=
  ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app F).hom.app
      (op (X.asOverProp Y hX)) ≫
    ((smallEtalePullback (X ↘ Y)).obj F).obj.map (smallEtalePullbackDiagonal hX).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private lemma smallEtalePullbackLocalSectionsMap_naturality
    {F G : SmallEtaleAbelianSheaf Y} (α : F ⟶ G) :
    smallEtalePullbackLocalSectionsMap hX F ≫
        ((smallEtalePullback (X ↘ Y)).map α).hom.app (op (⊤_ SmallEtaleSite X)) =
      α.hom.app (op (X.asOverProp Y hX)) ≫
        smallEtalePullbackLocalSectionsMap hX G := by
  dsimp [smallEtalePullbackLocalSectionsMap]
  have hUnit := congr_app (congrArg (fun k => k.hom)
    ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.naturality α))
      (op (X.asOverProp Y hX))
  change
    α.hom.app (op (X.asOverProp Y hX)) ≫
        ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app G).hom.app
          (op (X.asOverProp Y hX)) =
      ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app F).hom.app
          (op (X.asOverProp Y hX)) ≫
        ((smallEtalePullback (X ↘ Y)).map α).hom.app
          (op ((smallEtaleBaseChange (X ↘ Y)).obj (X.asOverProp Y hX))) at hUnit
  have hNat := ((smallEtalePullback (X ↘ Y)).map α).hom.naturality
    (smallEtalePullbackDiagonal hX).op
  have hUnitAssoc := congrArg (fun z => z ≫
    ((smallEtalePullback (X ↘ Y)).obj G).obj.map
      (smallEtalePullbackDiagonal hX).op) hUnit
  simp only [Category.assoc] at hUnitAssoc
  rw [hUnitAssoc]
  have hNatAssoc := congrArg (fun z =>
    ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app F).hom.app
      (op (X.asOverProp Y hX)) ≫ z) hNat
  simpa only [Category.assoc] using hNatAssoc

private def smallEtalePullbackConstantSectionsAdjunction (f : X ⟶ Y) :
    constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1} ⋙ smallEtalePullback f ⊣
      (sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
        (op (⊤_ SmallEtaleSite X)) :=
  Adjunction.ofNatIsoRight
    ((constantSheafAdj (smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal).comp
      (smallEtalePullbackPushforwardAdjunction f))
    (smallEtalePushforwardTerminalSectionsIso f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma smallEtalePullbackLocalSectionsMap_constant (A : Ab.{u + 1}) :
    (toSheafify (smallEtaleSiteTopology Y)
          ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app
          (op (X.asOverProp Y hX)) ≫
        smallEtalePullbackLocalSectionsMap hX
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A) ≫
        ((smallEtalePullbackConstantIso (X ↘ Y)).hom.app A).hom.app
          (op (⊤_ SmallEtaleSite X)) =
      (toSheafify (smallEtaleSiteTopology X)
        ((Functor.const (SmallEtaleSite X)ᵒᵖ).obj A)).app
          (op (⊤_ SmallEtaleSite X)) := by
  let aT := smallEtalePullbackConstantSectionsAdjunction (X ↘ Y)
  let aX := constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal
  have h := aT.homEquiv_leftAdjointUniq_hom_app aX A
  have hUnit :
      (toSheafify (smallEtaleSiteTopology Y)
          ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app
          (op (X.asOverProp Y hX)) ≫
        smallEtalePullbackLocalSectionsMap hX
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A) =
      aT.unit.app A := by
    let t : X.asOverProp Y hX ⟶ (⊤_ SmallEtaleSite Y) :=
      terminalIsTerminal.from (X.asOverProp Y hX)
    let e : (smallEtaleBaseChange (X ↘ Y)).obj (⊤_ SmallEtaleSite Y) ≅
        (⊤_ SmallEtaleSite X) := PreservesTerminal.iso (smallEtaleBaseChange (X ↘ Y))
    have ht : smallEtalePullbackDiagonal hX ≫
        (smallEtaleBaseChange (X ↘ Y)).map t = e.inv := by
      exact (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange (X ↘ Y))
        (⊤_ SmallEtaleSite Y)).hom_ext _ _
    dsimp [aT, smallEtalePullbackConstantSectionsAdjunction,
      smallEtalePullbackLocalSectionsMap]
    rw [Adjunction.comp_unit_app]
    dsimp [smallEtalePushforwardTerminalSectionsIso]
    have hConst := (toSheafify (smallEtaleSiteTopology Y)
      ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).naturality t.op
    change
      (𝟙 A) ≫
          (toSheafify (smallEtaleSiteTopology Y)
            ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app
              (op (X.asOverProp Y hX)) =
        (toSheafify (smallEtaleSiteTopology Y)
          ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app
            (op (⊤_ SmallEtaleSite Y)) ≫
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map t.op at hConst
    rw [Category.id_comp] at hConst
    have hPull := ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).hom.naturality t.op
    change
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map t.op ≫
          ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app
            ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).hom.app
            (op (X.asOverProp Y hX)) =
        ((smallEtalePullbackPushforwardAdjunction (X ↘ Y)).unit.app
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).hom.app
            (op (⊤_ SmallEtaleSite Y)) ≫
          ((smallEtalePullback (X ↘ Y)).obj
            ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).obj.map
              ((smallEtaleBaseChange (X ↘ Y)).map t).op at hPull
    rw [hConst]
    have hPullAssoc := congrArg (fun z =>
      (toSheafify (smallEtaleSiteTopology Y)
        ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app
          (op (⊤_ SmallEtaleSite Y)) ≫ z ≫
        ((smallEtalePullback (X ↘ Y)).obj
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).obj.map
            (smallEtalePullbackDiagonal hX).op) hPull
    simp only [Category.assoc] at hPullAssoc
    rw [Category.assoc]
    rw [hPullAssoc]
    rw [← ((smallEtalePullback (X ↘ Y)).obj
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)).obj.map_comp]
    rw [← op_comp, ht]
    dsimp [e]
    rw [Category.assoc]
    congr 1
  have hUnitAssoc := congrArg (fun z => z ≫
    ((smallEtalePullbackConstantIso (X ↘ Y)).hom.app A).hom.app
      (op (⊤_ SmallEtaleSite X))) hUnit
  simp only [Category.assoc] at hUnitAssoc
  rw [hUnitAssoc]
  change aT.unit.app A ≫
      ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
        (op (⊤_ SmallEtaleSite X))).map
          ((smallEtalePullbackConstantIso (X ↘ Y)).hom.app A) = aX.unit.app A
  have hIso : (aT.leftAdjointUniq aX).hom.app A =
      (smallEtalePullbackConstantIso (X ↘ Y)).hom.app A := by
    rfl
  rw [← hIso]
  simpa only [Adjunction.homEquiv_unit] using h

end LocalSectionPullback

/-- Data presenting the middle term of a short complex of abelian étale sheaves as finite constant on an étale covering. -/
structure FiniteConstantShortExactMiddleData {X : Scheme.{u}}
    (S : ShortComplex (SmallEtaleAbelianSheaf X)) where
  cover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X
  over : cover.Over X
  etale : ∀ j, AlgebraicGeometry.Etale (cover.X j ↘ X) := by
    letI := over
    exact fun j => cover.map_prop j
  coefficient : cover.I₀ → ShortComplex Ab.{u + 1}
  coefficient_finite₁ : ∀ j, Finite (ToType (coefficient j).X₁)
  coefficient_finite₂ : ∀ j, Finite (ToType (coefficient j).X₂)
  coefficient_finite₃ : ∀ j, Finite (ToType (coefficient j).X₃)
  coefficient_shortExact : ∀ j, (coefficient j).ShortExact
  comparison : ∀ j,
    (coefficient j).map
        (constantSheaf (smallEtaleSiteTopology (cover.X j)) Ab.{u + 1}) ≅
      S.map (smallEtalePullback (cover.f j))

section ConstantSections

variable (X : Scheme.{u})

private def constantSectionMap (A : Ab.{u + 1}) (U : SmallEtaleSite X) :
    A ⟶ ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A).obj.obj (op U) :=
  (toSheafify (smallEtaleSiteTopology X)
    ((Functor.const (SmallEtaleSite X)ᵒᵖ).obj A)).app (op U)

private def identityEtaleObject (X : Scheme.{u}) : SmallEtaleSite X :=
  X.asOverProp X (by infer_instance)

private def smallEtaleTerminalPoint (x : X) : (⊤_ SmallEtaleSite X).left :=
  (terminalIsTerminal.from (identityEtaleObject X)).left x

private lemma constantSectionMap_injective (x : (⊤_ SmallEtaleSite X).left)
    (A : Ab.{u + 1}) :
    Function.Injective (constantSectionMap X A (⊤_ SmallEtaleSite X)) := by
  intro a b hab
  let P := (Functor.const (SmallEtaleSite X)ᵒᵖ).obj A
  let U : (SmallEtaleSite X)ᵒᵖ := op (⊤_ SmallEtaleSite X)
  have hR : Presheaf.equalizerSieve (F := P) (X := U) a b ∈
        (smallEtaleSiteTopology X) U.unop :=
    Presheaf.equalizerSieve_mem (smallEtaleSiteTopology X)
      (toSheafify (smallEtaleSiteTopology X) P) _ _ hab
  obtain ⟨𝒰, h𝒰, p, hle⟩ :=
    (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology
      U.unop _).1 hR
  let i := 𝒰.idx x
  have hi := hle _ _ ⟨i⟩
  change a = b at hi
  exact hi

end ConstantSections

section LocalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact) (A C : Ab.{u + 1})
  (eA : S.X₁ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A)
  (eC : S.X₃ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
  [Finite (ToType A)] [Finite (ToType C)]

include hS

private def finiteConstantQuotient :
    S.X₂ ⟶ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C :=
  S.g ≫ eC.hom

private theorem finiteConstantMiddleLifts :
    ∃ (𝒰 : Scheme.Cover.{u}
        (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X)
      (h𝒰 : 𝒰.Over X) (p : ∀ j, AlgebraicGeometry.Etale (𝒰.X j ↘ X)),
      letI := h𝒰
      ∀ j c, ∃ t : ToType
          (S.X₂.obj.obj (op ((𝒰.X j).asOverProp X (p j)))),
        (finiteConstantQuotient S C eC).hom.app _ t =
          ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C).obj.map
            ((𝒰.f j).asOverProp X).op
            (constantSectionMap X C (identityEtaleObject X) c) := by
  haveI : Epi (finiteConstantQuotient S C eC) := by
    dsimp [finiteConstantQuotient]
    haveI := hS.epi_g
    infer_instance
  haveI : Presheaf.IsLocallySurjective (smallEtaleSiteTopology X)
      (finiteConstantQuotient S C eC).hom := by
    change Sheaf.IsLocallySurjective (finiteConstantQuotient S C eC)
    exact (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1}
      (finiteConstantQuotient S C eC)).2 inferInstance
  exact finiteLocalSectionRefinement (U := identityEtaleObject X)
    (finiteConstantQuotient S C eC).hom
    (fun c => constantSectionMap X C (identityEtaleObject X) c)

private def middleLiftCover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X :=
  (finiteConstantMiddleLifts S hS C eC).choose

@[reducible] private def middleLiftCoverOver : (middleLiftCover S hS C eC).Over X :=
  (finiteConstantMiddleLifts S hS C eC).choose_spec.choose

@[reducible] private def middleLiftCoverEtale
    (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    AlgebraicGeometry.Etale ((middleLiftCover S hS C eC).X j ↘ X) :=
  by
    letI := middleLiftCoverOver S hS C eC
    exact (finiteConstantMiddleLifts S hS C eC).choose_spec.choose_spec.choose j

private def middleLift (j : (middleLiftCover S hS C eC).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    ToType (S.X₂.obj.obj
      (op (((middleLiftCover S hS C eC).X j).asOverProp X
        (middleLiftCoverEtale S hS C eC j)))) := by
  letI := middleLiftCoverOver S hS C eC
  exact ((finiteConstantMiddleLifts S hS C eC).choose_spec.choose_spec.choose_spec
    j c).choose

private lemma middleLift_spec (j : (middleLiftCover S hS C eC).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    (finiteConstantQuotient S C eC).hom.app _ (middleLift S hS C eC j c) =
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C).obj.map
        (((middleLiftCover S hS C eC).f j).asOverProp X).op
        (constantSectionMap X C (identityEtaleObject X) c) := by
  letI := middleLiftCoverOver S hS C eC
  exact ((finiteConstantMiddleLifts S hS C eC).choose_spec.choose_spec.choose_spec
    j c).choose_spec

private def middleLiftPulledSequence (j : (middleLiftCover S hS C eC).I₀) :
    ShortComplex (SmallEtaleAbelianSheaf ((middleLiftCover S hS C eC).X j)) := by
  letI := middleLiftCoverOver S hS C eC
  exact S.map (smallEtalePullback (((middleLiftCover S hS C eC).X j) ↘ X))

private def middleLiftLeftIso (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    (middleLiftPulledSequence S hS C eC j).X₁ ≅
      (constantSheaf
        (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1}).obj A := by
  letI := middleLiftCoverOver S hS C eC
  exact (smallEtalePullback _).mapIso eA ≪≫
    (smallEtalePullbackConstantIso _).app A

private def middleLiftRightIso (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    (middleLiftPulledSequence S hS C eC j).X₃ ≅
      (constantSheaf
        (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1}).obj C := by
  letI := middleLiftCoverOver S hS C eC
  exact (smallEtalePullback _).mapIso eC ≪≫
    (smallEtalePullbackConstantIso _).app C

private def middleLiftPulledSection (j : (middleLiftCover S hS C eC).I₀)
    (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    ToType ((middleLiftPulledSequence S hS C eC j).X₂.obj.obj
      (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))) := by
  letI := middleLiftCoverOver S hS C eC
  exact smallEtalePullbackLocalSectionsMap (middleLiftCoverEtale S hS C eC j) S.X₂
    (middleLift S hS C eC j c)

private lemma middleLiftPulledSection_spec
    (j : (middleLiftCover S hS C eC).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    ((middleLiftPulledSequence S hS C eC j).g ≫
        (middleLiftRightIso S hS C eC j).hom).hom.app _
        (middleLiftPulledSection S hS C eC j c) =
      constantSectionMap ((middleLiftCover S hS C eC).X j) C
        (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)) c := by
  letI := middleLiftCoverOver S hS C eC
  let f := ((middleLiftCover S hS C eC).X j ↘ X)
  have hmap :
      (middleLiftPulledSequence S hS C eC j).g ≫
          (middleLiftRightIso S hS C eC j).hom =
        (smallEtalePullback f).map (finiteConstantQuotient S C eC) ≫
          (smallEtalePullbackConstantIso f).hom.app C := by
    dsimp [middleLiftPulledSequence, middleLiftRightIso, finiteConstantQuotient, f]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rfl
  rw [hmap]
  change
    (((smallEtalePullback f).map (finiteConstantQuotient S C eC)).hom.app _ ≫
        ((smallEtalePullbackConstantIso f).hom.app C).hom.app _)
        (middleLiftPulledSection S hS C eC j c) = _
  rw [ConcreteCategory.comp_apply]
  dsimp [middleLiftPulledSection]
  have hnat := ConcreteCategory.congr_hom
    (smallEtalePullbackLocalSectionsMap_naturality
      (middleLiftCoverEtale S hS C eC j) (finiteConstantQuotient S C eC))
    (middleLift S hS C eC j c)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat]
  rw [middleLift_spec]
  let U : SmallEtaleSite X :=
    ((middleLiftCover S hS C eC).X j).asOverProp X
      (middleLiftCoverEtale S hS C eC j)
  let t : U ⟶ identityEtaleObject X :=
    ((middleLiftCover S hS C eC).f j).asOverProp X
  have hconst := (toSheafify (smallEtaleSiteTopology X)
    ((Functor.const (SmallEtaleSite X)ᵒᵖ).obj C)).naturality
      t.op
  change
    (𝟙 C) ≫ constantSectionMap X C U =
      constantSectionMap X C (identityEtaleObject X) ≫
        ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C).obj.map
          t.op at hconst
  rw [Category.id_comp] at hconst
  have hconstPoint := ConcreteCategory.congr_hom hconst c
  simp only [ConcreteCategory.comp_apply] at hconstPoint
  change
    ((smallEtalePullbackConstantIso f).hom.app C).hom.app _
      (smallEtalePullbackLocalSectionsMap (middleLiftCoverEtale S hS C eC j)
        ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
        (((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C).obj.map t.op
          (constantSectionMap X C (identityEtaleObject X) c))) = _
  rw [← hconstPoint]
  exact ConcreteCategory.congr_hom
    (smallEtalePullbackLocalSectionsMap_constant
      (middleLiftCoverEtale S hS C eC j) C) c

private abbrev MiddleRelation :=
  Sum PUnit.{u + 1} (Sum (ToType C × ToType C) (ToType C))

private def middleLiftDefect (j : (middleLiftCover S hS C eC).I₀)
    (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    ToType ((middleLiftPulledSequence S hS C eC j).X₂.obj.obj
      (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))) := by
  letI := middleLiftCoverOver S hS C eC
  exact match r with
  | .inl _ => middleLiftPulledSection S hS C eC j 0
  | .inr (.inl (c, d)) =>
      middleLiftPulledSection S hS C eC j c +
        middleLiftPulledSection S hS C eC j d -
          middleLiftPulledSection S hS C eC j (c + d)
  | .inr (.inr c) =>
      -middleLiftPulledSection S hS C eC j c -
        middleLiftPulledSection S hS C eC j (-c)

private lemma middleLiftDefect_mapsToZero
    (j : (middleLiftCover S hS C eC).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    ((middleLiftPulledSequence S hS C eC j).g ≫
        (middleLiftRightIso S hS C eC j).hom).hom.app _
      (middleLiftDefect S hS C eC j r) = 0 := by
  letI := middleLiftCoverOver S hS C eC
  rcases r with (_ | ⟨c, d⟩ | c)
  · change
      ((middleLiftPulledSequence S hS C eC j).g ≫
        (middleLiftRightIso S hS C eC j).hom).hom.app _
          (middleLiftPulledSection S hS C eC j 0) = 0
    rw [middleLiftPulledSection_spec]
    exact map_zero _
  · change
      ((middleLiftPulledSequence S hS C eC j).g ≫
        (middleLiftRightIso S hS C eC j).hom).hom.app _
          (middleLiftPulledSection S hS C eC j c +
            middleLiftPulledSection S hS C eC j d -
              middleLiftPulledSection S hS C eC j (c + d)) = 0
    rw [map_sub, map_add, middleLiftPulledSection_spec,
      middleLiftPulledSection_spec, middleLiftPulledSection_spec, map_add, sub_self]
  · change
      ((middleLiftPulledSequence S hS C eC j).g ≫
        (middleLiftRightIso S hS C eC j).hom).hom.app _
          (-middleLiftPulledSection S hS C eC j c -
            middleLiftPulledSection S hS C eC j (-c)) = 0
    rw [map_sub, map_neg, middleLiftPulledSection_spec,
      middleLiftPulledSection_spec, map_neg, sub_neg_eq_add, neg_add_cancel]

private def middleLiftSectionSequence (j : (middleLiftCover S hS C eC).I₀) :
    ShortComplex Ab.{u + 1} := by
  letI := middleLiftCoverOver S hS C eC
  exact (middleLiftPulledSequence S hS C eC j).map
    (sheafToPresheaf
      (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1} ⋙
        (evaluation (SmallEtaleSite ((middleLiftCover S hS C eC).X j))ᵒᵖ
          Ab.{u + 1}).obj
            (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j))))

private lemma middleLiftSectionSequence_exact
    (j : (middleLiftCover S hS C eC).I₀) :
    (middleLiftSectionSequence S hS C eC j).Exact := by
  letI := middleLiftCoverOver S hS C eC
  let Γ := sheafToPresheaf
    (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1} ⋙
      (evaluation (SmallEtaleSite ((middleLiftCover S hS C eC).X j))ᵒᵖ
        Ab.{u + 1}).obj
          (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))
  have hSV : (middleLiftPulledSequence S hS C eC j).ShortExact :=
    smallEtalePullback_map_shortExact _ hS
  apply ShortComplex.exact_of_f_is_kernel
  exact KernelFork.mapIsLimit
    _
    hSV.fIsKernel Γ

private def middleLiftDefectPreimage
    (j : (middleLiftCover S hS C eC).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    ToType ((middleLiftPulledSequence S hS C eC j).X₁.obj.obj
      (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))) := by
  letI := middleLiftCoverOver S hS C eC
  have hz : (middleLiftSectionSequence S hS C eC j).g
      (middleLiftDefect S hS C eC j r) = 0 := by
    change (middleLiftPulledSequence S hS C eC j).g.hom.app _
      (middleLiftDefect S hS C eC j r) = 0
    have hz' := middleLiftDefect_mapsToZero S hS C eC j r
    have hi : Function.Injective
        ((middleLiftRightIso S hS C eC j).hom.hom.app
          (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    apply hi
    change (middleLiftRightIso S hS C eC j).hom.hom.app _
      ((middleLiftPulledSequence S hS C eC j).g.hom.app _
        (middleLiftDefect S hS C eC j r)) = 0 at hz'
    simpa only [map_zero] using hz'
  change ToType (middleLiftSectionSequence S hS C eC j).X₁
  exact Classical.choose (((middleLiftSectionSequence S hS C eC j).ab_exact_iff).1
    (middleLiftSectionSequence_exact S hS C eC j)
      (middleLiftDefect S hS C eC j r) hz)

private lemma middleLiftDefectPreimage_spec
    (j : (middleLiftCover S hS C eC).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    (middleLiftPulledSequence S hS C eC j).f.hom.app _
        (middleLiftDefectPreimage S hS C eC j r) =
      middleLiftDefect S hS C eC j r := by
  letI := middleLiftCoverOver S hS C eC
  have hz : (middleLiftSectionSequence S hS C eC j).g
      (middleLiftDefect S hS C eC j r) = 0 := by
    change (middleLiftPulledSequence S hS C eC j).g.hom.app _
      (middleLiftDefect S hS C eC j r) = 0
    have hz' := middleLiftDefect_mapsToZero S hS C eC j r
    have hi : Function.Injective
        ((middleLiftRightIso S hS C eC j).hom.hom.app
          (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j)))) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    apply hi
    change (middleLiftRightIso S hS C eC j).hom.hom.app _
      ((middleLiftPulledSequence S hS C eC j).g.hom.app _
        (middleLiftDefect S hS C eC j r)) = 0 at hz'
    simpa only [map_zero] using hz'
  change (middleLiftSectionSequence S hS C eC j).f
      (middleLiftDefectPreimage S hS C eC j r) =
    middleLiftDefect S hS C eC j r
  exact Classical.choose_spec (((middleLiftSectionSequence S hS C eC j).ab_exact_iff).1
    (middleLiftSectionSequence_exact S hS C eC j)
      (middleLiftDefect S hS C eC j r) hz)

private def middleLiftDefectLeftSection
    (j : (middleLiftCover S hS C eC).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    ToType (((constantSheaf
      (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1}).obj A).obj.obj
        (op (identityEtaleObject ((middleLiftCover S hS C eC).X j)))) := by
  letI := middleLiftCoverOver S hS C eC
  let Y := (middleLiftCover S hS C eC).X j
  exact ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map
      (terminalIsTerminal.from (identityEtaleObject Y)).op
    ((middleLiftLeftIso S hS A C eA eC j).hom.hom.app _
      (middleLiftDefectPreimage S hS C eC j r))

include A eA

omit [Finite (ToType A)] in
private theorem finiteConstantRelationRefinement
    (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    ∃ (𝒱 : Scheme.Cover.{u}
        (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale)
          ((middleLiftCover S hS C eC).X j))
      (h𝒱 : 𝒱.Over ((middleLiftCover S hS C eC).X j))
      (p : ∀ k, AlgebraicGeometry.Etale
        (𝒱.X k ↘ ((middleLiftCover S hS C eC).X j))),
      letI := h𝒱
      ∀ k r, ∃ a : ToType A,
        constantSectionMap ((middleLiftCover S hS C eC).X j) A
            ((𝒱.X k).asOverProp _ (p k)) a =
          ((constantSheaf
            (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1}).obj A).obj.map
              ((𝒱.f k).asOverProp _).op
              (middleLiftDefectLeftSection S hS A C eA eC j r) := by
  letI := middleLiftCoverOver S hS C eC
  exact finiteLocalSectionRefinement
    (toSheafify (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j))
      ((Functor.const (SmallEtaleSite ((middleLiftCover S hS C eC).X j))ᵒᵖ).obj A))
    (middleLiftDefectLeftSection S hS A C eA eC j)

private def relationCover (j : (middleLiftCover S hS C eC).I₀) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale)
        ((middleLiftCover S hS C eC).X j) := by
  letI := middleLiftCoverOver S hS C eC
  exact (finiteConstantRelationRefinement S hS A C eA eC j).choose

@[reducible] private def relationCoverOver (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    (relationCover S hS A C eA eC j).Over ((middleLiftCover S hS C eC).X j) := by
  letI := middleLiftCoverOver S hS C eC
  exact (finiteConstantRelationRefinement S hS A C eA eC j).choose_spec.choose

@[reducible] private def relationCoverEtale (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    AlgebraicGeometry.Etale
      ((relationCover S hS A C eA eC j).X k ↘
        ((middleLiftCover S hS C eC).X j)) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact (finiteConstantRelationRefinement S hS A C eA eC j).choose_spec.choose_spec.choose k

private def relationCoefficient (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (r : MiddleRelation C) : ToType A := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact ((finiteConstantRelationRefinement S hS A C eA eC j).choose_spec.choose_spec.choose_spec
    k r).choose

omit [Finite (ToType A)] in
private lemma relationCoefficient_spec (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    constantSectionMap ((middleLiftCover S hS C eC).X j) A
        (((relationCover S hS A C eA eC j).X k).asOverProp _
          (relationCoverEtale S hS A C eA eC j k))
        (relationCoefficient S hS A C eA eC j k r) =
      ((constantSheaf
        (smallEtaleSiteTopology ((middleLiftCover S hS C eC).X j)) Ab.{u + 1}).obj A).obj.map
          (((relationCover S hS A C eA eC j).f k).asOverProp _).op
          (middleLiftDefectLeftSection S hS A C eA eC j r) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact ((finiteConstantRelationRefinement S hS A C eA eC j).choose_spec.choose_spec.choose_spec
    k r).choose_spec

private def relationPulledSequence (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) :
    ShortComplex (SmallEtaleAbelianSheaf
      ((relationCover S hS A C eA eC j).X k)) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact (middleLiftPulledSequence S hS C eC j).map
    (smallEtalePullback
      ((relationCover S hS A C eA eC j).X k ↘
        (middleLiftCover S hS C eC).X j))

private def relationLeftIso (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    (relationPulledSequence S hS A C eA eC j k).X₁ ≅
      (constantSheaf
        (smallEtaleSiteTopology ((relationCover S hS A C eA eC j).X k)) Ab.{u + 1}).obj A := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact (smallEtalePullback _).mapIso (middleLiftLeftIso S hS A C eA eC j) ≪≫
    (smallEtalePullbackConstantIso _).app A

private def relationRightIso (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    (relationPulledSequence S hS A C eA eC j k).X₃ ≅
      (constantSheaf
        (smallEtaleSiteTopology ((relationCover S hS A C eA eC j).X k)) Ab.{u + 1}).obj C := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact (smallEtalePullback _).mapIso (middleLiftRightIso S hS C eC j) ≪≫
    (smallEtalePullbackConstantIso _).app C

private def relationRestrictionHom (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    (middleLiftPulledSequence S hS C eC j).X₂.obj.obj
        (op (⊤_ SmallEtaleSite ((middleLiftCover S hS C eC).X j))) ⟶
      (relationPulledSequence S hS A C eA eC j k).X₂.obj.obj
        (op (⊤_ SmallEtaleSite ((relationCover S hS A C eA eC j).X k))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  let Y := (middleLiftCover S hS C eC).X j
  let Z := (relationCover S hS A C eA eC j).X k
  let hZ := relationCoverEtale S hS A C eA eC j k
  let Q := middleLiftPulledSequence S hS C eC j
  let t : identityEtaleObject Y ⟶ (⊤_ SmallEtaleSite Y) :=
    terminalIsTerminal.from (identityEtaleObject Y)
  let v : Z.asOverProp Y hZ ⟶ identityEtaleObject Y :=
    ((relationCover S hS A C eA eC j).f k).asOverProp Y
  exact Q.X₂.obj.map t.op ≫ Q.X₂.obj.map v.op ≫
    smallEtalePullbackLocalSectionsMap hZ Q.X₂

private def relationPulledLift (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    ToType ((relationPulledSequence S hS A C eA eC j k).X₂.obj.obj
      (op (⊤_ SmallEtaleSite ((relationCover S hS A C eA eC j).X k)))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact relationRestrictionHom S hS A C eA eC j k
    (middleLiftPulledSection S hS C eC j c)

private def relationDefect (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    ToType ((relationPulledSequence S hS A C eA eC j k).X₂.obj.obj
      (op (⊤_ SmallEtaleSite ((relationCover S hS A C eA eC j).X k)))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact relationRestrictionHom S hS A C eA eC j k
    (middleLiftDefect S hS C eC j r)

omit [Finite (ToType A)] in
private lemma relationDefect_add
    (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (c d : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    relationDefect S hS A C eA eC j k (.inr (.inl (c, d))) =
      relationPulledLift S hS A C eA eC j k c +
        relationPulledLift S hS A C eA eC j k d -
          relationPulledLift S hS A C eA eC j k (c + d) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  simp only [relationDefect, relationPulledLift, middleLiftDefect, map_add, map_sub]

omit [Finite (ToType A)] in
private lemma relationDefect_neg
    (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    relationDefect S hS A C eA eC j k (.inr (.inr c)) =
      -relationPulledLift S hS A C eA eC j k c -
        relationPulledLift S hS A C eA eC j k (-c) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  simp only [relationDefect, relationPulledLift, middleLiftDefect, map_neg, map_sub]

omit [Finite (ToType A)] in

private lemma relationCoefficient_mapsToDefect
    (j : (middleLiftCover S hS C eC).I₀)
    (k : (relationCover S hS A C eA eC j).I₀) (r : MiddleRelation C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    (((relationLeftIso S hS A C eA eC j k).inv ≫
        (relationPulledSequence S hS A C eA eC j k).f).hom.app _)
        (constantSectionMap _ A (⊤_ SmallEtaleSite _) <|
          relationCoefficient S hS A C eA eC j k r) =
      relationDefect S hS A C eA eC j k r := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  let Y := (middleLiftCover S hS C eC).X j
  let Z := (relationCover S hS A C eA eC j).X k
  let f := Z ↘ Y
  let hZ := relationCoverEtale S hS A C eA eC j k
  let Q := middleLiftPulledSequence S hS C eC j
  let L := middleLiftLeftIso S hS A C eA eC j
  let cIso := (smallEtalePullbackConstantIso f).app A
  let U := op (⊤_ SmallEtaleSite Z)
  let V := op (Z.asOverProp Y hZ)
  have hConst := smallEtalePullbackLocalSectionsMap_constant hZ A
  have hConstInv : constantSectionMap Z A (⊤_ SmallEtaleSite Z) ≫
        cIso.inv.hom.app U =
      constantSectionMap Y A (Z.asOverProp Y hZ) ≫
        smallEtalePullbackLocalSectionsMap hZ
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A) := by
    rw [← cancel_mono (cIso.hom.hom.app U)]
    have hIso : cIso.inv.hom.app U ≫ cIso.hom.hom.app U = 𝟙 _ := by
      exact congr_app (congrArg (fun k => k.hom) cIso.inv_hom_id) U
    rw [Category.assoc, hIso, Category.comp_id]
    exact hConst.symm
  have hConstPoint := ConcreteCategory.congr_hom hConstInv
    (relationCoefficient S hS A C eA eC j k r)
  change cIso.inv.hom.app U
      (constantSectionMap Z A (⊤_ SmallEtaleSite Z)
        (relationCoefficient S hS A C eA eC j k r)) =
    smallEtalePullbackLocalSectionsMap hZ
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A)
        (constantSectionMap Y A (Z.asOverProp Y hZ)
          (relationCoefficient S hS A C eA eC j k r)) at hConstPoint
  change ((smallEtalePullback f).map Q.f).hom.app U
      (((smallEtalePullback f).map L.inv).hom.app U
        (cIso.inv.hom.app U
          (constantSectionMap Z A (⊤_ SmallEtaleSite Z)
            (relationCoefficient S hS A C eA eC j k r)))) = _
  rw [hConstPoint]
  have hNatL := ConcreteCategory.congr_hom
    (smallEtalePullbackLocalSectionsMap_naturality hZ L.inv)
    (constantSectionMap Y A (Z.asOverProp Y hZ)
      (relationCoefficient S hS A C eA eC j k r))
  simp only [ConcreteCategory.comp_apply] at hNatL
  rw [hNatL]
  have hNatF := ConcreteCategory.congr_hom
    (smallEtalePullbackLocalSectionsMap_naturality hZ Q.f)
    (L.inv.hom.app V
      (constantSectionMap Y A (Z.asOverProp Y hZ)
        (relationCoefficient S hS A C eA eC j k r)))
  simp only [ConcreteCategory.comp_apply] at hNatF
  change ((smallEtalePullback f).map Q.f).hom.app U
      (smallEtalePullbackLocalSectionsMap hZ Q.X₁
        (L.inv.hom.app V
          (constantSectionMap Y A (Z.asOverProp Y hZ)
            (relationCoefficient S hS A C eA eC j k r)))) = _
  rw [hNatF]
  rw [relationCoefficient_spec]
  dsimp [middleLiftDefectLeftSection]
  let t : identityEtaleObject Y ⟶ (⊤_ SmallEtaleSite Y) :=
    terminalIsTerminal.from (identityEtaleObject Y)
  let v : Z.asOverProp Y hZ ⟶ identityEtaleObject Y :=
    ((relationCover S hS A C eA eC j).f k).asOverProp Y
  let p := middleLiftDefectPreimage S hS C eC j r
  have hCover := ConcreteCategory.congr_hom (L.inv.hom.naturality v.op)
    (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map t.op
      (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p))
  have hIdentity := ConcreteCategory.congr_hom (L.inv.hom.naturality t.op)
    (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p)
  simp only [ConcreteCategory.comp_apply] at hCover hIdentity
  have hCancel : L.inv.hom.app (op (⊤_ SmallEtaleSite Y))
      (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p) = p := by
    have h := congr_app (congrArg (fun k => k.hom) L.hom_inv_id)
      (op (⊤_ SmallEtaleSite Y))
    have hp := ConcreteCategory.congr_hom h p
    change L.inv.hom.app (op (⊤_ SmallEtaleSite Y))
      (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p) = p at hp
    exact hp
  have hRestrict : L.inv.hom.app V
      (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map v.op
        (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map t.op
          (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p))) =
      Q.X₁.obj.map v.op (Q.X₁.obj.map t.op p) := by
    rw [hCover]
    exact congrArg (Q.X₁.obj.map v.op)
      (hIdentity.trans (congrArg (Q.X₁.obj.map t.op) hCancel))
  have hFv := ConcreteCategory.congr_hom (Q.f.hom.naturality v.op)
    (Q.X₁.obj.map t.op p)
  have hFt := ConcreteCategory.congr_hom (Q.f.hom.naturality t.op) p
  simp only [ConcreteCategory.comp_apply] at hFv hFt
  have hMiddle : Q.f.hom.app V
      (L.inv.hom.app V
        (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map v.op
          (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj A).obj.map t.op
            (L.hom.hom.app (op (⊤_ SmallEtaleSite Y)) p)))) =
      Q.X₂.obj.map v.op (Q.X₂.obj.map t.op
        (middleLiftDefect S hS C eC j r)) := by
    rw [hRestrict, hFv]
    exact congrArg (Q.X₂.obj.map v.op)
      (hFt.trans (congrArg (Q.X₂.obj.map t.op)
        (middleLiftDefectPreimage_spec S hS C eC j r)))
  have hMiddleMap := congrArg (smallEtalePullbackLocalSectionsMap hZ Q.X₂) hMiddle
  dsimp only [V, v, t, p, Y, Z] at hMiddleMap
  calc
    _ = smallEtalePullbackLocalSectionsMap hZ Q.X₂
        (Q.X₂.obj.map v.op (Q.X₂.obj.map t.op
          (middleLiftDefect S hS C eC j r))) := by
      convert hMiddleMap using 1
      all_goals rfl
    _ = _ := by
      rfl

@[reducible] private def relationPointCover (j : (middleLiftCover S hS C eC).I₀) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale)
        ((middleLiftCover S hS C eC).X j) :=
  Scheme.Cover.ulift (relationCover S hS A C eA eC j)

@[reducible] private def relationPointCoverOver
    (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    (relationPointCover S hS A C eA eC j).Over
      ((middleLiftCover S hS C eC).X j) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  refine { over := ?_, isOver_map := ?_ }
  · intro y
    exact inferInstanceAs (((relationCover S hS A C eA eC j).X
      ((relationCover S hS A C eA eC j).idx y)).Over _)
  · intro y
    exact inferInstanceAs (((relationCover S hS A C eA eC j).f
      ((relationCover S hS A C eA eC j).idx y)).IsOver _)

private abbrev relationPointIndex
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :=
  (relationCover S hS A C eA eC j).idx y

private abbrev relationPointScheme
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :=
  (relationCover S hS A C eA eC j).X
    (relationPointIndex S hS A C eA eC j y)

private def relationPoint (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointScheme S hS A C eA eC j y :=
  ((relationCover S hS A C eA eC j).covers y).choose

private def relationPointLeftSectionHom
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    A ⟶ (relationPulledSequence S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
        (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact constantSectionMap _ A (⊤_ SmallEtaleSite _) ≫
    ((relationLeftIso S hS A C eA eC j (relationPointIndex S hS A C eA eC j y)).inv ≫
      (relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).f).hom.app _

private def relationPointParameter
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    ToType A × ToType C →
      ToType ((relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
          (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact fun ac => relationPointLeftSectionHom S hS A C eA eC j y ac.1 +
    relationPulledLift S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) ac.2

set_option maxHeartbeats 800000 in

private def relationPointMiddleSubgroup
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    AddSubgroup (ToType ((relationPulledSequence S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
        (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))))) where
  carrier := Set.range (relationPointParameter S hS A C eA eC j y)
  zero_mem' := by
    let a₀ := relationCoefficient S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
    refine ⟨(-a₀, 0), ?_⟩
    have h₀ := relationCoefficient_mapsToDefect S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
    change relationPointLeftSectionHom S hS A C eA eC j y (-a₀) +
      relationPulledLift S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) 0 = 0
    change relationPointLeftSectionHom S hS A C eA eC j y a₀ =
      relationPulledLift S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) 0 at h₀
    rw [map_neg, h₀, neg_add_cancel]
  add_mem' := by
    rintro x z ⟨⟨a, c⟩, rfl⟩ ⟨⟨b, d⟩, rfl⟩
    let δ := relationCoefficient S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inr (.inl (c, d)))
    refine ⟨(a + b + δ, c + d), ?_⟩
    have hδ := relationCoefficient_mapsToDefect S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inr (.inl (c, d)))
    change relationPointLeftSectionHom S hS A C eA eC j y (a + b + δ) +
        relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) (c + d) =
      (relationPointLeftSectionHom S hS A C eA eC j y a +
        relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) c) +
      (relationPointLeftSectionHom S hS A C eA eC j y b +
        relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) d)
    change relationPointLeftSectionHom S hS A C eA eC j y δ = _ at hδ
    rw [relationDefect_add] at hδ
    rw [map_add, map_add, hδ]
    abel
  neg_mem' := by
    rintro x ⟨⟨a, c⟩, rfl⟩
    let ε := relationCoefficient S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inr (.inr c))
    refine ⟨(-a + ε, -c), ?_⟩
    have hε := relationCoefficient_mapsToDefect S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) (.inr (.inr c))
    change relationPointLeftSectionHom S hS A C eA eC j y (-a + ε) +
        relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) (-c) =
      -(relationPointLeftSectionHom S hS A C eA eC j y a +
        relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) c)
    change relationPointLeftSectionHom S hS A C eA eC j y ε = _ at hε
    rw [relationDefect_neg] at hε
    rw [map_add, map_neg, hε]
    abel

@[reducible] private def relationPointMiddleCoefficient
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) : Ab.{u + 1} :=
  AddCommGrpCat.of (relationPointMiddleSubgroup S hS A C eA eC j y)

private instance relationPointMiddleCoefficient_finite
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Finite (ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) := by
  let f : ToType A × ToType C →
      ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    fun ac => ⟨relationPointParameter S hS A C eA eC j y ac, ⟨ac, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z, ⟨ac, rfl⟩⟩
  exact ⟨ac, rfl⟩

omit [Finite (ToType A)] in
private lemma relationPointLeftSectionHom_mem
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) (a : ToType A) :
    relationPointLeftSectionHom S hS A C eA eC j y a ∈
      relationPointMiddleSubgroup S hS A C eA eC j y := by
  let a₀ := relationCoefficient S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
  refine ⟨(a - a₀, 0), ?_⟩
  have h₀ := relationCoefficient_mapsToDefect S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
  change relationPointLeftSectionHom S hS A C eA eC j y (a - a₀) +
      relationPulledLift S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) 0 =
    relationPointLeftSectionHom S hS A C eA eC j y a
  change relationPointLeftSectionHom S hS A C eA eC j y a₀ =
    relationPulledLift S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) 0 at h₀
  rw [map_sub, ← h₀]
  abel

private def relationPointMiddleInclusion
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    A ⟶ AddCommGrpCat.of (relationPointMiddleSubgroup S hS A C eA eC j y) := by
  refine AddCommGrpCat.ofHom ?_
  refine
    { toFun := fun a => ⟨relationPointLeftSectionHom S hS A C eA eC j y a,
          relationPointLeftSectionHom_mem S hS A C eA eC j y a⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

private def relationPointRightSectionHom
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    (relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
        (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))) ⟶
      ((constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}).obj C).obj.obj
          (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))) := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  exact ((relationPulledSequence S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)).g ≫
      (relationRightIso S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).hom).hom.app _

omit [Finite (ToType A)] in
private lemma relationPulledLift_spec
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    relationPointRightSectionHom S hS A C eA eC j y
        (relationPulledLift S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y) c) =
      constantSectionMap (relationPointScheme S hS A C eA eC j y) C
        (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)) c := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  let k := relationPointIndex S hS A C eA eC j y
  let Y := (middleLiftCover S hS C eC).X j
  let Z := (relationCover S hS A C eA eC j).X k
  let f := Z ↘ Y
  let hZ := relationCoverEtale S hS A C eA eC j k
  let Q := middleLiftPulledSequence S hS C eC j
  let R := relationPulledSequence S hS A C eA eC j k
  let G := Q.g ≫ (middleLiftRightIso S hS C eC j).hom
  let cIso := (smallEtalePullbackConstantIso f).app C
  let U := op (⊤_ SmallEtaleSite Z)
  let V := op (Z.asOverProp Y hZ)
  let t : identityEtaleObject Y ⟶ (⊤_ SmallEtaleSite Y) :=
    terminalIsTerminal.from (identityEtaleObject Y)
  let v : Z.asOverProp Y hZ ⟶ identityEtaleObject Y :=
    ((relationCover S hS A C eA eC j).f k).asOverProp Y
  let s := middleLiftPulledSection S hS C eC j c
  have hMap : R.g ≫ (relationRightIso S hS A C eA eC j k).hom =
      (smallEtalePullback f).map G ≫ cIso.hom := by
    dsimp [R, relationPulledSequence, relationRightIso, G, cIso, f]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rfl
  change (R.g ≫ (relationRightIso S hS A C eA eC j k).hom).hom.app U
      (relationPulledLift S hS A C eA eC j k c) =
    constantSectionMap Z C (⊤_ SmallEtaleSite Z) c
  rw [hMap]
  change cIso.hom.hom.app U
      (((smallEtalePullback f).map G).hom.app U
        (smallEtalePullbackLocalSectionsMap hZ Q.X₂
          (Q.X₂.obj.map v.op (Q.X₂.obj.map t.op s)))) = _
  have hnat := ConcreteCategory.congr_hom
    (smallEtalePullbackLocalSectionsMap_naturality
      hZ G) (Q.X₂.obj.map v.op (Q.X₂.obj.map t.op s))
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat]
  have hGv := ConcreteCategory.congr_hom (G.hom.naturality v.op)
    (Q.X₂.obj.map t.op s)
  have hGt := ConcreteCategory.congr_hom (G.hom.naturality t.op) s
  simp only [ConcreteCategory.comp_apply] at hGv hGt
  have hTop : G.hom.app (op (⊤_ SmallEtaleSite Y)) s =
      constantSectionMap Y C (⊤_ SmallEtaleSite Y) c := by
    exact middleLiftPulledSection_spec S hS C eC j c
  have hConstT' := (toSheafify (smallEtaleSiteTopology Y)
    ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj C)).naturality t.op
  change (𝟙 C) ≫ constantSectionMap Y C (identityEtaleObject Y) =
    constantSectionMap Y C (⊤_ SmallEtaleSite Y) ≫
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map t.op at hConstT'
  rw [Category.id_comp] at hConstT'
  have hConstT := ConcreteCategory.congr_hom hConstT' c
  have hConstV' := (toSheafify (smallEtaleSiteTopology Y)
    ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj C)).naturality v.op
  change (𝟙 C) ≫ constantSectionMap Y C (Z.asOverProp Y hZ) =
    constantSectionMap Y C (identityEtaleObject Y) ≫
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op at hConstV'
  rw [Category.id_comp] at hConstV'
  have hConstV := ConcreteCategory.congr_hom hConstV' c
  have hRightRestrict : G.hom.app V
      (Q.X₂.obj.map v.op (Q.X₂.obj.map t.op s)) =
        constantSectionMap Y C (Z.asOverProp Y hZ) c := by
    calc
      _ = ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op
          (G.hom.app (op (identityEtaleObject Y)) (Q.X₂.obj.map t.op s)) := hGv
      _ = ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op
          (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map t.op
            (G.hom.app (op (⊤_ SmallEtaleSite Y)) s)) := congrArg _ hGt
      _ = ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op
          (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map t.op
            (constantSectionMap Y C (⊤_ SmallEtaleSite Y) c)) :=
        congrArg (fun z =>
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op
            (((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map t.op z)) hTop
      _ = ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C).obj.map v.op
          (constantSectionMap Y C (identityEtaleObject Y) c) := congrArg _ hConstT.symm
      _ = constantSectionMap Y C (Z.asOverProp Y hZ) c := hConstV.symm
  have hRightMap := congrArg (fun z => cIso.hom.hom.app U
    (smallEtalePullbackLocalSectionsMap hZ
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C) z)) hRightRestrict
  dsimp only [V, Y, Z] at hRightMap
  calc
    _ = cIso.hom.hom.app U
        (smallEtalePullbackLocalSectionsMap hZ
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj C)
            (constantSectionMap Y C (Z.asOverProp Y hZ) c)) := by
      exact hRightMap
    _ = _ := ConcreteCategory.congr_hom
      (smallEtalePullbackLocalSectionsMap_constant hZ C) c

omit [Finite (ToType A)] in
private lemma relationPointParameter_right
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀)
    (a : ToType A) (c : ToType C) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    relationPointRightSectionHom S hS A C eA eC j y
        (relationPointParameter S hS A C eA eC j y (a, c)) =
      constantSectionMap (relationPointScheme S hS A C eA eC j y) C
        (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)) c := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  dsimp [relationPointParameter]
  rw [map_add]
  let T := relationPulledSequence S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)
  let U := op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
  have hzfg : T.f.hom.app U ≫ T.g.hom.app U = 0 := by
    have hz := congr_app (congrArg (fun k => k.hom) T.zero) U
    change T.f.hom.app U ≫ T.g.hom.app U = 0 at hz
    exact hz
  have hz : relationPointLeftSectionHom S hS A C eA eC j y ≫
      relationPointRightSectionHom S hS A C eA eC j y = 0 := by
    dsimp [relationPointLeftSectionHom, relationPointRightSectionHom]
    let l := constantSectionMap (relationPointScheme S hS A C eA eC j y) A
        (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)) ≫
      (relationLeftIso S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).inv.hom.app U
    let q := (relationRightIso S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).hom.hom.app U
    have hz' := congrArg (fun z => l ≫ z ≫ q) hzfg
    simpa only [l, q, Category.assoc, zero_comp, comp_zero] using hz'
  have hza := ConcreteCategory.congr_hom hz a
  simp only [ConcreteCategory.comp_apply] at hza
  change relationPointRightSectionHom S hS A C eA eC j y
      (relationPointLeftSectionHom S hS A C eA eC j y a) = 0 at hza
  rw [hza, zero_add]
  exact relationPulledLift_spec S hS A C eA eC j y c

private def relationPointMiddleProjectionValue
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀)
    (b : ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) : ToType C :=
  (Classical.choose b.property).2

omit [Finite (ToType A)] in
private lemma relationPointMiddleProjectionValue_spec
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀)
    (b : ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationCoverOver S hS A C eA eC j
    constantSectionMap (relationPointScheme S hS A C eA eC j y) C
        (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y b) =
      relationPointRightSectionHom S hS A C eA eC j y b.1 := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationCoverOver S hS A C eA eC j
  rcases hAc : Classical.choose b.property with ⟨a, c⟩
  have hb : relationPointParameter S hS A C eA eC j y (a, c) = b.1 := by
    simpa only [hAc] using Classical.choose_spec b.property
  change constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (Classical.choose b.property).2 = _
  rw [hAc]
  calc
    _ = relationPointRightSectionHom S hS A C eA eC j y
        (relationPointParameter S hS A C eA eC j y (a, c)) :=
      (relationPointParameter_right S hS A C eA eC j y a c).symm
    _ = relationPointRightSectionHom S hS A C eA eC j y b.1 :=
      congrArg (relationPointRightSectionHom S hS A C eA eC j y) hb

private def relationPointMiddleProjection
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleCoefficient S hS A C eA eC j y ⟶ C :=
  AddCommGrpCat.ofHom
    { toFun := relationPointMiddleProjectionValue S hS A C eA eC j y
      map_zero' := by
        apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
          (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
            (relationPoint S hS A C eA eC j y)) C
        rw [relationPointMiddleProjectionValue_spec]
        rw [show ((0 : ToType (relationPointMiddleCoefficient
          S hS A C eA eC j y)) :
            ToType ((relationPulledSequence S hS A C eA eC j
              (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
                (op (⊤_ SmallEtaleSite
                  (relationPointScheme S hS A C eA eC j y))))) = 0 from rfl,
          map_zero, map_zero]
      map_add' := by
        intro b₁ b₂
        apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
          (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
            (relationPoint S hS A C eA eC j y)) C
        calc
          _ = relationPointRightSectionHom S hS A C eA eC j y (b₁ + b₂) :=
            relationPointMiddleProjectionValue_spec S hS A C eA eC j y (b₁ + b₂)
          _ = relationPointRightSectionHom S hS A C eA eC j y b₁ +
              relationPointRightSectionHom S hS A C eA eC j y b₂ := map_add _ _ _
          _ = constantSectionMap (relationPointScheme S hS A C eA eC j y) C
                (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
                  (relationPointMiddleProjectionValue S hS A C eA eC j y b₁) +
              constantSectionMap (relationPointScheme S hS A C eA eC j y) C
                (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
                  (relationPointMiddleProjectionValue S hS A C eA eC j y b₂) :=
            congrArg₂ (fun x z => x + z)
              (relationPointMiddleProjectionValue_spec S hS A C eA eC j y b₁).symm
              (relationPointMiddleProjectionValue_spec S hS A C eA eC j y b₂).symm
          _ = _ := (map_add _ _ _).symm }

omit [Finite (ToType A)] in
private lemma relationPointMiddleProjection_parameter
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀)
    (a : ToType A) (c : ToType C)
    (hmem : relationPointParameter S hS A C eA eC j y (a, c) ∈
      relationPointMiddleSubgroup S hS A C eA eC j y) :
    relationPointMiddleProjection S hS A C eA eC j y
        ⟨relationPointParameter S hS A C eA eC j y (a, c), hmem⟩ = c := by
  apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
    (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
      (relationPoint S hS A C eA eC j y)) C
  change constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y
          (⟨relationPointParameter S hS A C eA eC j y (a, c), hmem⟩ :
            ToType (relationPointMiddleCoefficient S hS A C eA eC j y))) = _
  calc
    _ = relationPointRightSectionHom S hS A C eA eC j y
        (relationPointParameter S hS A C eA eC j y (a, c)) := by
      simpa only using relationPointMiddleProjectionValue_spec
        S hS A C eA eC j y
          (⟨relationPointParameter S hS A C eA eC j y (a, c), hmem⟩ :
            ToType (relationPointMiddleCoefficient S hS A C eA eC j y))
    _ = _ := relationPointParameter_right S hS A C eA eC j y a c

omit [Finite (ToType A)] in
private lemma relationPointMiddleInclusion_injective
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Function.Injective (relationPointMiddleInclusion S hS A C eA eC j y) := by
  intro a b hab
  have hval := congrArg Subtype.val hab
  dsimp [relationPointMiddleInclusion, relationPointLeftSectionHom] at hval
  let T := relationPulledSequence S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)
  have hT : T.ShortExact := by
    dsimp [T, relationPulledSequence, middleLiftPulledSequence]
    exact smallEtalePullback_map_shortExact _
      (smallEtalePullback_map_shortExact _ hS)
  haveI : Mono T.f := hT.mono_f
  haveI : Mono T.f.hom :=
    (sheafToPresheaf _ _).map_mono T.f
  haveI : Mono (T.f.hom.app (op (⊤_ SmallEtaleSite _))) := by infer_instance
  have hf : Function.Injective (T.f.hom.app (op (⊤_ SmallEtaleSite _))) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hi : Function.Injective
      ((relationLeftIso S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).inv.hom.app
          (op (⊤_ SmallEtaleSite _))) := by
    exact (ConcreteCategory.bijective_of_isIso _).injective
  apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
    (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
      (relationPoint S hS A C eA eC j y)) A
  apply hi
  apply hf
  exact hval

omit [Finite (ToType A)] in
private lemma relationPointMiddleProjection_surjective
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Function.Surjective (relationPointMiddleProjection S hS A C eA eC j y) := by
  intro c
  let b : ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    ⟨relationPointParameter S hS A C eA eC j y (0, c), ⟨(0, c), rfl⟩⟩
  exact ⟨b, relationPointMiddleProjection_parameter S hS A C eA eC j y 0 c _⟩

omit [Finite (ToType A)] in
private lemma relationPointMiddleProjection_inclusion
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleInclusion S hS A C eA eC j y ≫
        relationPointMiddleProjection S hS A C eA eC j y = 0 := by
  apply ConcreteCategory.hom_ext
  intro a
  apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
    (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
      (relationPoint S hS A C eA eC j y)) C
  change constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y
          (relationPointMiddleInclusion S hS A C eA eC j y a)) =
    constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)) 0
  rw [map_zero, relationPointMiddleProjectionValue_spec]
  change relationPointRightSectionHom S hS A C eA eC j y
      (relationPointLeftSectionHom S hS A C eA eC j y a) = 0
  let T := relationPulledSequence S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)
  let U := op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
  have hz := congr_app (congrArg (fun k => k.hom) T.zero) U
  change T.f.hom.app U ≫ T.g.hom.app U = 0 at hz
  have hp := ConcreteCategory.congr_hom hz
    ((relationLeftIso S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).inv.hom.app U
        (constantSectionMap _ A (⊤_ SmallEtaleSite _) a))
  simp only [ConcreteCategory.comp_apply] at hp
  change T.g.hom.app U
      (T.f.hom.app U
        ((relationLeftIso S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).inv.hom.app U
            (constantSectionMap _ A (⊤_ SmallEtaleSite _) a))) = 0 at hp
  change (relationRightIso S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).hom.hom.app U
        (T.g.hom.app U
          (T.f.hom.app U
            ((relationLeftIso S hS A C eA eC j
              (relationPointIndex S hS A C eA eC j y)).inv.hom.app U
                (constantSectionMap _ A (⊤_ SmallEtaleSite _) a)))) = 0
  rw [hp, map_zero]

@[reducible] private def relationPointCoefficientSequence
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    ShortComplex Ab.{u + 1} :=
  ShortComplex.mk
    (relationPointMiddleInclusion S hS A C eA eC j y)
    (relationPointMiddleProjection S hS A C eA eC j y)
    (relationPointMiddleProjection_inclusion S hS A C eA eC j y)

set_option maxHeartbeats 800000 in
omit [Finite (ToType A)] in
private lemma relationPointCoefficientSequence_shortExact
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    (relationPointCoefficientSequence S hS A C eA eC j y).ShortExact := by
  have hinj := relationPointMiddleInclusion_injective S hS A C eA eC j y
  have hsurj := relationPointMiddleProjection_surjective S hS A C eA eC j y
  haveI : Mono (relationPointCoefficientSequence S hS A C eA eC j y).f :=
    ConcreteCategory.mono_of_injective _ hinj
  haveI : Epi (relationPointCoefficientSequence S hS A C eA eC j y).g :=
    ConcreteCategory.epi_of_surjective _ hsurj
  refine ShortComplex.ShortExact.mk' ?_ (by infer_instance) (by infer_instance)
  rw [ShortComplex.ab_exact_iff]
  intro b hb
  obtain ⟨⟨a, c⟩, hac⟩ := b.property
  have hc : c = 0 := by
    have hp : relationPointMiddleProjection S hS A C eA eC j y b = c := by
      apply constantSectionMap_injective (relationPointScheme S hS A C eA eC j y)
        (smallEtaleTerminalPoint (relationPointScheme S hS A C eA eC j y)
          (relationPoint S hS A C eA eC j y)) C
      calc
        _ = relationPointRightSectionHom S hS A C eA eC j y b :=
          relationPointMiddleProjectionValue_spec S hS A C eA eC j y b
        _ = relationPointRightSectionHom S hS A C eA eC j y
            (relationPointParameter S hS A C eA eC j y (a, c)) :=
          congrArg (relationPointRightSectionHom S hS A C eA eC j y) hac.symm
        _ = _ := relationPointParameter_right S hS A C eA eC j y a c
    have hb' : relationPointMiddleProjection S hS A C eA eC j y b = 0 := by
      change relationPointMiddleProjection S hS A C eA eC j y b = 0 at hb
      exact hb
    exact hp.symm.trans hb'
  subst c
  let a₀ := relationCoefficient S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
  refine ⟨a + a₀, ?_⟩
  apply Subtype.ext
  have h₀ := relationCoefficient_mapsToDefect S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y) (.inl ⟨⟩)
  change relationPointLeftSectionHom S hS A C eA eC j y a₀ =
    relationPulledLift S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y) 0 at h₀
  change relationPointLeftSectionHom S hS A C eA eC j y (a + a₀) = b.1
  rw [map_add, ← hac]
  change relationPointLeftSectionHom S hS A C eA eC j y a +
      relationPointLeftSectionHom S hS A C eA eC j y a₀ =
    relationPointLeftSectionHom S hS A C eA eC j y a +
      relationPulledLift S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) 0
  rw [h₀]

private def relationPointMiddleSectionHom
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleCoefficient S hS A C eA eC j y ⟶
      (relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).X₂.obj.obj
          (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))) :=
  AddCommGrpCat.ofHom
    (relationPointMiddleSubgroup S hS A C eA eC j y).subtype

omit [Finite (ToType A)] in
private lemma relationPointMiddleSectionHom_inclusion
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleInclusion S hS A C eA eC j y ≫
        relationPointMiddleSectionHom S hS A C eA eC j y =
      constantSectionMap _ A (⊤_ SmallEtaleSite _) ≫
        ((relationLeftIso S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).inv ≫
            (relationPulledSequence S hS A C eA eC j
              (relationPointIndex S hS A C eA eC j y)).f).hom.app _ := by
  rfl

omit [Finite (ToType A)] in
private lemma relationPointMiddleSectionHom_projection
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleSectionHom S hS A C eA eC j y ≫
        (relationPulledSequence S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).g.hom.app _ =
      relationPointMiddleProjection S hS A C eA eC j y ≫
        constantSectionMap _ C (⊤_ SmallEtaleSite _) ≫
          (relationRightIso S hS A C eA eC j
            (relationPointIndex S hS A C eA eC j y)).inv.hom.app _ := by
  apply ConcreteCategory.hom_ext
  intro b
  apply (ConcreteCategory.bijective_of_isIso
    ((relationRightIso S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).hom.hom.app _)).injective
  let T := relationPulledSequence S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)
  let R := relationRightIso S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)
  let U := op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
  change R.hom.hom.app U (T.g.hom.app U b.1) =
    R.hom.hom.app U
      (R.inv.hom.app U
        (constantSectionMap (relationPointScheme S hS A C eA eC j y) C
          (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
            (relationPointMiddleProjectionValue S hS A C eA eC j y b)))
  have hCancel := congr_app (congrArg (fun k => k.hom) R.inv_hom_id) U
  have hCancelPoint := ConcreteCategory.congr_hom hCancel
    (constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y b))
  change R.hom.hom.app U
      (R.inv.hom.app U
        (constantSectionMap (relationPointScheme S hS A C eA eC j y) C
          (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
            (relationPointMiddleProjectionValue S hS A C eA eC j y b))) =
    constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y b) at hCancelPoint
  rw [hCancelPoint]
  change relationPointRightSectionHom S hS A C eA eC j y b.1 =
    constantSectionMap (relationPointScheme S hS A C eA eC j y) C
      (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y))
        (relationPointMiddleProjectionValue S hS A C eA eC j y b)
  exact (relationPointMiddleProjectionValue_spec S hS A C eA eC j y b).symm

private def relationPointMiddleSheafMap
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}).obj
          (relationPointMiddleCoefficient S hS A C eA eC j y) ⟶
      (relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).X₂ :=
  ((constantSheafAdj
    (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
      Ab.{u + 1} terminalIsTerminal).homEquiv _ _).symm
        (relationPointMiddleSectionHom S hS A C eA eC j y)

omit [Finite (ToType A)] in
private lemma relationPointMiddleSheafMap_inclusion
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}).map
          (relationPointMiddleInclusion S hS A C eA eC j y) ≫
        relationPointMiddleSheafMap S hS A C eA eC j y =
      (relationLeftIso S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y)).inv ≫
          (relationPulledSequence S hS A C eA eC j
            (relationPointIndex S hS A C eA eC j y)).f := by
  let adj := constantSheafAdj
    (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
      Ab.{u + 1} terminalIsTerminal
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change relationPointMiddleInclusion S hS A C eA eC j y ≫
      (adj.homEquiv _ _)
        ((adj.homEquiv _ _).symm
          (relationPointMiddleSectionHom S hS A C eA eC j y)) = _
  rw [Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit]
  exact relationPointMiddleSectionHom_inclusion S hS A C eA eC j y

omit [Finite (ToType A)] in
private lemma relationPointMiddleSheafMap_projection
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    relationPointMiddleSheafMap S hS A C eA eC j y ≫
        (relationPulledSequence S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).g =
      (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}).map
          (relationPointMiddleProjection S hS A C eA eC j y) ≫
        (relationRightIso S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).inv := by
  let adj := constantSheafAdj
    (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
      Ab.{u + 1} terminalIsTerminal
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (adj.homEquiv _ _)
      ((adj.homEquiv _ _).symm
        (relationPointMiddleSectionHom S hS A C eA eC j y)) ≫
      ((sheafSections
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
          Ab.{u + 1}).obj
            (op (⊤_ SmallEtaleSite (relationPointScheme S hS A C eA eC j y)))).map
        (relationPulledSequence S hS A C eA eC j
          (relationPointIndex S hS A C eA eC j y)).g = _
  rw [Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_left]
  rw [Adjunction.homEquiv_unit]
  exact relationPointMiddleSectionHom_projection S hS A C eA eC j y

private def relationPointComparisonHom
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    (relationPointCoefficientSequence S hS A C eA eC j y).map
        (constantSheaf
          (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}) ⟶
      relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) where
  τ₁ := (relationLeftIso S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)).inv
  τ₂ := relationPointMiddleSheafMap S hS A C eA eC j y
  τ₃ := (relationRightIso S hS A C eA eC j
    (relationPointIndex S hS A C eA eC j y)).inv
  comm₁₂ := (relationPointMiddleSheafMap_inclusion S hS A C eA eC j y).symm
  comm₂₃ := relationPointMiddleSheafMap_projection S hS A C eA eC j y

private noncomputable def relationPointComparisonIso
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    (relationPointCoefficientSequence S hS A C eA eC j y).map
        (constantSheaf
          (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y)) Ab.{u + 1}) ≅
      relationPulledSequence S hS A C eA eC j
        (relationPointIndex S hS A C eA eC j y) := by
  letI : PreservesFiniteLimits
      (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
          Ab.{u + 1}) := by
    dsimp only [constantSheaf]
    exact comp_preservesFiniteLimits _ _
  letI : PreservesFiniteColimits
      (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
          Ab.{u + 1}) := by
    dsimp only [constantSheaf]
    exact comp_preservesFiniteColimits _ _
  let φ := relationPointComparisonHom S hS A C eA eC j y
  have hCoeff := relationPointCoefficientSequence_shortExact S hS A C eA eC j y
  have hConst : ((relationPointCoefficientSequence S hS A C eA eC j y).map
      (constantSheaf
        (smallEtaleSiteTopology (relationPointScheme S hS A C eA eC j y))
          Ab.{u + 1})).ShortExact :=
    hCoeff.map_of_exact _
  have hTarget : (relationPulledSequence S hS A C eA eC j
      (relationPointIndex S hS A C eA eC j y)).ShortExact := by
    dsimp [relationPulledSequence, middleLiftPulledSequence]
    exact smallEtalePullback_map_shortExact _
      (smallEtalePullback_map_shortExact _ hS)
  haveI : IsIso φ.τ₁ := by dsimp [φ, relationPointComparisonHom]; infer_instance
  haveI : IsIso φ.τ₃ := by dsimp [φ, relationPointComparisonHom]; infer_instance
  haveI : IsIso φ.τ₂ :=
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hConst hTarget
  haveI : IsIso φ := ShortComplex.isIso_of_isIso φ
  exact asIso φ

omit A eA [Finite (ToType A)] in
private lemma middleLiftCover_map_eq_over
    (j : (middleLiftCover S hS C eC).I₀) :
    letI := middleLiftCoverOver S hS C eC
    (middleLiftCover S hS C eC).f j =
      (middleLiftCover S hS C eC).X j ↘ X := by
  letI := middleLiftCoverOver S hS C eC
  simpa using comp_over ((middleLiftCover S hS C eC).f j) X

omit [Finite (ToType A)] in
private lemma relationPointCover_map_eq_over
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    letI := middleLiftCoverOver S hS C eC
    letI := relationPointCoverOver S hS A C eA eC j
    (relationPointCover S hS A C eA eC j).f y =
      (relationPointCover S hS A C eA eC j).X y ↘
        (middleLiftCover S hS C eC).X j := by
  letI := middleLiftCoverOver S hS C eC
  letI := relationPointCoverOver S hS A C eA eC j
  simpa using comp_over ((relationPointCover S hS A C eA eC j).f y)
    ((middleLiftCover S hS C eC).X j)

@[reducible] private def finiteConstantLocalCover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X :=
  (middleLiftCover S hS C eC).bind
    (relationPointCover S hS A C eA eC)

@[reducible] private def finiteConstantLocalCoverOver :
    (finiteConstantLocalCover S hS A C eA eC).Over X := by
  letI (jy : (finiteConstantLocalCover S hS A C eA eC).I₀) :
      ((finiteConstantLocalCover S hS A C eA eC).X jy).Over X :=
    ⟨(finiteConstantLocalCover S hS A C eA eC).f jy⟩
  exact { isOver_map := fun _ => { comp_over := rfl } }

private def finiteConstantShortExactLocal :
    FiniteConstantShortExactMiddleData S := by
  letI := finiteConstantLocalCoverOver S hS A C eA eC
  exact {
  cover := finiteConstantLocalCover S hS A C eA eC
  over := finiteConstantLocalCoverOver S hS A C eA eC
  etale jy := by
    letI := finiteConstantLocalCoverOver S hS A C eA eC
    exact (finiteConstantLocalCover S hS A C eA eC).map_prop jy
  coefficient jy := relationPointCoefficientSequence S hS A C eA eC jy.1 jy.2
  coefficient_finite₁ jy := by
    change Finite (ToType A)
    infer_instance
  coefficient_finite₂ jy :=
    relationPointMiddleCoefficient_finite S hS A C eA eC jy.1 jy.2
  coefficient_finite₃ jy := by
    change Finite (ToType C)
    infer_instance
  coefficient_shortExact jy :=
    relationPointCoefficientSequence_shortExact S hS A C eA eC jy.1 jy.2
  comparison jy := by
    letI := middleLiftCoverOver S hS C eC
    letI := relationPointCoverOver S hS A C eA eC jy.1
    change _ ≅ S.map (smallEtalePullback
      ((relationPointCover S hS A C eA eC jy.1).f jy.2 ≫
        (middleLiftCover S hS C eC).f jy.1))
    rw [relationPointCover_map_eq_over S hS A C eA eC,
      middleLiftCover_map_eq_over S hS C eC]
    exact relationPointComparisonIso S hS A C eA eC jy.1 jy.2 ≪≫
      S.mapNatIso (smallEtalePullbackComp
        (((relationPointCover S hS A C eA eC jy.1).X jy.2) ↘
          (middleLiftCover S hS C eC).X jy.1)
        ((middleLiftCover S hS C eC).X jy.1 ↘ X)).symm }

end LocalConstantExtension

section GlobalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact)
  (P₁ : FiniteLocallyConstantPresentation S.X₁)
  (P₃ : FiniteLocallyConstantPresentation S.X₃)

include hS

private def commonPulledSequence (i : (P₁.commonCover P₃).I₀) :
    ShortComplex (SmallEtaleAbelianSheaf ((P₁.commonCover P₃).X i)) :=
  S.map (smallEtalePullback ((P₁.commonCover P₃).f i))

private lemma commonPulledSequence_shortExact
    (i : (P₁.commonCover P₃).I₀) :
    (commonPulledSequence S P₁ P₃ i).ShortExact :=
  smallEtalePullback_map_shortExact _ hS

private def commonLocalData (i : (P₁.commonCover P₃).I₀) :
    FiniteConstantShortExactMiddleData (commonPulledSequence S P₁ P₃ i) := by
  letI := P₁.coefficient_finite i.1
  letI := P₃.coefficient_finite i.2
  exact finiteConstantShortExactLocal
    (commonPulledSequence S P₁ P₃ i)
    (commonPulledSequence_shortExact S hS P₁ P₃ i)
    (P₁.coefficient i.1) (P₃.coefficient i.2)
    (P₁.commonCoverLeftIso P₃ i) (P₁.commonCoverRightIso P₃ i)

@[reducible] private def finiteConstantGlobalCover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X :=
  (P₁.commonCover P₃).bind fun i => (commonLocalData S hS P₁ P₃ i).cover

@[reducible] private def finiteConstantGlobalCoverOver :
    (finiteConstantGlobalCover S hS P₁ P₃).Over X := by
  letI (ij : (finiteConstantGlobalCover S hS P₁ P₃).I₀) :
      ((finiteConstantGlobalCover S hS P₁ P₃).X ij).Over X :=
    ⟨(finiteConstantGlobalCover S hS P₁ P₃).f ij⟩
  exact { isOver_map := fun _ => { comp_over := rfl } }

/-- For a short exact sequence whose outer terms have finite locally constant presentations, an étale covering on which the middle term is finite constant. -/
noncomputable def finiteConstantShortExactMiddleRefinement :
    FiniteConstantShortExactMiddleData S := by
  letI := finiteConstantGlobalCoverOver S hS P₁ P₃
  exact {
  cover := finiteConstantGlobalCover S hS P₁ P₃
  over := finiteConstantGlobalCoverOver S hS P₁ P₃
  etale ij := by
    letI := finiteConstantGlobalCoverOver S hS P₁ P₃
    exact (finiteConstantGlobalCover S hS P₁ P₃).map_prop ij
  coefficient ij := (commonLocalData S hS P₁ P₃ ij.1).coefficient ij.2
  coefficient_finite₁ ij :=
    (commonLocalData S hS P₁ P₃ ij.1).coefficient_finite₁ ij.2
  coefficient_finite₂ ij :=
    (commonLocalData S hS P₁ P₃ ij.1).coefficient_finite₂ ij.2
  coefficient_finite₃ ij :=
    (commonLocalData S hS P₁ P₃ ij.1).coefficient_finite₃ ij.2
  coefficient_shortExact ij :=
    (commonLocalData S hS P₁ P₃ ij.1).coefficient_shortExact ij.2
  comparison ij := by
    change _ ≅ S.map (smallEtalePullback
      ((commonLocalData S hS P₁ P₃ ij.1).cover.f ij.2 ≫
        (P₁.commonCover P₃).f ij.1))
    exact (commonLocalData S hS P₁ P₃ ij.1).comparison ij.2 ≪≫
      S.mapNatIso (smallEtalePullbackComp
        ((commonLocalData S hS P₁ P₃ ij.1).cover.f ij.2)
        ((P₁.commonCover P₃).f ij.1)).symm }

/-- The middle term of a short exact sequence of abelian étale sheaves has a finite locally constant presentation when the outer terms do. -/
noncomputable def finiteConstantShortExactMiddle :
    FiniteLocallyConstantPresentation S.X₂ := by
  let R := finiteConstantShortExactMiddleRefinement S hS P₁ P₃
  letI := R.over
  exact
    { cover := R.cover
      over := R.over
      etale := R.etale
      coefficient := fun j => (R.coefficient j).X₂
      coefficient_finite := fun j => R.coefficient_finite₂ j
      pullbackIso := fun j => (ShortComplex.π₂.mapIso (R.comparison j)).symm }

end GlobalConstantExtension

end FiniteFields.Etale


