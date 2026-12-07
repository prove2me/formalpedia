-- Prove2me | Definitions.hex_e8.hex_bb.Def_WeilConjectures_CurveTrace_ShriekCartesianIdentity
-- name    : WeilConjectures_CurveTrace_ShriekCartesianIdentity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:32.393884+00:00
-- url     : https://prove2.me/theorems/e8bbd5e4-0ca1-5e92-a8d1-8b0ea55553f1
-- title:
--   The base change isomorphisms of extension by zero and restriction for the identity square, in terms of the identity isomorphisms of pullback and pushforward
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $j_!$ is extension by zero along an étale morphism, $j^{\mathrm r}$ restriction, $f^*$, $f_*$ pullback and pushforward.
--
--   - `baseChangeId_hom_left`, `baseChangeId_inv_left`: the underlying morphisms of schemes of the isomorphism between base change along $\mathrm{id}_X$ and the identity functor of the small étale site.
--   - `pushId_hom_app`, `pushId_inv_app`: the sections over an étale $X$-scheme of the isomorphism $(\mathrm{id}_X)_*\cong\mathrm{Id}$ and of its inverse are restriction maps along that isomorphism.
--   - `unit_pullId`: the unit of $((\mathrm{id}_X)^*,(\mathrm{id}_X)_*)$ followed by $(\mathrm{id}_X)_*$ of $(\mathrm{id}_X)^*\cong\mathrm{Id}$ is the inverse of $(\mathrm{id}_X)_*\cong\mathrm{Id}$.
--
--   Let $j\colon U\to X$ be étale and consider the cartesian square formed by $\mathrm{id}_U$, $j$, $j$, $\mathrm{id}_X$.
--
--   - `restrCart_id`: the isomorphism $j^{\mathrm r}(\mathrm{id}_X)_*\cong(\mathrm{id}_U)_*j^{\mathrm r}$ of this square is the composite of the identity isomorphisms of pushforward.
--   - `shriekCart_id`: the base change isomorphism $(\mathrm{id}_X)^*j_!\cong j_!(\mathrm{id}_U)^*$ of this square is the composite of the identity isomorphisms of pullback.
--
--   All declarations are in the namespace `ParallelComponents.Pasting`.
--
--   **Formalization Note.** Schemes are in universe $0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_2c.hex_9c.Def_FiniteFields_Etale_FunctorialityComplement
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_a5.hex_c0.Def_WeilConjectures_CurveTrace_ShriekCartesianPasteComplement
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

section Site

variable {X : Scheme.{0}}

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_hom_left (V : FiniteFields.Etale.SmallEtaleSite X) :
    ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).hom.app V).left = pullback.fst V.hom (𝟙 X) := by
  simp only [FiniteFields.Etale.smallEtaleBaseChangeIdIso, Functor.fullyFaithfulCancelRight_hom_app]
  have h := congrArg (fun φ => φ.left) ((Scheme.Etale.forget X).map_preimage
    ((MorphismProperty.Over.pullbackCompForgetIso (𝟙 X)).hom.app V ≫
          Over.pullbackId.hom.app ((Scheme.Etale.forget X).obj V)))
  refine h.trans ?_
  simp [Over.pullbackId, conjugateIsoEquiv, conjugateEquiv_apply_app, Over.mapPullbackAdj, Over.mapId]
  exact Category.id_comp _

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_inv_left (V : FiniteFields.Etale.SmallEtaleSite X) :
    ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V).left = pullback.lift (𝟙 _) V.hom (by simp) := by
  apply pullback.hom_ext
  · have h : ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V).left ≫ ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).hom.app V).left =
        𝟙 _ := congrArg (fun φ => φ.left) ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv_hom_id_app V)
    rw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_hom_left] at h
    rw [pullback.lift_fst]
    exact h
  · rw [pullback.lift_snd]
    exact MorphismProperty.Over.w ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V)

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.pushId_hom_app (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : (FiniteFields.Etale.SmallEtaleSite X)ᵒᵖ) :
    ((FiniteFields.Etale.smallEtalePushforwardId X).hom.app G).hom.app V =
      G.obj.map ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V.unop).op := rfl

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.pushId_inv_app (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : (FiniteFields.Etale.SmallEtaleSite X)ᵒᵖ) :
    ((FiniteFields.Etale.smallEtalePushforwardId X).inv.app G).hom.app V =
      G.obj.map ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).hom.app V.unop).op := rfl

end Site


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.unit_pullId {X : Scheme.{0}} (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (adj (𝟙 X)).unit.app F ≫ (FiniteFields.Etale.smallEtalePushforward (𝟙 X)).map ((FiniteFields.Etale.smallEtalePullbackId X).hom.app F) =
      (FiniteFields.Etale.smallEtalePushforwardId X).inv.app F := by
  have k := unit_conjugateEquiv Adjunction.id (adj (𝟙 X)) (FiniteFields.Etale.smallEtalePullbackId X).hom F
  have e : conjugateEquiv Adjunction.id (adj (𝟙 X)) (FiniteFields.Etale.smallEtalePullbackId X).hom =
      (FiniteFields.Etale.smallEtalePushforwardId X).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  rw [e] at k
  simpa using k.symm

section Cart

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] (H : IsPullback (𝟙 U) j j (𝟙 X))


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_id (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j (𝟙 X) (𝟙 U) j H).hom.app G =
      (WeilConjectures.Etale.restr j).map ((FiniteFields.Etale.smallEtalePushforwardId X).hom.app G) ≫
        (FiniteFields.Etale.smallEtalePushforwardId U).inv.app ((WeilConjectures.Etale.restr j).obj G) := by
  ext W : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restr_map_app, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_hom_app,
    WeilConjectures.CurveTrace.ParallelComponents.Pasting.pushId_hom_app, WeilConjectures.CurveTrace.ParallelComponents.Pasting.pushId_inv_app]
  change G.obj.map _ = G.obj.map _ ≫ G.obj.map _
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso, NatIso.ofComponents_hom_app, MorphismProperty.Over.isoMk_hom_left,
    WeilConjectures.Etale.etaleMap_map_left]
  erw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_hom_left, WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_inv_left]
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, pullback.lift_snd]
    erw [IsPullback.isoPullback_hom_snd]
    change _ = pullback.fst _ _ ≫ (unop W).hom ≫ j
    rw [← Category.assoc, pullback.condition, Category.comp_id]


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_id (F : FiniteFields.Etale.SmallEtaleAbelianSheaf U) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (𝟙 X) (𝟙 U) j H).hom.app F =
      (FiniteFields.Etale.smallEtalePullbackId X).hom.app ((WeilConjectures.Etale.shriek j).obj F) ≫
        (WeilConjectures.Etale.shriek j).map ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F) := by
  apply (((WeilConjectures.Etale.shriekAdj j).comp (adj (𝟙 X))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply (cancel_mono ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j (𝟙 X) (𝟙 U) j H).hom.app
    ((WeilConjectures.Etale.shriek j).obj ((FiniteFields.Etale.smallEtalePullback (𝟙 U)).obj F)))).1
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc]
  rw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_unit_hom j (𝟙 X) (𝟙 U) j H F, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_id]
  have u1 := WeilConjectures.CurveTrace.ParallelComponents.Pasting.unit_pullId ((WeilConjectures.Etale.shriek j).obj F)
  have u2 := WeilConjectures.CurveTrace.ParallelComponents.Pasting.unit_pullId F
  have n1 := (FiniteFields.Etale.smallEtalePushforwardId X).inv.naturality ((WeilConjectures.Etale.shriek j).map ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F))
  have n2 := (FiniteFields.Etale.smallEtalePushforwardId X).hom.naturality
    ((WeilConjectures.Etale.shriek j).map ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F))
  have n3 := (WeilConjectures.Etale.shriekAdj j).unit.naturality ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F)
  have n4 := (FiniteFields.Etale.smallEtalePushforwardId U).inv.naturality ((WeilConjectures.Etale.shriekAdj j).unit.app ((FiniteFields.Etale.smallEtalePullback (𝟙 U)).obj F))
  have n5 := (FiniteFields.Etale.smallEtalePushforwardId U).inv.naturality ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F)
  have u2' : (adj (𝟙 U)).unit.app F = (FiniteFields.Etale.smallEtalePushforwardId U).inv.app F ≫
      (FiniteFields.Etale.smallEtalePushforward (𝟙 U)).map ((FiniteFields.Etale.smallEtalePullbackId U).inv.app F) := by
    rw [← u2, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have u1r := congrArg (fun z => (WeilConjectures.Etale.restr j).map z) u1
  have n1r := congrArg (fun z => (WeilConjectures.Etale.restr j).map z) n1
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
    CategoryTheory.Functor.map_comp, Category.assoc] at u1r n1r n3 n4 n5 u2' ⊢
  have cc : (WeilConjectures.Etale.restr j).map ((FiniteFields.Etale.smallEtalePushforwardId X).inv.app ((WeilConjectures.Etale.shriek j).obj ((FiniteFields.Etale.smallEtalePullback (𝟙 U)).obj F))) ≫
      (WeilConjectures.Etale.restr j).map ((FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((WeilConjectures.Etale.shriek j).obj ((FiniteFields.Etale.smallEtalePullback (𝟙 U)).obj F))) =
      𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [u2', Category.assoc, reassoc_of% u1r, ← reassoc_of% n1r, reassoc_of% cc, ← reassoc_of% n3, n4,
    reassoc_of% n5]

end Cart

end WeilConjectures.CurveTrace.ParallelComponents.Pasting

end


