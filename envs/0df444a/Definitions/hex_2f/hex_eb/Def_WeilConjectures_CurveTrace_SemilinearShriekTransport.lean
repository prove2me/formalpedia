-- Prove2me | Definitions.hex_2f.hex_eb.Def_WeilConjectures_CurveTrace_SemilinearShriekTransport
-- name    : WeilConjectures_CurveTrace_SemilinearShriekTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:26.365021+00:00
-- url     : https://prove2.me/theorems/2feb15b9-c3d2-52d5-adc1-49f9e0f377ef
-- title:
--   Transport of a semilinear structure on a map $j_!Q\to f_*G$ through a cube of cartesian squares
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $j_!$ is extension by zero along an étale morphism, $j^{\mathrm r}$ restriction, $f^*$, $f_*$ pullback and pushforward. Consider a cartesian square with $j\colon U\to X$ and $a\colon Y\to C$ étale, $f\colon C\to X$, $p\colon Y\to U$, and self-maps $u$ of $X$, $\sigma$ of $U$, $\beta$ of $C$, $\beta'$ of $Y$ such that the four squares $(\sigma,j,j,u)$, $(\beta,f,f,u)$, $(\beta',p,p,\sigma)$, $(\beta',a,a,\beta)$ are cartesian.
--
--   - `cube_site`: an identity between morphisms of iterated fibre products, comparing the base change comparisons `bcTauLeft` of the squares for $f$ and for $p$. This statement does not require $j$ and $a$ to be étale.
--   - `restrCart_cube`: for a sheaf $G$ on $C$, the corresponding identity between natural maps built from the isomorphisms $j^{\mathrm r}f_*\cong p_*a^{\mathrm r}$ and the maps `bcTheta` of the squares for $f$ and $p$.
--   - `semilinear_transport`: let $Q$ be a sheaf on $U$, $K$ on $Y$, $G$ on $C$, and $E\colon j_!Q\to f_*G$ a map whose adjoint factors as $Q\xrightarrow{\rho}p_*K\xrightarrow{p_*\varphi}p_*a^{\mathrm r}G\cong j^{\mathrm r}f_*G$. Let $\psi\colon\sigma^*Q\to Q$, $c\colon\beta'^*K\to K$, $v\colon\beta^*G\to G$ be maps such that $\rho$ intertwines $\psi$ and $c$, and $\varphi$ intertwines $c$ and $v$ (hypotheses `hψ`, `hv`, stated through adjunction units and base change). Then $E$ intertwines the structures: the base change isomorphism $u^*j_!Q\cong j_!\sigma^*Q$ followed by $j_!\psi$ and $E$ equals $u^*E$ followed by the base change map $u^*f_*G\to f_*\beta^*G$ and $f_*v$.
--
--   **Formalization Note.** Schemes are in universe $0$. A local notation abbreviates the pullback–pushforward adjunction. All declarations are in the namespace `ParallelComponents.Pasting`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Etale j]` is not a hypothesis of `cube_site`; `[Etale a]` is not a hypothesis of `cube_site`.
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_a5.hex_c0.Def_WeilConjectures_CurveTrace_ShriekCartesianPasteComplement
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {U X Y C : Scheme.{0}} {j : U ⟶ X} [Etale j] {f : C ⟶ X} {p : Y ⟶ U} {a : Y ⟶ C} [Etale a]
  (h : IsPullback p a j f) {u : X ⟶ X} {σ : U ⟶ U} {β : C ⟶ C} {β' : Y ⟶ Y}
  (Hj : IsPullback σ j j u) (Hf : IsPullback β f f u) (Hp : IsPullback β' p p σ)
  (Ha : IsPullback β' a a β)

omit [Etale j] [Etale a] in

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.cube_site {W : Scheme.{0}} (w : W ⟶ U) :
    pullback.lift (pullback.fst (pullback.snd w σ ≫ j) f ≫
        ((IsPullback.of_hasPullback w σ).paste_vert Hj).isoPullback.hom) (pullback.snd _ f) (by
          rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← Category.assoc, Category.assoc]
          exact pullback.condition) ≫
      WeilConjectures.Etale.bcTauLeft Hf (w ≫ j) ≫
      pullback.lift (pullback.fst (pullback.snd (w ≫ j) f) β ≫
        ((IsPullback.of_hasPullback w p).paste_vert h).isoPullback.inv) (pullback.snd _ β) (by
          rw [Category.assoc, IsPullback.isoPullback_inv_snd, pullback.condition]) =
    ((IsPullback.of_hasPullback (pullback.snd w σ) p).paste_vert h).isoPullback.inv ≫
      WeilConjectures.Etale.bcTauLeft Hp w ≫ ((IsPullback.of_hasPullback (pullback.snd w p) β').paste_vert Ha).isoPullback.hom := by
  apply pullback.hom_ext
  · apply ((IsPullback.of_hasPullback w p).paste_vert h).hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_inv_fst_assoc, IsPullback.isoPullback_inv_snd,
        IsPullback.isoPullback_inv_snd_assoc, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_snd_assoc, WeilConjectures.Etale.bcTauLeft_fst_fst, WeilConjectures.Etale.bcTauLeft_fst_fst_assoc, WeilConjectures.Etale.bcTauLeft_fst_snd,
        WeilConjectures.Etale.bcTauLeft_fst_snd_assoc, WeilConjectures.Etale.bcTauLeft_snd, WeilConjectures.Etale.bcTauLeft_snd_assoc]
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_inv_fst_assoc, IsPullback.isoPullback_inv_snd,
        IsPullback.isoPullback_inv_snd_assoc, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_snd_assoc, WeilConjectures.Etale.bcTauLeft_fst_fst, WeilConjectures.Etale.bcTauLeft_fst_fst_assoc, WeilConjectures.Etale.bcTauLeft_fst_snd,
        WeilConjectures.Etale.bcTauLeft_fst_snd_assoc, WeilConjectures.Etale.bcTauLeft_snd, WeilConjectures.Etale.bcTauLeft_snd_assoc]
      rw [Ha.w]
      have e := ((IsPullback.of_hasPullback (pullback.snd w σ) p).paste_vert h).isoPullback_inv_snd
      simp only [← Category.assoc] at e ⊢
      rw [e]
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_inv_fst_assoc, IsPullback.isoPullback_inv_snd,
        IsPullback.isoPullback_inv_snd_assoc, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_snd_assoc, WeilConjectures.Etale.bcTauLeft_fst_fst, WeilConjectures.Etale.bcTauLeft_fst_fst_assoc, WeilConjectures.Etale.bcTauLeft_fst_snd,
        WeilConjectures.Etale.bcTauLeft_fst_snd_assoc, WeilConjectures.Etale.bcTauLeft_snd, WeilConjectures.Etale.bcTauLeft_snd_assoc]


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_cube (G : FiniteFields.Etale.SmallEtaleAbelianSheaf C) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p a h).inv.app ((FiniteFields.Etale.smallEtalePushforward β).obj G) ≫
      (WeilConjectures.Etale.restr j).map ((WeilConjectures.Etale.bcTheta Hf).app G) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j u σ j Hj).hom.app ((FiniteFields.Etale.smallEtalePushforward f).obj G) =
    (FiniteFields.Etale.smallEtalePushforward p).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a Ha).hom.app G) ≫
      (WeilConjectures.Etale.bcTheta Hp).app ((WeilConjectures.Etale.restr a).obj G) ≫
      (FiniteFields.Etale.smallEtalePushforward σ).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p a h).inv.app G) := by
  ext W : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, WeilConjectures.Etale.push_map_app, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restr_map_app,
    WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_hom_app, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_inv_app]
  erw [WeilConjectures.Etale.bcTheta_app, WeilConjectures.Etale.bcTheta_app]
  change G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
    MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    WeilConjectures.Etale.etaleMap_map_left, FiniteFields.Etale.smallEtaleBaseChange, WeilConjectures.Etale.bcTau]
  simp only [MorphismProperty.Over.isoMk_hom_left, MorphismProperty.Over.isoMk_inv_left,
    MorphismProperty.Over.pullback_map_left]
  dsimp only [id]
  dsimp only [MorphismProperty.Over.homMk]
  simp only [MorphismProperty.Over.pullback_map_left, Category.assoc,
    MorphismProperty.Over.isoMk_hom_left, MorphismProperty.Over.isoMk_inv_left]
  exact WeilConjectures.CurveTrace.ParallelComponents.Pasting.cube_site h Hj Hf Hp Ha (unop W).hom

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.semilinear_transport {Q : FiniteFields.Etale.SmallEtaleAbelianSheaf U} {K : FiniteFields.Etale.SmallEtaleAbelianSheaf Y}
    {G : FiniteFields.Etale.SmallEtaleAbelianSheaf C} (E : (WeilConjectures.Etale.shriek j).obj Q ⟶ (FiniteFields.Etale.smallEtalePushforward f).obj G)
    (ρ : Q ⟶ (FiniteFields.Etale.smallEtalePushforward p).obj K) (φ : K ⟶ (WeilConjectures.Etale.restr a).obj G)
    (hx : (WeilConjectures.Etale.shriekAdj j).unit.app Q ≫ (WeilConjectures.Etale.restr j).map E =
      ρ ≫ (FiniteFields.Etale.smallEtalePushforward p).map φ ≫ (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p a h).inv.app G)
    (ψ : (FiniteFields.Etale.smallEtalePullback σ).obj Q ⟶ Q) (c : (FiniteFields.Etale.smallEtalePullback β').obj K ⟶ K)
    (hψ : (adj σ).unit.app Q ≫ (FiniteFields.Etale.smallEtalePushforward σ).map (ψ ≫ ρ) =
      ρ ≫ (FiniteFields.Etale.smallEtalePushforward p).map ((adj β').unit.app K ≫ (FiniteFields.Etale.smallEtalePushforward β').map c) ≫
        (WeilConjectures.Etale.bcTheta Hp).app K)
    (v : (FiniteFields.Etale.smallEtalePullback β).obj G ⟶ G)
    (hv : φ ≫ (WeilConjectures.Etale.restr a).map ((adj β).unit.app G ≫ (FiniteFields.Etale.smallEtalePushforward β).map v) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a Ha).hom.app G =
      (adj β').unit.app K ≫ (FiniteFields.Etale.smallEtalePushforward β').map (c ≫ φ)) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j u σ j Hj).hom.app Q ≫ (WeilConjectures.Etale.shriek j).map ψ ≫ E =
      (FiniteFields.Etale.smallEtalePullback u).map E ≫ (WeilConjectures.Etale.bcMap Hf).app G ≫ (FiniteFields.Etale.smallEtalePushforward f).map v := by
  apply (((WeilConjectures.Etale.shriekAdj j).comp (adj u)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply (cancel_mono ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j u σ j Hj).hom.app ((FiniteFields.Etale.smallEtalePushforward f).obj G))).1
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc]
  -- côté gauche
  have L1 := WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_unit_hom j u σ j Hj Q
  have L2 := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j u σ j Hj).hom.naturality ((WeilConjectures.Etale.shriek j).map ψ ≫ E)
  have L3 := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward σ).map z) ((WeilConjectures.Etale.shriekAdj j).unit.naturality ψ)
  have L4 := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward σ).map z) hx
  -- côté droit
  have R1 := congrArg (fun z => (WeilConjectures.Etale.restr j).map z) ((adj u).unit.naturality E)
  have R2 := congrArg (fun z => (WeilConjectures.Etale.restr j).map z) (WeilConjectures.Etale.bcMap_transpose Hf G)
  have R3 := congrArg (fun z => (WeilConjectures.Etale.restr j).map z) ((WeilConjectures.Etale.bcTheta Hf).naturality v)
  have R4 := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p a h).inv.naturality
    ((adj β).unit.app G ≫ (FiniteFields.Etale.smallEtalePushforward β).map v)
  have R5 := WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_cube h Hj Hf Hp Ha G
  have R6 := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward p).map z) hv
  have R7 := (WeilConjectures.Etale.bcTheta Hp).naturality φ
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
    CategoryTheory.Functor.map_comp, Category.assoc] at L1 L2 L3 L4 R1 R2 R3 R4 R5 R6 R7 hψ ⊢
  rw [L2, reassoc_of% L1, ← reassoc_of% L3, L4, reassoc_of% hψ, ← reassoc_of% R1, reassoc_of% hx,
    ← reassoc_of% R2, ← reassoc_of% R3, ← reassoc_of% R4, R5, reassoc_of% R6, reassoc_of% R7]

end WeilConjectures.CurveTrace.ParallelComponents.Pasting

end


