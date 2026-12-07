-- Prove2me | Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_ChartTransport
-- name    : WeilConjectures_Etale_ChartTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:39.2966+00:00
-- url     : https://prove2.me/theorems/1d970d15-3c51-5fac-b931-ed8021c72e42
-- title:
--   Transport of an étale affine chart along an isomorphism of integral schemes, and the induced map of generic fibres
-- statement:
--   Let $\theta\colon Y'\to Y$ be an isomorphism of integral schemes. A chart of $Y$ (`ChartData Y`) consists of a nonempty affine open $U\subset Y$ and an étale ring map $\varphi\colon\Gamma(Y,U)\to B$ to a Dedekind domain $B$; it defines an étale $Y$-scheme $\operatorname{Spec}B\to Y$ (`obj`), and its generic fibre is the field $L=K(Y)\otimes_{\Gamma(Y,U)}B$.
--
--   - `ChartData.transport_nonempty`, `ChartData.transport`: the chart of $Y'$ with open $\theta^{-1}(U)$, the same ring $B$, and ring map $\Gamma(Y',\theta^{-1}U)\cong\Gamma(Y,U)\xrightarrow{\varphi}B$.
--   - `ChartData.transport_hom_comp`: the étale $Y'$-scheme of the transported chart, followed by $\theta$, is the structure map of the étale $Y$-scheme of the chart.
--   - `ChartData.transportHom`: the morphism of étale $Y'$-schemes from the scheme of the transported chart to the base change along $\theta$ of the scheme of the chart; `transportHom_fst`, `transportHom_snd`, `fst_transportHom` give its composites with the projections, and the instance `transportHom_left_isIso` states that its underlying morphism of schemes is an isomorphism.
--   - `ChartData.kMap`: the induced morphism between the generic fibres of the two étale schemes.
--   - `ChartData.lam`: the induced ring homomorphism $L\to L'$ from the generic fibre of the chart to that of the transported chart.
--
--   **Formalization Note.** Schemes are in universe $0$. The file does not state that `lam` is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

namespace ChartData

variable (d : WeilConjectures.Etale.ChartData Y)

lemma _root_.WeilConjectures.Etale.ChartData.transport_nonempty : Nonempty (θ ⁻¹ᵁ d.U) := by
  obtain ⟨⟨u, hu⟩⟩ := d.ne
  have hsurj : Function.Surjective θ := (θ.homeomorph).surjective
  obtain ⟨y', rfl⟩ := hsurj u
  exact ⟨⟨y', hu⟩⟩


def _root_.WeilConjectures.Etale.ChartData.transport : WeilConjectures.Etale.ChartData Y' where
  U := θ ⁻¹ᵁ d.U
  hU := d.hU.preimage θ
  ne := d.transport_nonempty θ
  B := d.B
  φ := inv (θ.app d.U) ≫ d.φ
  hφ := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (inv (θ.app d.U)))) d.hφ
  dom := d.dom
  ded := d.ded

lemma _root_.WeilConjectures.Etale.ChartData.transport_hom_comp : (d.transport θ).obj.hom ≫ θ = d.obj.hom := by
  change (Spec.map (inv (θ.app d.U) ≫ d.φ) ≫ (d.hU.preimage θ).fromSpec) ≫ θ =
    Spec.map d.φ ≫ d.hU.fromSpec
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec θ d.hU (d.hU.preimage θ) le_rfl,
    Scheme.Hom.appLE_eq_app, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id_assoc]


def _root_.WeilConjectures.Etale.ChartData.transportHom : (d.transport θ).obj ⟶ (FiniteFields.Etale.smallEtaleBaseChange θ).obj d.obj :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 _) (d.transport θ).obj.hom
    ((Category.id_comp _).trans (d.transport_hom_comp θ).symm)) (pullback.lift_snd _ _ _) trivial

lemma _root_.WeilConjectures.Etale.ChartData.transportHom_fst : (d.transportHom θ).left ≫ pullback.fst d.obj.hom θ = 𝟙 _ :=
  pullback.lift_fst _ _ _

lemma _root_.WeilConjectures.Etale.ChartData.transportHom_snd : (d.transportHom θ).left ≫ pullback.snd d.obj.hom θ =
    (d.transport θ).obj.hom :=
  pullback.lift_snd _ _ _

lemma _root_.WeilConjectures.Etale.ChartData.fst_transportHom : pullback.fst d.obj.hom θ ≫ (d.transportHom θ).left = 𝟙 _ := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst d.obj.hom θ ≫ ·)
      (d.transportHom_fst θ)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (pullback.fst d.obj.hom θ ≫ ·)
      (d.transportHom_snd θ)).trans ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply (cancel_mono θ).1
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst d.obj.hom θ ≫ ·)
      (d.transport_hom_comp θ)).trans pullback.condition)

instance _root_.WeilConjectures.Etale.ChartData.transportHom_left_isIso : IsIso (d.transportHom θ).left :=
  ⟨⟨pullback.fst d.obj.hom θ, d.transportHom_fst θ, d.fst_transportHom θ⟩⟩


def _root_.WeilConjectures.Etale.ChartData.kMap : ((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y')).obj (d.transport θ).obj).left ⟶
    ((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y)).obj d.obj).left :=
  ((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y')).map (d.transportHom θ)).left ≫ WeilConjectures.Etale.genMap θ d.obj


def _root_.WeilConjectures.Etale.ChartData.lam : d.L →+* (d.transport θ).L :=
  (d.transport θ).ψ.comp ((d.kMap θ).appTop.hom.comp d.ψinv)

end ChartData

end WeilConjectures.Etale

end


