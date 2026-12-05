-- Prove2me | Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap
-- name    : WeilConjectures_Etale_DivisorSheafMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:49.338568+00:00
-- url     : https://prove2.me/theorems/bbd115b6-ecc7-5bea-b1fe-6098fa00e847
-- title:
--   The divisor map on charts, extended to the étale site by cover-density
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - `ChartCat X`: the full subcategory of étale $X$-schemes given by charts, with inclusion `chartIncl X`; it is cover-dense for the étale topology (`chartIncl_isCoverDense`).
--   - `Gpush X` $=j_*\mathbb G_{m,\eta}$ for $j:\operatorname{Spec}K(X)\to X$.
--   - For a set $P$ of geometric points $\operatorname{Spec}\Omega\to X$ ($\Omega$ separably closed), `Pall P` is the sheaf of all integer-valued functions on the points of $P$ over each étale object.
--   - `divFun`, `divHom`, `divNat`: on a chart $d$, a section $s$ of $j_*\mathbb G_{m,\eta}$ is sent to the function $l\mapsto$ order of $\psi_d(s)$ at $l$; this is additive and natural on the chart category.
--   - `divMapP`: the induced morphism of sheaves $j_*\mathbb G_{m,\eta}\to$ `Pall P`, which agrees with `divHom` on charts.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor map on charts, extended to the étale site by cover-density -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

variable (X) in

/-- The category of charts of `X`, as a full subcategory of étale `X`-schemes. -/
abbrev ChartCat : Type 1 := InducedCategory X.Etale (ChartData.obj (X := X))

variable (X) in

/-- The inclusion of charts into étale `X`-schemes. -/
abbrev chartIncl : ChartCat X ⥤ X.Etale := inducedFunctor _

include c in

theorem chartIncl_isCoverDense : (chartIncl X).IsCoverDense (Scheme.smallEtaleTopology X) := by
  refine ⟨fun V ↦ ?_⟩
  choose U hU hne B φ hφ hdom f hf using fun v ↦ exists_chart c V v
  have hded : ∀ v, IsDedekindDomain (B v) := fun v ↦ by
    have := isDedekindDomain_affine c (hU v)
    let := (φ v).hom.toAlgebra
    have : Algebra.Etale Γ(X, U v) (B v) := hφ v
    exact Curve.isDedekindDomain_of_etale' (A := Γ(X, U v))
  let d : V.left → ChartData X := fun v ↦ ⟨U v, hU v, hne v, B v, φ v, hφ v, hdom v, hded v⟩
  refine mem_smallEtaleTopology_of_jointly_surjective _ (fun v ↦ (d v).obj) f
    (fun v ↦ ⟨⟨d v, 𝟙 _, f v, by simp⟩⟩) ?_
  exact Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ⟨v, hf v⟩

variable (X) in

/-- The pushforward of `𝔾_m` from the generic point of `X`. -/
abbrev Gpush : SmallEtaleAbelianSheaf X :=
  (smallEtalePushforward (genericMap X)).obj (Gm (Spec X.functionField))

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (P : Set (Spec (CommRingCat.of Ω) ⟶ X))

/-- The sheaf of all integer-valued functions on the given points over each étale object. -/
abbrev Pall : SmallEtaleAbelianSheaf X := Cech.Dsheaf (pointData_etale_all (P := P))

/-- The function `l ↦ ord_l` of a section of `j_* 𝔾_{m,η}` over a chart. -/
def divFun (d : ChartData X) (s : ToType ((Gpush X).obj.obj (op d.obj))) :
    (etalePt P).obj d.obj → ℤ :=
  fun l ↦ d.ordAt l.1 (d.ψ (Gm.unit _ s : Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left,
    ⊤)))

lemma ψ_unit_ne_zero (d : ChartData X) (s : ToType ((Gpush X).obj.obj (op d.obj))) :
    d.ψ (Gm.unit _ s : Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left, ⊤)) ≠ 0 :=
  ((Gm.unit _ s).isUnit.map d.ψ).ne_zero

/-- The additive divisor map on sections over a chart. -/
def divHom (d : ChartData X) :
    ToType ((Gpush X).obj.obj (op d.obj)) →+ ToType ((Pall P).obj.obj (op d.obj)) where
  toFun s := Cech.mkD (divFun P d s) (fun _ _ h ↦ h.elim)
  map_zero' := by
    apply Cech.val_injective
    funext l
    change d.ordAt l.1 (d.ψ 1) = 0
    rw [map_one]
    unfold ChartData.ordAt
    split_ifs <;> simp
  map_add' s t := by
    apply Cech.val_injective
    funext l
    change d.ordAt l.1 (d.ψ ((Gm.unit _ s).1 * (Gm.unit _ t).1)) =
      divFun P d s l + divFun P d t l
    rw [map_mul, d.ordAt_mul _ (ψ_unit_ne_zero d s) (ψ_unit_ne_zero d t)]
    rfl

/-- The divisor map as a natural transformation on the chart category. -/
def divNat : (chartIncl X).op ⋙ (Gpush X).obj ⟶ (chartIncl X).op ⋙ (Pall P).obj where
  app d := AddCommGrpCat.ofHom (divHom P d.unop)
  naturality d d' f := by
    ext s
    apply Cech.val_injective
    funext l
    change d'.unop.ordAt l.1 (d'.unop.ψ (((smallEtaleBaseChange (genericMap X)).map
      f.unop.hom).left.appTop (Gm.unit _ s).1)) = d.unop.ordAt (l.1 ≫ f.unop.hom.left)
        (d.unop.ψ (Gm.unit _ s).1)
    rw [ψ_map, ordAt_comp]
    rfl

/-- The divisor map `j_* 𝔾_{m,η} → Pall P`, extended from charts by cover-density. -/
def divMapP : Gpush X ⟶ Pall P :=
  haveI := chartIncl_isCoverDense c
  ⟨Functor.IsCoverDense.sheafHom (divNat P)⟩

lemma divMapP_app (d : ChartData X) (s : ToType ((Gpush X).obj.obj (op d.obj))) :
    (divMapP c P).hom.app (op d.obj) s = divHom P d s := by
  haveI := chartIncl_isCoverDense c
  have h := Functor.IsCoverDense.sheafHom_restrict_eq (K := Scheme.smallEtaleTopology X)
    (divNat P)
  have := congrArg (fun α ↦ (α.app (op d)) s) h
  exact this

end WeilConjectures.Etale


