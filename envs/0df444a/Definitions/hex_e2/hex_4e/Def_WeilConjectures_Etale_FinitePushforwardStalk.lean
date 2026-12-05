-- Prove2me | Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
-- name    : WeilConjectures_Etale_FinitePushforwardStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:27.941164+00:00
-- url     : https://prove2.me/theorems/e24eda62-7048-59ba-a274-0f85f839542f
-- title:
--   The stalk map of a pushforward to the product of stalks over the fibre
-- statement:
--   Let $f:Y\to X$ (universe $u$) and $s$ a geometric point of $X$ with values in a separably closed field $\Omega$; $G$ is an abelian sheaf on $Y_{ét}$.
--   - `liftPt t x`: a point $t$ of the fibre over $s$ and an étale neighbourhood $x$ of $s$ give an étale neighbourhood of $t$ (the base change).
--   - `stalkMap f s G t`: the map from the stalk of $f_*G$ at $s$ to the stalk of $G$ at $t$; `stalkHom f s G` collects them into $(f_*G)_s\to\prod_{t}G_t$.
--   - `topEtale X`: the final étale object $X\xrightarrow{\mathrm{id}}X$; `topPt` the tautological neighbourhood of $s$ in it.
--   - For $f$ finite: sections over $U$ are separated along a family of étale morphisms whose images cover $U$ (`isSeparated_ofArrows`).
--   - The forgetful functor of abelian groups preserves filtered colimits of size $u$ (instance).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk map of a pushforward to the product of stalks over the fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- The étale neighbourhood of a fibre point `t` obtained by base change of a neighbourhood of `s`. -/
def liftPt (t : FibPt f s) {V : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale t.1).fiber.obj ((smallEtaleBaseChange f).obj V) :=
  Over.homMk (fibLift f s x.left (Over.w x) t) (fibLift_snd f s _ _ t)

omit [IsSepClosed Ω] in
lemma fibLift_baseChange_map (t : FibPt f s) {V V' : X.Etale} (g : V ⟶ V')
    (l : Spec (.of Ω) ⟶ V.left) (hl : l ≫ V.hom = s) (l' : Spec (.of Ω) ⟶ V'.left)
    (hl' : l' ≫ V'.hom = s) (h : l ≫ g.left = l') :
    fibLift f s l hl t ≫ ((smallEtaleBaseChange f).map g).left = fibLift f s l' hl' t := by
  change (pullback.lift l t.1 _ : Spec (.of Ω) ⟶ pullback V.hom f) ≫
      pullback.lift (pullback.fst V.hom f ≫ g.left) (pullback.snd V.hom f) _ =
    (pullback.lift l' t.1 _ : Spec (.of Ω) ⟶ pullback V'.hom f)
  subst h
  exact (lift_comp_eq f l g.left V.hom V'.hom t.1 _ _ _).symm

lemma liftPt_map (t : FibPt f s) {V V' : X.Etale} (g : V ⟶ V')
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale t.1).fiber.map ((smallEtaleBaseChange f).map g) (liftPt f s t x) =
      liftPt f s t ((Scheme.pointSmallEtale s).fiber.map g x) := by
  apply Over.OverMorphism.ext
  exact fibLift_baseChange_map f s t g _ (Over.w x) _ (Over.w _) rfl

/-- The map from the stalk of `f_* G` at `s` to the stalk of `G` at the fibre point `t`. -/
def stalkMap (G : SmallEtaleAbelianSheaf Y) (t : FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward f).obj G) ⟶
      (Scheme.pointSmallEtale t.1).sheafFiber.obj G :=
  (Scheme.pointSmallEtale s).presheafFiberDesc (P := ((smallEtalePushforward f).obj G).obj)
    (fun V x ↦ (Scheme.pointSmallEtale t.1).toPresheafFiber ((smallEtaleBaseChange f).obj V)
      (liftPt f s t x) G.obj)
    (fun V V' g x ↦ by
      change G.obj.map ((smallEtaleBaseChange f).map g).op ≫ _ = _
      refine ((Scheme.pointSmallEtale t.1).toPresheafFiber_w ((smallEtaleBaseChange f).map g)
        (liftPt f s t x) G.obj).trans ?_
      rw [liftPt_map])

@[reassoc (attr := simp), elementwise]
lemma toPresheafFiber_stalkMap (G : SmallEtaleAbelianSheaf Y) (t : FibPt f s) (V : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x ((smallEtalePushforward f).obj G).obj ≫
      stalkMap f s G t =
    (Scheme.pointSmallEtale t.1).toPresheafFiber ((smallEtaleBaseChange f).obj V)
      (liftPt f s t x) G.obj :=
  GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- The map from the stalk of `f_* G` at `s` to the product of the stalks of `G` over the fibre. -/
def stalkHom (G : SmallEtaleAbelianSheaf Y) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward f).obj G)) →+
      ∀ t : FibPt f s, ToType ((Scheme.pointSmallEtale t.1).sheafFiber.obj G) :=
  AddMonoidHom.pi fun t ↦ (stalkMap f s G t).hom

section Cover

variable {f s} [IsFinite f]

/-- The final object `X → X` of the small étale site. -/
abbrev topEtale (X : Scheme.{u}) : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance

/-- The point of the final étale object given by `s` itself. -/
def topPt : (Scheme.pointSmallEtale s).fiber.obj (topEtale X) :=
  Over.homMk s (by simp)

lemma isSeparated_ofArrows (G : SmallEtaleAbelianSheaf Y) {U : Y.Etale} {ι : Type*}
    {P : ι → Y.Etale} (e : ∀ i, P i ⟶ U) (hcov : ⋃ i, Set.range (e i).left = Set.univ)
    {σ₁ σ₂ : ToType (G.obj.obj (op U))}
    (h : ∀ i, G.obj.map (e i).op σ₁ = G.obj.map (e i).op σ₂) : σ₁ = σ₂ := by
  have hcovS : Sieve.ofArrows P e ∈ smallEtaleSiteTopology Y U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff e).2 hcov
  have hG := (isSheaf_forget_ab G) _ hcovS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  refine hG.isSeparatedFor.ext (fun Z k hk ↦ ?_)
  obtain ⟨i⟩ := hk
  exact h i

end Cover

variable {f s}

variable [IsFinite f] [IsAlgClosed Ω]

/-- The forgetful functor of abelian groups preserves filtered colimits of size `u`. Registered as an instance. -/
instance instPreservesFilteredColimitsOfSizeAbForgetAddMonoidHomCarrier : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _

end WeilConjectures.Etale


