-- Prove2me | Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV
-- name    : WeilConjectures_HigherDirectImage_CurveDivMV
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:14.282304+00:00
-- url     : https://prove2.me/theorems/722b4932-24d3-5f78-b166-3d3c043462ec
-- title:
--   The Mayer–Vietoris class and the divisor of a point
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). For $U=X\setminus\{x\}$, $x\in V$ and $t\in\Gamma(V)$ invertible on $U\cap V$, the file introduces `mvFunc` ($t$ as an element of $K(X)^\times$) and `divPt` (the divisor $[x]$ as a section of the divisor sheaf), expresses $\delta_{MV}$ through the extension class of the Mayer–Vietoris sequence, and proves that $[x]$ vanishes on $U$ and corresponds to the divisor $x$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50), Mayer–Vietoris, p. 73. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Mayer–Vietoris class and the divisor of a point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Free
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

lemma homFreeSheafEquiv_neg (U : C) (F : Sheaf J Ab.{u + 1}) (α : freeSheaf J U ⟶ F) :
    homFreeSheafEquiv J U F (-α) = -homFreeSheafEquiv J U F α := by
  rw [show -α = α ≫ (-𝟙 F) by simp, homFreeSheafEquiv_comp]
  rfl

lemma homFreeSheafEquiv_zero (U : C) (F : Sheaf J Ab.{u + 1}) :
    homFreeSheafEquiv J U F 0 = 0 := by
  rw [show (0 : freeSheaf J U ⟶ F) = 0 ≫ (0 : F ⟶ F) by simp, homFreeSheafEquiv_comp]
  rfl

end Free

variable {X : Scheme.{0}}

lemma homFreeSheafEquiv_eq (U : X.Etale) (F : SmallEtaleAbelianSheaf X)
    (α : freeSheaf (smallEtaleSiteTopology X) U ⟶ F) :
    homFreeSheafEquiv _ U F α = α.hom.app (op U)
      ((toSheafify _ (freePresheaf U)).app (op U) (FreeAbelianGroup.of (ULift.up (𝟙 U)))) :=
  rfl

lemma mvGmExt_eq (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(mvInter U V, ⊤)ˣ) :
    mvGmExt U V hUV t = (etaleMV_shortExact (opensEt U) (opensEt V) (range_opensEt_union U V hUV)).extClass.comp
      (Ext.mk₀ ((homFreeSheafEquiv _ _ (Gm X)).symm (Gm.mk X t))) (add_comm 1 0) := rfl

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

omit [IsIntegral X] in

lemma kPt_ext {y z : (etalePt (kPts c)).obj (termObj X)}
    (h : y.1 (default : Spec (.of k)) = z.1 (default : Spec (.of k))) : y = z := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : toSection c y = toSection c z := (pointEquivClosedPoint c).injective
    (Subtype.ext (by rw [pointEquiv_toSection, pointEquiv_toSection, h]))
  exact Subtype.ext (congrArg Subtype.val this)

omit [IsIntegral X] in

lemma exists_kPt {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ y : (etalePt (kPts c)).obj (termObj X), y.1 (default : Spec (.of k)) = x := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let p := (pointEquivClosedPoint c).symm ⟨x, hx⟩
  let y : (etalePt (kPts c)).obj (termObj X) := ⟨p.1, by
    change (p.1 ≫ 𝟙 X) ≫ c = 𝟙 _
    rw [Category.comp_id]
    exact p.2⟩
  refine ⟨y, ?_⟩
  have h1 : toSection c y = p := rfl
  rw [← pointEquiv_toSection c y, h1, Equiv.apply_symm_apply]

omit [IsIntegral X] [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] in

lemma kPt_opens_mem (W : X.Opens) (w : (etalePt (kPts c)).obj (opensEt W)) :
    ((etalePt (kPts c)).map (toTermObj (opensEt W)) w).1 (default : Spec (.of k)) ∈ W :=
  (w.1 (default : Spec (.of k))).2

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] in

lemma genericPoint_mem_of {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact genericPoint_mem

section Construction

variable (U V : X.Opens) (t : Γ(V.toScheme, ⊤)) (ht : IsUnit ((mvInterToV U V).appTop t))
  (xpt : (etalePt (kPts c)).obj (termObj X)) (hxV : xpt.1 (default : Spec (.of k)) ∈ V)
  (hxU : ∀ y : X, y ∉ U ↔ y = xpt.1 (default : Spec (.of k)))
  (hord : Ideal.span {germAt V t _ hxV} = IsLocalRing.maximalIdeal _)

include hord in

lemma funcOf_ne_zero : funcOf V t (genericPoint_mem_of hxV) ≠ 0 := by
  let := ffAlg c
  rw [← algebraMap_germAt V t _ hxV]
  exact (ord_placeOf_of_span c xpt hord).2

/-- The function `t` as a unit of the function field. -/
def mvFunc : X.functionFieldˣ := Units.mk0 _ (funcOf_ne_zero c V t xpt hxV hord)

/-- The divisor of the point `x` as a global section of the divisor sheaf. -/
def divPt : ToType ((Dq c).obj.obj (op (termObj X))) :=
  Cech.mkD (⇑(-Finsupp.single xpt (1 : ℤ))) (finsupp_mem_Dsub c _)

include hxU in

lemma divPt_U (w : (etalePt (kPts c)).obj (opensEt U)) :
    Cech.val (divPt c xpt) ((etalePt (kPts c)).map (toTermObj (opensEt U)) w) = 0 := by
  have hne : (etalePt (kPts c)).map (toTermObj (opensEt U)) w ≠ xpt := fun e ↦
    ((hxU _).2 (congrArg (fun y : (etalePt (kPts c)).obj (termObj X) ↦
      y.1 (default : Spec (.of k))) e)) (kPt_opens_mem c U w)
  change -(Finsupp.single xpt (1 : ℤ) _) = 0
  rw [Finsupp.single_eq_of_ne hne, neg_zero]

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

lemma divisorEquiv_divPt [CompactSpace X] (xpt : (etalePt (kPts c)).obj (termObj X)) :
    letI := ffAlg c
    divisorEquiv c (divPt c xpt) = -Finsupp.single (placeOf c xpt) 1 := by
  let := ffAlg c
  have h : globalDivEquiv c (divPt c xpt) = -Finsupp.single xpt 1 := Finsupp.ext fun _ ↦ rfl
  rw [divisorEquiv, AddEquiv.trans_apply, h, map_neg, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single]
  rfl

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


