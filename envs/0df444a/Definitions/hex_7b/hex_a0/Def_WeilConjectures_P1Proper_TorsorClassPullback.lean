-- Prove2me | Definitions.hex_7b.hex_a0.Def_WeilConjectures_P1Proper_TorsorClassPullback
-- name    : WeilConjectures_P1Proper_TorsorClassPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:56:12.244733+00:00
-- url     : https://prove2.me/theorems/7ba0dbc2-8232-5053-9926-a715a9b7f218
-- title:
--   The class of a torsor and its pullback
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. The file introduces `toH1` (transport to $H^1(X,M)$), `ClassOf X M P ξ` ($\xi$ is the class $\delta(s)$ of a realization of $P$), `pbSec` (pullback of sections along $g$), `hQ`, `ePb` and `Real.pbScheme` (pullback of a realization), and proves that every torsor has a class and that classes commute with pullback along equivariant squares.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G
import Definitions.hex_c0.hex_8d.Def_WeilConjectures_P1Proper_TorsorClassCech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The class of a torsor and its pullback -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

/-- Transport of `Ext¹(ℤ[X], LC(M))` to `H¹(X, M)`. -/
def toH1 (c : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (LCM X M) 1) : H1 X M :=
  c.comp (Ext.mk₀ (constIsoLC (X := X) M).inv) (add_zero 1)

lemma toH1_injective : Function.Injective (toH1 (X := X) (M := M)) := by
  intro a b h
  have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ (constIsoLC (X := X) M).hom) (add_zero 1)) h
  simp only [toH1, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
    Ext.comp_mk₀_id] at h2
  exact h2

lemma toH1_zero : toH1 (X := X) (M := M) 0 = 0 := by simp [toH1]

/-- `ξ` is the class of the torsor `P`. -/
def ClassOf (X : Scheme.{u}) (M : Ab.{u + 1}) (P : FEtTorsor X M) (ξ : H1 X M) : Prop :=
  ∃ (S : ShortComplex (SmallEtaleAbelianSheaf X)) (hS : S.ShortExact) (e : S.X₁ ≅ LCM X M)
    (s : ToType (S.X₃.obj.obj (op (topEtale X)))),
    Nonempty (Real S e s (U := topEtale X) P) ∧ toH1 (cls hS e s) = ξ

namespace ClassOf

theorem exists_classOf (P : FEtTorsor X M) : ∃ ξ, ClassOf X M P ξ := by
  obtain ⟨s, ⟨R⟩⟩ := exists_real (U := topEtale X) (P := P)
  exact ⟨_, _, torsorSeq_shortExact _ _, _, s, ⟨R⟩, rfl⟩

end ClassOf

variable {Y : Scheme.{u}} (g : Y ⟶ X)

/-- The pullback of a section along `g`. -/
def pbSec (F : SmallEtaleAbelianSheaf X) {W : X.Etale} {W' : Y.Etale}
    (h : W' ⟶ (smallEtaleBaseChange g).obj W) (x : ToType (F.obj.obj (op W))) :
    ToType (((smallEtalePullback g).obj F).obj.obj (op W')) :=
  ((smallEtalePullback g).obj F).obj.map h.op
    (((smallEtalePullbackPushforwardAdjunction g).unit.app F).hom.app (op W) x)

lemma pbSec_add (F : SmallEtaleAbelianSheaf X) {W : X.Etale} {W' : Y.Etale}
    (h : W' ⟶ (smallEtaleBaseChange g).obj W) (x x' : ToType (F.obj.obj (op W))) :
    pbSec g F h (x + x') = pbSec g F h x + pbSec g F h x' := by
  simp only [pbSec, map_add]

lemma pbSec_nat {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) {W : X.Etale} {W' : Y.Etale}
    (h : W' ⟶ (smallEtaleBaseChange g).obj W) (x : ToType (F.obj.obj (op W))) :
    ((smallEtalePullback g).map φ).hom.app _ (pbSec g F h x) = pbSec g G h (φ.hom.app _ x) := by
  rw [pbSec, pbSec, NatTrans.naturality_apply]
  congr 1
  have := congrArg (fun ψ ↦ ψ.hom.app (op W) x)
    ((smallEtalePullbackPushforwardAdjunction g).unit.naturality φ)
  exact this.symm

lemma pbSec_restr (F : SmallEtaleAbelianSheaf X) {W W₁ : X.Etale} {W' : Y.Etale} (f : W₁ ⟶ W)
    (h : W' ⟶ (smallEtaleBaseChange g).obj W₁) (x : ToType (F.obj.obj (op W))) :
    pbSec g F h (F.obj.map f.op x) = pbSec g F (h ≫ (smallEtaleBaseChange g).map f) x := by
  have hn := ConcreteCategory.congr_hom
    (((smallEtalePullbackPushforwardAdjunction g).unit.app F).hom.naturality f.op) x
  simp only [ConcreteCategory.comp_apply] at hn
  rw [pbSec, pbSec]
  erw [hn]
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma pbSec_map (F : SmallEtaleAbelianSheaf X) {W : X.Etale} {W' W'' : Y.Etale}
    (h : W' ⟶ (smallEtaleBaseChange g).obj W) (h' : W'' ⟶ W') (x : ToType (F.obj.obj (op W))) :
    ((smallEtalePullback g).obj F).obj.map h'.op (pbSec g F h x) = pbSec g F (h' ≫ h) x := by
  rw [pbSec, pbSec, map_map_apply]

lemma lcRestrFlat_pbSec_cst {W : X.Etale} {W' : Y.Etale} (h : W' ⟶ (smallEtaleBaseChange g).obj W)
    (m : M) : (HenselPair.lcRestrFlat g M).hom.app _ (pbSec g (LCM X M) h (cst W m)) =
      cst W' m := by
  rw [pbSec, NatTrans.naturality_apply]
  have h1 := congrArg (fun ψ ↦ ψ.hom.app (op W) (cst W m)) (HenselPair.lcRestr_eq g M)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at h1
  erw [← h1]
  rfl

lemma eq_of_to_bcTop {W' : Y.Etale} (a b : W' ⟶ (smallEtaleBaseChange g).obj (topEtale X)) :
    a = b := by
  have : IsIso (GabberAffine.tZ g) := GabberAffine.isIso_tZ g
  rw [← cancel_mono (inv (GabberAffine.tZ g))]
  exact toTop_unique _ _

lemma res_zero_eq (F : SmallEtaleAbelianSheaf X)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F 0) :
    extFreeZeroEquiv (smallEtaleSiteTopology Y) (topEtale Y) _ (GabberAffine.res g F 0 x) =
      pbSec g F (GabberAffine.tZ g) (extFreeZeroEquiv _ _ F x) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h := GabberAffine.homFreeSheafEquiv_res_zero g F φ
  have h₀ : Ext.homEquiv₀ (Ext.mk₀ φ) = φ := Ext.homEquiv₀.apply_symm_apply φ
  change homFreeSheafEquiv _ _ _ (Ext.homEquiv₀ _) = pbSec g F _ (homFreeSheafEquiv _ _ _
    (Ext.homEquiv₀ (Ext.mk₀ φ)))
  rw [h, h₀]
  rfl

variable {P : FEtTorsor X M} {Q : FEtTorsor Y M} (φ : Q.E ⟶ P.E)
  (hw : φ ≫ P.p = Q.p ≫ g) (hact : ∀ m, Q.act m ≫ φ = φ ≫ P.act m)

/-- The map from the pulled-back torsor object to the base change of the torsor object. -/
def hQ : Eobj (topEtale Y) Q ⟶ (smallEtaleBaseChange g).obj (Eobj (topEtale X) P) :=
  MorphismProperty.Over.homMk (pullback.lift φ Q.p (by
    change φ ≫ P.p ≫ 𝟙 X = Q.p ≫ g
    rw [Category.comp_id, hw])) (by
    change pullback.lift φ Q.p _ ≫ pullback.snd _ g = Q.p ≫ 𝟙 Y
    rw [pullback.lift_snd, Category.comp_id]) trivial

include hact in
lemma hQ_act (m : M) :
    actE (topEtale Y) Q m ≫ hQ g φ hw =
      hQ g φ hw ≫ (smallEtaleBaseChange g).map (actE (topEtale X) P m) := by
  apply MorphismProperty.Over.Hom.ext
  change Q.act m ≫ pullback.lift φ Q.p _ =
    pullback.lift φ Q.p _ ≫ ((smallEtaleBaseChange g).map (actE (topEtale X) P m)).left
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, HenselPair.bc_map_fstU,
      pullback.lift_fst_assoc, hact]
    rfl
  · rw [Category.assoc, pullback.lift_snd, Category.assoc]
    have : ((smallEtaleBaseChange g).map (actE (topEtale X) P m)).left ≫
        pullback.snd (Eobj (topEtale X) P).hom g = pullback.snd _ g :=
      MorphismProperty.Over.w ((smallEtaleBaseChange g).map (actE (topEtale X) P m))
    rw [this, pullback.lift_snd, Q.act_p]

variable {S : ShortComplex (SmallEtaleAbelianSheaf X)} {hS : S.ShortExact} {e : S.X₁ ≅ LCM X M}
  {s : ToType (S.X₃.obj.obj (op (topEtale X)))}

/-- The pullback of the identification with the locally constant sheaf. -/
def ePb (e : S.X₁ ≅ LCM X M) : (S.map (smallEtalePullback g)).X₁ ≅ LCM Y M :=
  (smallEtalePullback g).mapIso e ≪≫ asIso (HenselPair.lcRestrFlat g M)

include hact in

/-- The pullback of a realization along a morphism of schemes. -/
def Real.pbScheme (R : Real S e s (U := topEtale X) P) :
    Real (S.map (smallEtalePullback g)) (ePb g e) (pbSec g S.X₃ (GabberAffine.tZ g) s)
      (U := topEtale Y) Q where
  y := pbSec g S.X₂ (hQ g φ hw) R.y
  g_y := by
    change ((smallEtalePullback g).map S.g).hom.app _ _ = _
    rw [pbSec_nat, R.g_y, pbSec_restr]
    change _ = ((smallEtalePullback g).obj S.X₃).obj.map _ _
    rw [pbSec_map]
    congr 1
    exact eq_of_to_bcTop g _ _
  act_y m := by
    have hc : pbSec g S.X₂ (hQ g φ hw) (fcst S e _ m) =
        fcst (S.map (smallEtalePullback g)) (ePb g e) _ m := by
      rw [fcst, ← pbSec_nat, ← pbSec_nat]
      have h1 : pbSec g (LCM X M) (hQ g φ hw) (cst _ m) =
          (inv (HenselPair.lcRestrFlat g M)).hom.app _ (cst _ m) := by
        rw [← lcRestrFlat_pbSec_cst g (hQ g φ hw) m, ← sh_comp_apply, IsIso.hom_inv_id]
        rfl
      rw [h1]
      rfl
    change ((smallEtalePullback g).obj S.X₂).obj.map _ _ = _
    rw [pbSec_map, hQ_act g φ hw hact, ← pbSec_restr, R.act_y, pbSec_add, hc]

lemma constIso_comp :
    (smallEtalePullback g).map (constIsoLC (X := X) M).inv ≫ (constIso g M).hom =
      HenselPair.lcRestrFlat g M ≫ (constIsoLC (X := Y) M).inv := by
  have h := HenselPair.pullback_phiLC_lcRestrFlat g M
  rw [← cancel_epi ((smallEtalePullback g).map (constIsoLC (X := X) M).hom),
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc]
  change _ = ((smallEtalePullback g).map (phiLC M) ≫ HenselPair.lcRestrFlat g M) ≫ _
  rw [h, Category.assoc]
  change _ = _ ≫ (constIsoLC M).hom ≫ (constIsoLC M).inv
  rw [Iso.hom_inv_id, Category.comp_id]

theorem toH1_cls_pbScheme :
    toH1 (cls (hS.map_of_exact (smallEtalePullback g)) (ePb g e) (pbSec g S.X₃ (GabberAffine.tZ g) s))
      = res1 g M (toH1 (cls hS e s)) := by
  simp only [toH1, cls, delta, res1, AddMonoidHom.coe_comp, Function.comp_apply, postcomp,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Gabber.res_comp_mk₀, Gabber.res_comp_mk₀]
  have hres := Gabber.res_comp_extClass (smallEtalePullback g) (GabberAffine.tau g) hS 0
    ((extFreeZeroEquiv (smallEtaleSiteTopology X) (topEtale X) S.X₃).symm s)
  erw [hres]
  have h0 : GabberAffine.res g S.X₃ 0
      ((extFreeZeroEquiv (smallEtaleSiteTopology X) (topEtale X) S.X₃).symm s) =
      (extFreeZeroEquiv (smallEtaleSiteTopology Y) (topEtale Y) _).symm
        (pbSec g S.X₃ (GabberAffine.tZ g) s) := by
    apply (extFreeZeroEquiv _ _ _).injective
    rw [res_zero_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  erw [h0]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  simp only [ePb, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rw [← constIso_comp g]

theorem ClassOf.pullback (φ : Q.E ⟶ P.E) (hw : φ ≫ P.p = Q.p ≫ g)
    (hact : ∀ m, Q.act m ≫ φ = φ ≫ P.act m) {ξ : H1 X M} (h : ClassOf X M P ξ) :
    ClassOf Y M Q (res1 g M ξ) := by
  obtain ⟨S, hS, e, s, ⟨R⟩, rfl⟩ := h
  exact ⟨_, hS.map_of_exact (smallEtalePullback g), ePb g e, _,
    ⟨R.pbScheme g φ hw hact⟩, toH1_cls_pbScheme g⟩

end WeilConjectures.P1Proper.TorsorClass


