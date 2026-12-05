-- Prove2me | Definitions.hex_43.hex_53.Def_WeilConjectures_Etale_TorsorRepr
-- name    : WeilConjectures_Etale_TorsorRepr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:40.109203+00:00
-- url     : https://prove2.me/theorems/43536789-6af1-5bf0-b58d-c984fe3f790c
-- title:
--   Cocycles of a torsor from a lift over an étale cover
-- statement:
--   - `Sq A`: the torsor sequence $0\to\mathcal{LC}_A\to I\to I/\mathcal{LC}_A\to0$ (short exact); `Lifts s x`: $x$ over $U$ lifts the global section $s$ of the cokernel.
--   - `dlt hx y₁ y₂`: for two maps $y_1,y_2:Y\to U$, the difference of the pulled-back lifts, a locally constant function on $Y$; it is natural, additive (cocycle identity) and zero on the diagonal.
--   - `coef ι`: a finite abelian group $\iota$ as an abelian group in universe $u+1$; tensor products of étale algebras are étale (instance).
--   - `gFun hx φ₁ φ₂`: the same difference for $R$-algebra maps $S\to T$, as a locally constant $\iota$-valued function on $\operatorname{Spec}T$; `q1`, `q2`, `q3` the three maps $S\to S\otimes S\otimes S$; `cocycleOf hx`: the resulting torsor cocycle on $S\otimes_RS$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_76.hex_19.Def_WeilConjectures_Etale_TorsorBasic
import Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cocycles of a torsor from a lift over an étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Dlt

variable {X : Scheme.{u}} (A : Ab.{u + 1})

/-- The torsor sequence of the sheaf of locally constant functions in an injective hull. -/
abbrev Sq : ShortComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf X) :=
  torsorSeq (Scheme.smallEtaleTopology X) (LocConstU.LC (X := X) A)

lemma Sq_shortExact : (Sq (X := X) A).ShortExact :=
  torsorSeq_shortExact _ _

variable {A} {U : X.Etale} (s : ToType ((Sq (X := X) A).X₃.obj.obj (op (topEtale X))))
  (x : ToType ((Sq (X := X) A).X₂.obj.obj (op U)))

/-- A section over `U` lifts a global section of the cokernel. -/
def Lifts : Prop := (Sq A).g.hom.app (op U) x = (Sq A).X₃.obj.map (toTop U).op s

variable {s x}

lemma g_map_of_lifts (hx : Lifts s x) {Y : X.Etale} (y : Y ⟶ U) :
    (Sq A).g.hom.app (op Y) ((Sq A).X₂.obj.map y.op x) = (Sq A).X₃.obj.map (toTop Y).op s := by
  rw [NatTrans.naturality_apply, hx, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    toTop_unique (y ≫ toTop U) (toTop Y)]

/-- The difference of two pullbacks of a lift, as a locally constant function. -/
def dlt (hx : Lifts s x) {Y : X.Etale} (y₁ y₂ : Y ⟶ U) : LocallyConstant Y.left A :=
  diff (Sq_shortExact A) ((Sq A).X₂.obj.map y₁.op x) ((Sq A).X₂.obj.map y₂.op x)
    (by rw [g_map_of_lifts hx, g_map_of_lifts hx])

lemma f_dlt (hx : Lifts s x) {Y : X.Etale} (y₁ y₂ : Y ⟶ U) :
    (Sq A).f.hom.app (op Y) (dlt hx y₁ y₂) =
      (Sq A).X₂.obj.map y₂.op x - (Sq A).X₂.obj.map y₁.op x :=
  f_app_diff _ _ _ _

lemma dlt_comp (hx : Lifts s x) {Y Y' : X.Etale} (h : Y' ⟶ Y) (y₁ y₂ : Y ⟶ U) :
    dlt hx (h ≫ y₁) (h ≫ y₂) = (LocConstU.LC (X := X) A).obj.map h.op (dlt hx y₁ y₂) := by
  apply diff_unique
  change (Sq A).f.hom.app (op Y') ((Sq A).X₁.obj.map h.op (dlt hx y₁ y₂)) = _
  rw [NatTrans.naturality_apply, f_dlt, map_sub, op_comp, op_comp, Functor.map_comp,
    Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]

lemma dlt_add (hx : Lifts s x) {Y : X.Etale} (y₁ y₂ y₃ : Y ⟶ U) :
    dlt hx y₁ y₃ = dlt hx y₁ y₂ + dlt hx y₂ y₃ := by
  apply diff_unique
  change (Sq A).f.hom.app (op Y) (dlt hx y₁ y₂ + dlt hx y₂ y₃) = _
  rw [map_add, f_dlt, f_dlt]
  abel

lemma dlt_self (hx : Lifts s x) {Y : X.Etale} (y : Y ⟶ U) : dlt hx y y = 0 := by
  apply diff_unique
  change (Sq A).f.hom.app (op Y) 0 = _
  rw [map_zero, sub_self]

end Dlt

variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}

/-- A finite abelian group as an object of `Ab` in universe `u + 1`. -/
abbrev coef (ι : Type u) [AddCommGroup ι] : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ι)

/-- A tensor product of étale algebras is étale. Registered as an instance. -/
instance etale_tensor (S C : Type u) [CommRing S] [CommRing C] [Algebra R S] [Algebra R C]
    [Algebra.Etale R S] [Algebra.Etale R C] : Algebra.Etale R (S ⊗[R] C) :=
  Algebra.Etale.comp R S (S ⊗[R] C)

variable {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S]

lemma homOf_left_apply {T T' : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    [CommRing T'] [Algebra R T'] [Algebra.Etale R T'] (φ : T →ₐ[R] T') (p : PrimeSpectrum T') :
    (homOf θ φ).left p = PrimeSpectrum.comap φ.toRingHom p := by
  rw [homOf_left]
  change (Spec.map (CommRingCat.ofHom φ.toRingHom)).base p = _
  rw [Spec.map_base]
  rfl

variable {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

/-- The difference of two pullbacks of a lift along algebra maps, as a locally constant function. -/
def gFun (hx : Lifts s x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ : S →ₐ[R] T) : LocallyConstant (PrimeSpectrum T) ι :=
  (dlt hx (homOf θ φ₁) (homOf θ φ₂)).map ULift.down

lemma gFun_comap (hx : Lifts s x) {T T' : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    [CommRing T'] [Algebra R T'] [Algebra.Etale R T'] (φ₁ φ₂ : S →ₐ[R] T) (ψ : T →ₐ[R] T') :
    (gFun hx φ₁ φ₂).comap ⟨PrimeSpectrum.comap ψ.toRingHom, PrimeSpectrum.continuous_comap _⟩ =
      gFun hx (ψ.comp φ₁) (ψ.comp φ₂) := by
  ext p
  rw [gFun, gFun, ← homOf_comp, ← homOf_comp, dlt_comp]
  change ULift.down (dlt hx (homOf θ φ₁) (homOf θ φ₂) (PrimeSpectrum.comap ψ.toRingHom p)) =
    ULift.down (dlt hx (homOf θ φ₁) (homOf θ φ₂) ((homOf θ ψ).left p))
  rw [homOf_left_apply]

lemma gFun_add (hx : Lifts s x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ φ₃ : S →ₐ[R] T) : gFun hx φ₁ φ₃ = gFun hx φ₁ φ₂ + gFun hx φ₂ φ₃ := by
  ext p
  change ULift.down (dlt hx (homOf θ φ₁) (homOf θ φ₃) p) =
    ULift.down (dlt hx (homOf θ φ₁) (homOf θ φ₂) p) + ULift.down (dlt hx (homOf θ φ₂) (homOf θ φ₃) p)
  rw [dlt_add hx (homOf θ φ₁) (homOf θ φ₂) (homOf θ φ₃)]
  rfl

lemma gFun_self (hx : Lifts s x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ : S →ₐ[R] T) : gFun hx φ φ = 0 := by
  ext p
  simp only [gFun, dlt_self]
  rfl

/-- The first inclusion `S → S ⊗ S ⊗ S`. -/
abbrev q1 : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := Algebra.TensorProduct.includeLeft (S := R)
/-- The second inclusion `S → S ⊗ S ⊗ S`. -/
abbrev q2 : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := (p23 R S).comp (inl R S)
/-- The third inclusion `S → S ⊗ S ⊗ S`. -/
abbrev q3 : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := (p23 R S).comp (inr R S)

lemma p12_inl : (p12 R S).comp (inl R S) = q1 := by ext; simp [Algebra.TensorProduct.one_def]
lemma p12_inr : (p12 R S).comp (inr R S) = q2 := by ext; simp [Algebra.TensorProduct.one_def]
lemma p13_inl' : (p13 R S).comp (inl R S) = q1 := by ext; simp [Algebra.TensorProduct.one_def]
lemma p13_inr : (p13 R S).comp (inr R S) = q3 := by ext; simp [Algebra.TensorProduct.one_def]

/-- The torsor cocycle on `S ⊗_R S` defined by a lift over `Spec S`. -/
def cocycleOf (hx : Lifts s x) : TorsorCocycle R S ι where
  e := idemOf (gFun hx (inl R S) (inr R S))
  isOrth := isOrthFamily_idemOf _
  diag a := by
    have h := idemOf_comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
      (gFun hx (inl R S) (inr R S)) a
    rw [gFun_comap] at h
    have h1 : (Algebra.TensorProduct.lmul' R (S := S)).comp (inl R S) = AlgHom.id R S := by
      ext; simp
    have h2 : (Algebra.TensorProduct.lmul' R (S := S)).comp (inr R S) = AlgHom.id R S := by
      ext; simp
    rw [h1, h2, gFun_self, idemOf_zero] at h
    exact h.symm
  cocycle y := by
    have hc : ∀ (ψ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) (a : ι),
        ψ (idemOf (gFun hx (inl R S) (inr R S)) a) =
          idemOf (gFun hx (ψ.comp (inl R S)) (ψ.comp (inr R S))) a := fun ψ a ↦ by
      have h := idemOf_comap ψ.toRingHom (gFun hx (inl R S) (inr R S)) a
      rw [gFun_comap] at h
      exact h.symm
    rw [hc, p13_inl', p13_inr]
    simp_rw [hc, p12_inl, p12_inr]
    have h23 : (p23 R S).comp (inl R S) = q2 := rfl
    have h33 : (p23 R S).comp (inr R S) = q3 := rfl
    rw [h23, h33, gFun_add hx q1 q2 q3, idemOf_add]

end WeilConjectures.Etale.Torsor


