-- Prove2me | solution 1 for WeilConjectures.CurveTrace.altTrace_mappingCone_of_diagonals
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.068996+00:00
-- url     : https://prove2.me/submissions/5ea99ef0-00c8-43bf-95ac-dcc8e009489c

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_0f.hex_cb.Def_WeilConjectures_CurveTrace_PerfectConeDiagonalTrace
import Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.coneDiagonalTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.coneDiagonalTraceProjective

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C)
    {M : Type*} [AddCommMonoid M] (f : ℤ → M) (hf : ∀ n, Subsingleton (C.X n) → f n = 0) :
    f.HasFiniteSupport := by
  obtain ⟨S, hS⟩ := hC
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra h
  exact hn (hf n (hS n h))

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_negOnePow_zsmul {M : Type*} [AddCommGroup M] {f : ℤ → M}
    (hf : f.HasFiniteSupport) :
    (fun n : ℤ ↦ (n.negOnePow : ℤ) • f n).HasFiniteSupport :=
  Set.Finite.subset hf fun n hn h ↦ hn <| by
    change (n.negOnePow : ℤ) • f n = 0
    rw [h, smul_zero]

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_degTrace (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    (fun n ↦ (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n).HasFiniteSupport :=
  WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hC _ fun n h ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero]

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end

section

namespace WeilConjectures.CurveTrace

theorem _root_.WeilConjectures.CurveTrace.finsum_negOnePow_shift_succ {A : Type*} [AddCommGroup A] (u : ℤ → A) :
    (∑ᶠ q : ℤ, (q.negOnePow : ℤ) • u (q + 1)) =
      -(∑ᶠ q : ℤ, (q.negOnePow : ℤ) • u q) := by
  have hs := finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    (f := fun q : ℤ => (q.negOnePow : ℤ) • u q)
  simp only [Equiv.coe_addRight, Int.negOnePow_succ, Units.val_neg, neg_smul] at hs
  rw [finsum_neg_distrib] at hs
  simpa only [neg_neg] using congrArg (fun a : A => -a) hs

end WeilConjectures.CurveTrace

end

section

noncomputable section

open LinearMap

namespace WeilConjectures.CurveTrace

variable {R A B C : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
  [AddCommGroup C] [Module R C] [Module.Finite R C] [Module.Projective R C]

theorem _root_.WeilConjectures.CurveTrace.hsTrace_eq_diagonal_blocks (i : A →ₗ[R] B) (p : B →ₗ[R] A)
    (j : C →ₗ[R] B) (q : B →ₗ[R] C)
    (hid : i.comp p + j.comp q = LinearMap.id) (b : B →ₗ[R] B) :
    WeilConjectures.CurveTrace.hsTrace b = WeilConjectures.CurveTrace.hsTrace ((p.comp b).comp i) + WeilConjectures.CurveTrace.hsTrace ((q.comp b).comp j) := by
  have hb : b = (b.comp i).comp p + (b.comp j).comp q := by
    calc
      b = b.comp (i.comp p + j.comp q) := by rw [hid, comp_id]
      _ = b.comp (i.comp p) + b.comp (j.comp q) := comp_add _ _ _
      _ = (b.comp i).comp p + (b.comp j).comp q := by rw [comp_assoc, comp_assoc]
  conv_lhs => rw [hb]
  rw [WeilConjectures.CurveTrace.hsTrace_add, WeilConjectures.CurveTrace.hsTrace_comp_comm p (b.comp i), WeilConjectures.CurveTrace.hsTrace_comp_comm q (b.comp j)]
  rfl

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}
  {f : K ⟶ L} {u : End (mappingCone f)} {a : End K} {b : End L}
  [∀ q, Module.Finite R (K.X q)] [∀ q, Module.Projective R (K.X q)]
  [∀ q, Module.Finite R (L.X q)] [∀ q, Module.Projective R (L.X q)]

theorem _root_.WeilConjectures.CurveTrace.mappingCone_degreeTrace_of_diagonals (h : WeilConjectures.CurveTrace.ConeMapDiagonals f f u a b) (q : ℤ) :
    WeilConjectures.CurveTrace.degTrace u q = WeilConjectures.CurveTrace.degTrace a (q + 1) + WeilConjectures.CurveTrace.degTrace b q := by
  let i := ((mappingCone.inl f).v (q + 1) q (by omega)).hom
  let p := ((mappingCone.fst f).1.v q (q + 1) rfl).hom
  let j := ((mappingCone.inr f).f q).hom
  let s := ((mappingCone.snd f).v q q (add_zero q)).hom
  have hid : i.comp p + j.comp s = LinearMap.id := by
    have ht := congrArg ModuleCat.Hom.hom (mappingCone.id_X f q (q + 1) rfl)
    simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id] using ht
  have hl : (p.comp (u.f q).hom).comp i = (a.f (q + 1)).hom := by
    have ht : (mappingCone.inl f).v (q + 1) q (by omega) ≫ u.f q ≫
        (mappingCone.fst f).1.v q (q + 1) rfl = a.f (q + 1) := by
      rw [h.fst q, mappingCone.inl_v_fst_v_assoc]
    exact congrArg ModuleCat.Hom.hom ht
  have hr : (s.comp (u.f q).hom).comp j = (b.f q).hom := by
    have he := congrArg (fun z => z.f q) h.inr
    simp only [comp_f] at he
    have ht : (mappingCone.inr f).f q ≫ u.f q ≫
        (mappingCone.snd f).v q q (add_zero q) = b.f q := by
      rw [← Category.assoc, he, Category.assoc, mappingCone.inr_f_snd_v, Category.comp_id]
    exact congrArg ModuleCat.Hom.hom ht
  change WeilConjectures.CurveTrace.hsTrace (u.f q).hom = WeilConjectures.CurveTrace.hsTrace (a.f (q + 1)).hom + WeilConjectures.CurveTrace.hsTrace (b.f q).hom
  rw [WeilConjectures.CurveTrace.hsTrace_eq_diagonal_blocks i p j s hid, hl, hr]

theorem _root_.solution (h : WeilConjectures.CurveTrace.ConeMapDiagonals f f u a b)
    (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L) : WeilConjectures.CurveTrace.altTrace u = WeilConjectures.CurveTrace.altTrace b - WeilConjectures.CurveTrace.altTrace a := by
  have hraw : (fun q => WeilConjectures.CurveTrace.degTrace a q).HasFiniteSupport :=
    WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hK _ fun q hs => by
      let : Subsingleton (K.X q) := hs
      exact WeilConjectures.CurveTrace.hsTrace_of_subsingleton _
  have hshift : (fun q => (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace a (q + 1)).HasFiniteSupport :=
    WeilConjectures.CurveTrace.hasFiniteSupport_negOnePow_zsmul
      (hraw.fun_comp_of_injective (g := fun q : ℤ => q + 1) (Equiv.addRight (1 : ℤ)).injective)
  calc
    WeilConjectures.CurveTrace.altTrace u = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) • (WeilConjectures.CurveTrace.degTrace a (q + 1) + WeilConjectures.CurveTrace.degTrace b q) :=
      finsum_congr fun q => congrArg ((q.negOnePow : ℤ) • ·)
        (WeilConjectures.CurveTrace.mappingCone_degreeTrace_of_diagonals h q)
    _ = (∑ᶠ q : ℤ, (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace a (q + 1)) + WeilConjectures.CurveTrace.altTrace b := by
      simp only [smul_add]
      exact finsum_add_distrib hshift (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace hL b)
    _ = -WeilConjectures.CurveTrace.altTrace a + WeilConjectures.CurveTrace.altTrace b := by rw [WeilConjectures.CurveTrace.finsum_negOnePow_shift_succ]; rfl
    _ = WeilConjectures.CurveTrace.altTrace b - WeilConjectures.CurveTrace.altTrace a := by abel

end WeilConjectures.CurveTrace

end

end
