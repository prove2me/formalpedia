-- Prove2me | Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:58:32.990243+00:00
-- url     : https://prove2.me/theorems/d554dee3-b38a-4db0-a239-b26c656b3990
-- title:
--   Exists Proper Integral Model
-- statement:
--   Definitions and structural lemmas for Exists Proper Integral Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] (o : Type) [CommRing o] [Algebra o Ω] {κ : Type} (x : κ → Ω)
def coordSpan : Submodule o Ω := Submodule.span o (Set.range x)
def rees : Subalgebra o (Polynomial Ω) where
  carrier := {f | ∀ i, f.coeff i ∈ coordSpan o x ^ i}
  mul_mem' := by
    intro f g hf hg i
    rw [Set.mem_setOf_eq] at hf hg
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij, pow_add]
    exact Submodule.mul_mem_mul (hf _) (hg _)
  add_mem' := by
    intro f g hf hg i
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hf i) (hg i)
  algebraMap_mem' := by
    intro r i
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      rw [pow_zero]
      exact Submodule.algebraMap_mem r
    · exact Submodule.zero_mem _
def grading (n : ℕ) : Submodule o (rees o x) where
  carrier := {f | ∀ i, i ≠ n → (f : (Polynomial Ω)).coeff i = 0}
  add_mem' := by
    intro f g hf hg i hi
    simp [hf i hi, hg i hi]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro r f hf i hi
    have : ((r • f : rees o x) : (Polynomial Ω)) = r • (f : (Polynomial Ω)) := rfl
    rw [this, Polynomial.coeff_smul, hf i hi, smul_zero]
variable {o x}
lemma coe_eq_monomial {n : ℕ} {f : rees o x} (hf : f ∈ grading o x n) :
    (f : (Polynomial Ω)) = Polynomial.monomial n ((f : (Polynomial Ω)).coeff n) := by
  ext i
  rw [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [h]
  · exact hf i (Ne.symm h)
def comp (i : ℕ) (f : rees o x) : grading o x i :=
  ⟨⟨Polynomial.monomial i ((f : (Polynomial Ω)).coeff i), by
      intro k
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · rw [← h]
        exact f.2 _
      · exact Submodule.zero_mem _⟩, by
    intro k hk
    change (Polynomial.monomial i ((f : (Polynomial Ω)).coeff i)).coeff k = 0
    rw [Polynomial.coeff_monomial, if_neg (Ne.symm hk)]⟩
lemma coeff_coeAddMonoidHom (y : DirectSum ℕ fun i => grading o x i) (n : ℕ) :
    ((DirectSum.coeAddMonoidHom (grading o x) y : rees o x) : (Polynomial Ω)).coeff n =
      ((y n : rees o x) : (Polynomial Ω)).coeff n := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : i = n
    · subst h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), a.2 n (Ne.symm h)]
      simp
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply]
    simp only [AddMemClass.coe_add, Subalgebra.coe_add, Polynomial.coeff_add, ha, hb]
lemma bijective_coeAddMonoidHom :
    Function.Bijective (DirectSum.coeAddMonoidHom (grading o x)) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    refine DFinsupp.ext fun n => ?_
    refine Subtype.ext (Subtype.ext ?_)
    have h1 := coeff_coeAddMonoidHom y n
    rw [hy] at h1
    rw [coe_eq_monomial (y n).2, ← h1]
    simp
  · intro f
    refine ⟨∑ i ∈ (f : (Polynomial Ω)).support, DirectSum.of (fun i => grading o x i) i (comp i f), ?_⟩
    rw [map_sum]
    refine Subtype.ext ?_
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [AddSubmonoidClass.coe_finset_sum]
    exact (Polynomial.as_sum_support (f : (Polynomial Ω))).symm
instance gradedRing : GradedRing (grading o x) where
  one_mem := by
    intro i hi
    change (1 : (Polynomial Ω)).coeff i = 0
    rw [Polynomial.coeff_one, if_neg hi]
  mul_mem := by
    intro i j a b ha hb k hk
    change ((a : (Polynomial Ω)) * (b : (Polynomial Ω))).coeff k = 0
    rw [coe_eq_monomial ha, coe_eq_monomial hb, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_monomial, if_neg (Ne.symm hk)]
  decompose' := (Equiv.ofBijective _ bijective_coeAddMonoidHom).symm
  left_inv := (Equiv.ofBijective _ bijective_coeAddMonoidHom).apply_symm_apply
  right_inv := (Equiv.ofBijective _ bijective_coeAddMonoidHom).symm_apply_apply
end GlobalTheory.CompanionTheory.Ar.ClSch
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
def ev : rees o x →+* Ω :=
  (Polynomial.evalRingHom (1 : Ω)).comp (rees o x).val.toRingHom
lemma ev_apply (f : rees o x) : ev f = (f : Polynomial Ω).eval 1 := rfl
def coord (c : κ) : rees o x :=
  ⟨Polynomial.monomial 1 (x c), by
    intro k
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rw [pow_one]
      exact Submodule.subset_span ⟨c, rfl⟩
    · exact Submodule.zero_mem _⟩
lemma coord_mem (c : κ) : coord (o := o) (x := x) c ∈ grading o x 1 := by
  intro i hi
  change (Polynomial.monomial 1 (x c)).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
lemma ev_coord (c : κ) : ev (coord (o := o) (x := x) c) = x c := by
  rw [ev_apply]
  change (Polynomial.monomial 1 (x c)).eval 1 = x c
  simp
def locVal (g : rees o x) (hu : IsUnit (ev g)) : Localization.Away g →+* Ω :=
  IsLocalization.Away.lift g hu
def chartVal (g : rees o x) (hu : IsUnit (ev g)) : Away (grading o x) g →+* Ω :=
  (locVal g hu).comp (algebraMap _ _)
lemma unit_coord {c : κ} (hc : x c ≠ 0) : IsUnit (ev (coord (o := o) (x := x) c)) := by
  rw [ev_coord]
  exact hc.isUnit
lemma algebraMap_mem_grading (r : o) : algebraMap o (rees o x) r ∈ grading o x 0 := by
  intro i hi
  change (algebraMap o (Polynomial Ω) r).coeff i = 0
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C, if_neg hi]
lemma adjoin_coord_eq_top :
    Algebra.adjoin (grading o x 0) (Set.range fun c => coord (o := o) (x := x) c) = ⊤ := by
  set S := Algebra.adjoin (grading o x 0) (Set.range fun c => coord (o := o) (x := x) c) with hS
  let S' : Subring (Polynomial Ω) := S.toSubring.map (rees o x).val.toRingHom
  have hS' : ∀ s ∈ S, (s : Polynomial Ω) ∈ S' := fun s hs => ⟨s, hs, rfl⟩
  have hC : ∀ r : o, Polynomial.C (algebraMap o Ω r) ∈ S' := by
    intro r
    have h := hS' (algebraMap o (rees o x) r) (by
      have : algebraMap o (rees o x) r =
          algebraMap (grading o x 0) (rees o x) ⟨_, algebraMap_mem_grading r⟩ := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ _)
    exact h
  have hV : ∀ w ∈ coordSpan o x, Polynomial.monomial 1 w ∈ S' := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact hS' (coord j) (Algebra.subset_adjoin ⟨j, rfl⟩)
    | zero => simpa using zero_mem S'
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      have : Polynomial.monomial 1 (r • a) =
          Polynomial.C (algebraMap o Ω r) * Polynomial.monomial 1 a := by
        rw [Algebra.smul_def, Polynomial.C_mul_monomial]
      rw [this]
      exact mul_mem (hC r) ha
  have hM : ∀ (n : ℕ) (v : Ω), v ∈ coordSpan o x ^ n → Polynomial.monomial n v ∈ S' := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [pow_zero, Submodule.mem_one] at hv
      obtain ⟨r, rfl⟩ := hv
      simpa using hC r
    | succ n ih =>
      intro v hv
      rw [pow_succ] at hv
      induction hv using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have : Polynomial.monomial (n + 1) (a * b) =
            Polynomial.monomial n a * Polynomial.monomial 1 b := by
          rw [Polynomial.monomial_mul_monomial]
        rw [this]
        exact mul_mem (ih a ha) (hV b hb)
      | add a _ b _ ha hb =>
        rw [map_add]
        exact add_mem ha hb
  rw [eq_top_iff]
  intro f _
  have hf : (f : Polynomial Ω) ∈ S' := by
    rw [Polynomial.as_sum_support (f : Polynomial Ω)]
    exact sum_mem fun i _ => hM i _ (f.2 i)
  obtain ⟨s, hs, hsf⟩ := hf
  have : s = f := Subtype.ext hsf
  exact this ▸ hs
def zeroMap : o →+* grading o x 0 where
  toFun r := ⟨algebraMap o (rees o x) r, algebraMap_mem_grading r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
end GlobalTheory.CompanionTheory.Ar.ClSch
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
end GlobalTheory.CompanionTheory.Ar.ClSch
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
end GlobalTheory.CompanionTheory.Ar.ClSch
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
instance finiteType_grading [Finite κ] : Algebra.FiniteType (grading o x 0) (rees o x) :=
  ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, adjoin_coord_eq_top⟩⟩
end GlobalTheory.CompanionTheory.Ar.ClSch
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits ClSch HomogeneousLocalization
end GlobalTheory.CompanionTheory.Ar


