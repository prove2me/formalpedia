-- Prove2me | Definitions.hex_cc.hex_ca.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleyHamiltonSymmetric
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleyHamiltonSymmetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:43.330898+00:00
-- url     : https://prove2.me/theorems/ccca7c49-5a8e-56da-9a0d-951808951a0a
-- title:
--   Cayley Hamilton Symmetric
-- statement:
--   Definitions and structural lemmas for Cayley Hamilton Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CayleyHamiltonSymmetric.lean

import Mathlib
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.CayleyHamiltonSymmetric.Full :
    {H K : Type} → [inst : Group H] → [inst_1 : CommRing K] → {n : ℕ} → (H →* GL (Fin n) K) → Prop :=
    fun {H K : Type} [Group H] [CommRing K] {n : ℕ} (ρ : H →* GL (Fin n) K) ↦
      Submodule.span K (Set.range (⇑(UpperTheory.V.W.mat ρ) : H → Matrix (Fin n) (Fin n) K)) = ⊤
noncomputable section
namespace UpperTheory.Reformulated.B.CayleyHamiltonSymmetric
open MonoidAlgebra UpperTheory.V.W
section Tens
variable {G : Type} [Group G] {n : ℕ} {B B' : Type} [CommRing B] [CommRing B']
def tens (y : Fin n → MonoidAlgebra B G) : MonoidAlgebra B (Fin n → G) :=
  .ofCoeff (Finsupp.onFinset (Fintype.piFinset fun i => (y i).coeff.support)
    (fun g => ∏ i, (y i).coeff (g i)) (fun g h => by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finsupp.mem_support_iff]
      exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)))
omit [Group G] in
lemma coeff_tens (y : Fin n → MonoidAlgebra B G) (g : Fin n → G) :
    (tens y).coeff g = ∏ i, (y i).coeff (g i) := rfl
lemma tens_mul (y z : Fin n → MonoidAlgebra B G) : tens (y * z) = tens y * tens z := by
  ext g
  rw [coeff_mul_apply_left, Finsupp.sum_of_support_subset (tens y).coeff
    (s := Fintype.piFinset fun i => (y i).coeff.support)
    (fun g hg => Fintype.mem_piFinset.2 fun i => Finsupp.mem_support_iff.2 fun h0 =>
      Finsupp.mem_support_iff.1 hg (Finset.prod_eq_zero (Finset.mem_univ i) h0)) _ (by simp)]
  simp only [coeff_tens, Pi.mul_apply, coeff_mul_apply_left, Finsupp.sum, Finset.prod_univ_sum,
    Finset.prod_mul_distrib, Pi.inv_apply]
lemma tens_one : tens (1 : Fin n → MonoidAlgebra B G) = 1 := by
  classical
  ext g
  simp only [coeff_tens, Pi.one_apply, one_def, coeff_single_apply, Finset.prod_ite_zero,
    Finset.mem_univ, forall_const, Finset.prod_const_one, funext_iff]
omit [Group G] in
lemma coeff_tens_update (y : Fin n → MonoidAlgebra B G) (i : Fin n) (a : MonoidAlgebra B G)
    (g : Fin n → G) : (tens (Function.update y i a)).coeff g =
      a.coeff (g i) * ∏ j ∈ Finset.univ.erase i, (y j).coeff (g j) := by
  rw [coeff_tens, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
lemma tens_update_add (y : Fin n → MonoidAlgebra B G) (i : Fin n) (a b : MonoidAlgebra B G) :
    tens (Function.update y i (a + b)) = tens (Function.update y i a) + tens (Function.update y i b) := by
  ext g
  simp only [coeff_tens_update, coeff_add, Finsupp.add_apply, add_mul]
lemma tens_update_smul (y : Fin n → MonoidAlgebra B G) (i : Fin n) (c : B) (a : MonoidAlgebra B G) :
    tens (Function.update y i (c • a)) = c • tens (Function.update y i a) := by
  ext g
  simp only [coeff_tens_update, coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
lemma tens_update_mul (y : Fin n → MonoidAlgebra B G) (i : Fin n) (a b : MonoidAlgebra B G) :
    tens (Function.update y i (a * b)) = tens (Function.update y i a) * tens (Function.update 1 i b) := by
  rw [← tens_mul, ← Function.update_mul, mul_one]
def intersection_update_fsHerm_neg_one (i : Fin n) : MonoidAlgebra B G →ₐ[B] MonoidAlgebra B (Fin n → G) :=
  AlgHom.ofLinearMap
    { toFun := fun a => tens (Function.update 1 i a)
      map_add' := tens_update_add 1 i
      map_smul' := tens_update_smul 1 i }
    (by change tens (Function.update 1 i 1) = 1; rw [Function.update_one, tens_one])
    (tens_update_mul 1 i)
def Sym (z : MonoidAlgebra B (Fin n → G)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (g : Fin n → G), z.coeff (g ∘ σ) = z.coeff g
omit [Group G] in
lemma Sym.map {z : MonoidAlgebra B (Fin n → G)} (h : Sym z) (f : B →+ B') :
    Sym (MonoidAlgebra.map f z) := fun σ g => by
  simp only [coeff_map, Finsupp.mapRange_apply, h σ g]
def typ (g : Fin n → G) : G →₀ ℕ := ∑ i, Finsupp.single (g i) 1
def gam (B : Type) [CommRing B] (S : Finset G) : MonoidAlgebra (MvPolynomial G B) G :=
  ∑ g ∈ S, single g (MvPolynomial.X g)
end Tens
section Homog
variable {σ B : Type} [CommRing B]
end Homog
section Phi
variable {A G : Type} [CommRing A] [Group G] {n : ℕ}
def phi (c : (Fin n → G) → A) (B : Type) [CommRing B] [Algebra A B] :
    MonoidAlgebra B (Fin n → G) →ₗ[B] B :=
  (Finsupp.linearCombination B fun g => algebraMap A B (c g)) ∘ₗ (coeffLinearEquiv B).toLinearMap
end Phi
section Theta
variable {H B B' : Type} [Monoid H] [CommRing B] [CommRing B'] [Algebra B B']
def theta (η : B' →ₐ[B] MonoidAlgebra B H) : MonoidAlgebra B' H →+ MonoidAlgebra B H :=
  (Finsupp.liftAddHom fun g => (AddMonoidHom.mulLeft (single g (1 : B))).comp (η : B' →+ _)).comp
    coeffAddEquiv.toAddMonoidHom
end Theta
section CH
variable {A G : Type} [CommRing A] [Group G] {n : ℕ} {D : GDet n A G} {c : (Fin n → G) → A}
end CH
section LocalCohomologySetup
variable {A G : Type} [CommRing A] [Group G] {n : ℕ}
open Polynomial in
def lin {B : Type} [CommRing B] (x : MonoidAlgebra B G) : MonoidAlgebra B[X] G :=
  single 1 X - mapRingHom G C x
open Polynomial in
def pc (n : ℕ) {B : Type} [CommRing B] (x : MonoidAlgebra B G) (j : ℕ) : MonoidAlgebra B (Fin n → G) :=
  MonoidAlgebra.map (lcoeff B j : B[X] →+ B) (tens fun _ => lin x)
variable {B : Type} [CommRing B]
variable [Algebra A B] {D : GDet n A G} {c : (Fin n → G) → A}
end LocalCohomologySetup
section MatrixLaw
variable {A : Type} [CommRing A] {n : ℕ}
end MatrixLaw
section Units
open Matrix
variable {A k S : Type} [CommRing A] [Field k] [Algebra A k] [Ring S] [Algebra A S] {n : ℕ}
end Units
section Main
variable {A k G : Type} [CommRing A] [Group G] {n : ℕ}
def kerB (D : GDet n A G) (B : Type) [CommRing B] [Algebra A B] : Ideal (MonoidAlgebra B G) where
  carrier := {w | ∀ m r, D.D B (m + r * w) = D.D B m}
  zero_mem' := fun m r => by rw [mul_zero, add_zero]
  add_mem' := fun ha hb m r => by rw [mul_add, ← add_assoc, hb, ha]
  smul_mem' := fun c x hx m r => by rw [smul_eq_mul, ← mul_assoc, hx]
lemma kerB_mul (D : GDet n A G) {B : Type} [CommRing B] [Algebra A B] {w : MonoidAlgebra B G}
    (hw : w ∈ kerB D B) (s : MonoidAlgebra B G) : w * s ∈ kerB D B := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add]; exact add_mem ha hb
  | single g b =>
    intro m r
    have e1 : m = m * single g⁻¹ 1 * single g 1 := by
      rw [mul_assoc, single_mul_single, inv_mul_cancel, mul_one, ← one_def, mul_one]
    have e2 : m + r * (w * single g b) = (m * single g⁻¹ 1 + (b • r) * w) * single g 1 := by
      rw [add_mul, ← e1, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, smul_single', mul_one, mul_assoc]
    rw [e2, map_mul, hw, ← map_mul, ← e1]
def ker (D : GDet n A G) : Ideal (MonoidAlgebra A G) where
  carrier := {y | ∀ (B : Type) [CommRing B] [Algebra A B], mapRingHom G (algebraMap A B) y ∈ kerB D B}
  zero_mem' := fun B _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun ha hb B _ _ => by rw [map_add]; exact add_mem (ha B) (hb B)
  smul_mem' := fun c x hx B _ _ => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ (hx B)
instance (D : GDet n A G) : (ker D).IsTwoSided :=
  ⟨fun s h B _ _ => by rw [map_mul]; exact kerB_mul D (h B) _⟩
end Main
section Final
variable {A k G : Type} [CommRing A] [Group G] {n : ℕ}
end Final
end UpperTheory.Reformulated.B.CayleyHamiltonSymmetric
end


