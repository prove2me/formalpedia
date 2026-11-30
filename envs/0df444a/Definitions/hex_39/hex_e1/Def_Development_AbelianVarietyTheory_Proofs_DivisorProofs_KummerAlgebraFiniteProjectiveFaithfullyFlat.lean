-- Prove2me | Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:22:42.25952+00:00
-- url     : https://prove2.me/theorems/39e187e2-f2d0-527d-bae0-df5a6f54f59a
-- title:
--   Kummer Algebra Finite Projective Faithfully Flat
-- statement:
--   Definitions and structural lemmas for Kummer Algebra Finite Projective Faithfully Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlat.lean

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Theorems.hex_f9.hex_eb.Thm_GlobalTheory_KummerAlg_prod_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KummerAlg
open MvPolynomial
theorem smul_comm_of_invertible {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L]
    [Module.Invertible B L] (ψ : L →ₗ[B] B) (e ℓ : L) : ψ e • ℓ = ψ ℓ • e := by
  let T : L ⊗[B] L →ₗ[B] L := TensorProduct.lift ((LinearMap.lsmul B L).compl₁₂ ψ LinearMap.id)
  have h := congrArg T (Module.Invertible.tmul_comm (R := B) (m₁ := e) (m₂ := ℓ))
  simpa [T] using h
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}
def intersection_update_fsHerm_neg_one (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L) : L →ₗ[B] B :=
  φ.toLinearMap (fun _ => e) 0
theorem position_apply (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e ℓ : L) :
    intersection_update_fsHerm_neg_one φ e ℓ = φ (Function.update (fun _ => e) 0 ℓ) := rfl
theorem position_self (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L) :
    intersection_update_fsHerm_neg_one φ e e = φ (fun _ => e) := by
  rw [position_apply, Function.update_eq_self]
theorem pow_mul_eq_mul_prod_position [Module.Invertible B L]
    (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L) (ℓ : Fin (q + 1) → L) :
    φ (fun _ => e) ^ (q + 1) * φ ℓ = φ (fun _ => e) * ∏ i, intersection_update_fsHerm_neg_one φ e (ℓ i) := by
  have h1 : φ (fun i => φ (fun _ => e) • ℓ i) = φ (fun _ => e) ^ (q + 1) * φ ℓ := by
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h2 : φ (fun i => intersection_update_fsHerm_neg_one φ e (ℓ i) • e) = (∏ i, intersection_update_fsHerm_neg_one φ e (ℓ i)) * φ (fun _ => e) := by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  have h3 : (fun i => φ (fun _ => e) • ℓ i) = (fun i => intersection_update_fsHerm_neg_one φ e (ℓ i) • e) := by
    funext i
    rw [← position_self φ e]
    exact smul_comm_of_invertible (intersection_update_fsHerm_neg_one φ e) e (ℓ i)
  rw [← h1, h3, h2, mul_comm]
theorem algebraMap_mul_gen (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e ℓ : L) :
    algebraMap B (Alg φ) (φ (fun _ => e)) * gen φ ℓ =
      algebraMap B (Alg φ) (intersection_update_fsHerm_neg_one φ e ℓ) * gen φ e := by
  have hA := prod_gen φ (fun _ => e)
  have hB := prod_gen φ (Function.update (fun _ => e) 0 ℓ)
  rw [Fin.prod_univ_succ] at hA hB
  simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
    Function.update_of_ne] at hB
  rw [position_apply, ← hB, ← hA]
  ring
end GlobalTheory.KummerAlg
namespace GlobalTheory.KummerAlg
open MvPolynomial
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}
theorem algHom_ext_of_isUnit (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L)
    {R : Type} [CommRing R] [Algebra B R] (hu : IsUnit (algebraMap B R (φ (fun _ => e))))
    {g₁ g₂ : Alg φ →ₐ[B] R} (h : g₁ (gen φ e) = g₂ (gen φ e)) : g₁ = g₂ := by
  refine Ideal.Quotient.algHom_ext B (MvPolynomial.algHom_ext fun ℓ => ?_)
  change g₁ (gen φ ℓ) = g₂ (gen φ ℓ)
  have k₁ := congrArg g₁ (algebraMap_mul_gen φ e ℓ)
  have k₂ := congrArg g₂ (algebraMap_mul_gen φ e ℓ)
  simp only [map_mul, AlgHom.commutes] at k₁ k₂
  apply hu.mul_left_cancel
  rw [k₁, k₂, h]
def liftRoot [Module.Invertible B L] (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L)
    {R : Type} [CommRing R] [Algebra B R] (hu : IsUnit (algebraMap B R (φ (fun _ => e))))
    (x : R) (hx : x ^ (q + 1) = algebraMap B R (φ (fun _ => e))) : Alg φ →ₐ[B] R :=
  Ideal.Quotient.liftₐ (ideal φ)
    (MvPolynomial.aeval fun ℓ => algebraMap B R (intersection_update_fsHerm_neg_one φ e ℓ) * ↑hu.unit⁻¹ * x) <| by
    intro a ha
    have hle : ideal φ ≤ RingHom.ker (MvPolynomial.aeval (R := B) fun ℓ : L =>
        algebraMap B R (intersection_update_fsHerm_neg_one φ e ℓ) * ↑hu.unit⁻¹ * x) := ?_
    · exact hle ha
    refine Ideal.span_le.2 ?_
    rintro r ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨c, a⟩, rfl⟩) | ⟨ℓ, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, aeval_X, map_add]
      ring
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, aeval_X, aeval_C, map_smul, smul_eq_mul]
      ring
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_prod, aeval_X, aeval_C]
      rw [sub_eq_zero, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hx]
      have key := congrArg (algebraMap B R) (pow_mul_eq_mul_prod_position φ e ℓ)
      simp only [map_mul, map_pow, map_prod] at key
      set u := hu.unit
      have hu' : (u : R) = algebraMap B R (φ (fun _ => e)) := rfl
      rw [← hu'] at key ⊢
      have hv : (↑u⁻¹ : R) ^ (q + 1) * (u : R) ^ (q + 1) = 1 := by
        rw [← mul_pow, Units.inv_mul, one_pow]
      apply (u ^ (q + 1)).isUnit.mul_right_cancel
      rw [Units.val_pow_eq_pow_val]
      calc (∏ i, algebraMap B R (intersection_update_fsHerm_neg_one φ e (ℓ i))) * ↑u⁻¹ ^ (q + 1) * ↑u * ↑u ^ (q + 1)
          = (↑u * ∏ i, algebraMap B R (intersection_update_fsHerm_neg_one φ e (ℓ i))) * (↑u⁻¹ ^ (q + 1) * ↑u ^ (q + 1)) := by ring
        _ = algebraMap B R (φ ℓ) * ↑u ^ (q + 1) := by rw [hv, mul_one, ← key]; ring
theorem liftRoot_gen [Module.Invertible B L] (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B)
    (e : L) {R : Type} [CommRing R] [Algebra B R] (hu : IsUnit (algebraMap B R (φ (fun _ => e))))
    (x : R) (hx : x ^ (q + 1) = algebraMap B R (φ (fun _ => e))) :
    liftRoot φ e hu x hx (gen φ e) = x := by
  have h0 : liftRoot φ e hu x hx (gen φ e) =
      MvPolynomial.aeval (fun ℓ => algebraMap B R (intersection_update_fsHerm_neg_one φ e ℓ) * ↑hu.unit⁻¹ * x) (X e) := rfl
  rw [h0, aeval_X, position_self]
  have : algebraMap B R (φ (fun _ => e)) * ↑hu.unit⁻¹ = 1 := by
    exact hu.mul_val_inv
  rw [this, one_mul]
end GlobalTheory.KummerAlg
namespace GlobalTheory.KummerAlg
open MvPolynomial
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}
def awayEquiv [Module.Invertible B L] (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L) :
    Localization.Away (φ (fun _ => e)) ⊗[B] Alg φ ≃ₐ[Localization.Away (φ (fun _ => e))]
      AdjoinRoot (Polynomial.X ^ (q + 1) - Polynomial.C
        (algebraMap B (Localization.Away (φ (fun _ => e))) (φ (fun _ => e)))) := by
  set f := φ (fun _ => e)
  set Bf := Localization.Away f
  set P : Polynomial Bf := Polynomial.X ^ (q + 1) - Polynomial.C (algebraMap B Bf f)
  set A := AdjoinRoot P
  set T := Bf ⊗[B] Alg φ
  have hfu : IsUnit (algebraMap B Bf f) := IsLocalization.Away.algebraMap_isUnit f
  have huA : IsUnit (algebraMap B A f) := by
    rw [IsScalarTower.algebraMap_apply B Bf A]; exact hfu.map _
  have huT : IsUnit (algebraMap B T f) := by
    rw [IsScalarTower.algebraMap_apply B Bf T]; exact hfu.map _
  have hxA : AdjoinRoot.root P ^ (q + 1) = algebraMap B A f := by
    have h := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    rw [IsScalarTower.algebraMap_apply B Bf A]
    exact sub_eq_zero.1 h
  have hxT : P.eval₂ (algebraMap Bf T) ((1 : Bf) ⊗ₜ[B] gen φ e : T) = 0 := by
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [sub_eq_zero, Algebra.TensorProduct.tmul_pow, one_pow, ← IsScalarTower.algebraMap_apply,
      ← Algebra.TensorProduct.includeRight.commutes]
    congr 1
    have := prod_gen φ (fun _ => e)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  let fwd : T →ₐ[Bf] A := Algebra.TensorProduct.lift (Algebra.ofId Bf A)
    (liftRoot φ e huA (AdjoinRoot.root P) hxA) (fun _ _ => Commute.all _ _)
  let bwd : A →ₐ[Bf] T := AdjoinRoot.liftAlgHom P (Algebra.ofId Bf T) ((1 : Bf) ⊗ₜ[B] gen φ e) hxT
  have hf : fwd ((1 : Bf) ⊗ₜ[B] gen φ e) = AdjoinRoot.root P := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact liftRoot_gen φ e huA _ hxA
  have hb : bwd (AdjoinRoot.root P) = (1 : Bf) ⊗ₜ[B] gen φ e := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · exact AdjoinRoot.algHom_ext (by simp only [AlgHom.comp_apply, hb, hf, AlgHom.id_apply])
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
    exact algHom_ext_of_isUnit φ e huT (by
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply,
        hf, hb, AlgHom.id_apply])
end GlobalTheory.KummerAlg
namespace GlobalTheory.KummerAlg
end GlobalTheory.KummerAlg


