-- Prove2me | solution 1 for SimpleOmega94.laurent_ext_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:35:02.821999+00:00
-- url     : https://prove2.me/submissions/a8e03cd9-76a0-4898-9cba-5670a0e43478

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

noncomputable section

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.LaurentExtVal

/-! ## Section 0: Coordinate tensor algebra and restrictions -/

private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

private def addCoord {A : Type} [Zero A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

private def diagCoord (A : Type) [Zero A] [One A] (d q : ℕ) : (∀ _ : Fin d, Fin q) → A :=
  fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0

private def closeCoord {A : Type} [CommSemiring A] {d m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → A)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → A) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → A :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

private lemma kronPowCoord_zero {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) :
    kronPowCoord c 0 = fun _ => 1 := rfl

private lemma kronPowCoord_succ {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    kronPowCoord c (m + 1) = kronCoord (kronPowCoord c m) c := rfl

private lemma map_kronCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (kronCoord c₁ c₂ idx)) = kronCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx; simp [kronCoord, map_mul]

private lemma map_kronPowCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    (fun idx => f (kronPowCoord c m idx)) = kronPowCoord (fun idx => f (c idx)) m := by
  induction m with
  | zero => funext idx; simp [kronPowCoord_zero]
  | succ m ih =>
    funext idx
    change f (kronCoord (kronPowCoord c m) c idx) =
      kronCoord (kronPowCoord (fun i => f (c i)) m) (fun i => f (c i)) idx
    simp only [kronCoord, map_mul]
    rw [← congrFun ih]

private lemma map_addCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (addCoord c₁ c₂ idx)) = addCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx
  simp only [addCoord]
  split_ifs <;> simp

private lemma kronCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] {k : ℕ}
    {n₁ n₂ : Fin k → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    ∃ idx, kronCoord c₁ c₂ idx ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  refine ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), ?_⟩
  simp [kronCoord, mul_ne_zero hi₁ hi₂]

private lemma kronPowCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] [Nontrivial A]
    {k : ℕ} {dims : Fin k → ℕ} {c : (∀ s, Fin (dims s)) → A}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    ∃ idx, kronPowCoord c m idx ≠ 0 := by
  induction m with
  | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, one_ne_zero⟩
  | succ m ih => exact kronCoord_ne_zero ih hc

/-- Coordinate matrix restriction over a subset `S ⊆ A`. -/
private def CoordRestrictOver {A : Type} [CommSemiring A] (S : Set A) {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → A,
    (∀ s i j, M s i j ∈ S) ∧
    ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)

private lemma coordRestrictOver_refl {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) : CoordRestrictOver S c c := by
  refine ⟨fun s i j => if i = j then 1 else 0, fun s i j => by dsimp only; split_ifs <;> assumption,
    fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_trans {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A} {c₃ : (∀ s, Fin (n₃ s)) → A}
    (h12 : CoordRestrictOver S c₁ c₂) (h23 : CoordRestrictOver S c₂ c₃) :
    CoordRestrictOver S c₁ c₃ := by
  obtain ⟨M₁, hM₁S, hM₁⟩ := h12
  obtain ⟨M₂, hM₂S, hM₂⟩ := h23
  refine ⟨fun s i k => ∑ j : Fin (n₂ s), M₁ s i j * M₂ s j k, ?_, fun idx₁ => ?_⟩
  · intro s i k
    exact Finset.sum_induction _ (· ∈ S) hadd h0 fun j _ => hmul _ _ (hM₁S s i j) (hM₂S s j k)
  · rw [hM₁ idx₁]
    simp_rw [hM₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₃ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => mul_comm _ _

private lemma coordRestrictOver_of_equiv {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₂ : (∀ s, Fin (n₂ s)) → A) :
    CoordRestrictOver S (fun idx₁ => c₂ (fun s => e s (idx₁ s))) c₂ := by
  refine ⟨fun s i j => if e s i = j then 1 else 0,
    fun s i j => by dsimp only; split_ifs <;> assumption, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_kron {A : Type} [CommSemiring A] {S : Set A}
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ m₁ m₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    {d₁ : (∀ s, Fin (m₁ s)) → A} {d₂ : (∀ s, Fin (m₂ s)) → A}
    (hc : CoordRestrictOver S c₁ c₂) (hd : CoordRestrictOver S d₁ d₂) :
    CoordRestrictOver S (kronCoord c₁ d₁) (kronCoord c₂ d₂) := by
  obtain ⟨M, hMS, hM⟩ := hc
  obtain ⟨N, hNS, hN⟩ := hd
  refine ⟨fun s i j =>
    M s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    N s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun s i j => hmul _ _ (hMS _ _ _) (hNS _ _ _), fun idx₁ => ?_⟩
  simp only [kronCoord, hM, hN, Finset.sum_mul, Finset.mul_sum]
  let eIdx : ((∀ s, Fin (n₂ s)) × (∀ s, Fin (m₂ s))) ≃ (∀ s, Fin (n₂ s * m₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [eIdx, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
    Finset.prod_mul_distrib]
  ring

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx := by
  show (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx
  rw [map_sum, map_sum, Finset.sum_eq_single idx]
  · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, Pi.single_eq_same, Finset.prod_const_one, smul_eq_mul, mul_one]
  · intro j _ hji
    have hex : ∃ s : Fin d, j s ≠ idx s := by
      by_contra hall; push Not at hall; exact hji (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hs₀)]),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordTensor_ext_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)}
    (h : ∀ idx : ∀ s : Fin d, Fin (n s),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₁) =
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₂)) :
    t₁ = t₂ := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  apply B.repr.injective
  ext idx
  have hcoord : ∀ t : PiTensorProduct K (finSpace K n),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t) =
      B.repr t idx := by
    intro t
    have key : ((constantBaseRingEquiv (Fin d) K).toLinearMap ∘ₗ
        PiTensorProduct.map (fun s => LinearMap.proj (idx s))) = B.coord idx := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    simpa [Module.Basis.coord_apply] using LinearMap.congr_fun key t
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma coordTensor_eq_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) :
    t = (coordTensor K n (fun idx =>
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t))).t := by
  apply coordTensor_ext_t; intro idx; rw [tprod_basis_coord]

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall; apply hne
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, hall idx]
    show (0 : K) = (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct K (finSpace K n)))
    rw [map_zero, map_zero]
  · rintro ⟨idx, hidx⟩ h0
    have := tprod_basis_coord c idx
    have h0' : (coordTensor K n c).t = (0 : PiTensorProduct K (finSpace K n)) := h0
    rw [h0', map_zero, map_zero] at this
    exact hidx this.symm

private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      CoordRestrictOver Set.univ c₁ c₂ := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun _ _ _ => trivial, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, _, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨g, ?_⟩
    apply coordTensor_ext_t; intro idx₁
    rw [tprod_basis_coord, hM idx₁]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
        (PiTensorProduct.map g
          (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = _
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (idx₂ s)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_iso_coordTensor {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  let t' : PiTensorProduct K (finSpace K n) := PiTensorProduct.map (fun s => (e s).toLinearMap) X.t
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx =>
    (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t')
  have ht' : t' = (coordTensor K n c).t := coordTensor_eq_t t'
  refine ⟨n, c, ⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, ?_⟩⟩
  · show PiTensorProduct.map (fun s => (e s).symm.toLinearMap) (coordTensor K n c).t = X.t
    rw [← ht']
    dsimp only [t']
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
        (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by funext s; ext v; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  · exact ht'

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s * n₂ s) s →ₗ[K] (finSpace K n₁ s ⊗[K] finSpace K n₂ s) := fun s =>
    { toFun := fun v => ∑ p : Fin (n₁ s) × Fin (n₂ s),
        v (finProdFinEquiv p) • (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, smul_smul] }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s ⊗[K] finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s * n₂ s) s := fun s =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v r => u (finProdFinEquiv.symm r).1 * v (finProdFinEquiv.symm r).2
            map_add' := fun v₁ v₂ => by ext r; simp [mul_add]
            map_smul' := fun a v => by ext r; simp; ring }
        map_add' := fun u₁ u₂ => by ext v r; simp [add_mul]
        map_smul' := fun a u => by ext v r; simp; ring }
  have hfwd_single : ∀ (s : Fin d) (r : Fin (n₁ s * n₂ s)),
      fwd s (Pi.single r (1 : K)) =
        Pi.single (finProdFinEquiv.symm r).1 (1 : K) ⊗ₜ[K]
        Pi.single (finProdFinEquiv.symm r).2 (1 : K) := by
    intro s r
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r)]
    · rw [Equiv.apply_symm_apply, Pi.single_eq_same, one_smul]
    · intro p _ hp
      have hne : finProdFinEquiv p ≠ r := fun h => hp (by rw [← h, Equiv.symm_apply_apply])
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd_single : ∀ (s : Fin d) (a : Fin (n₁ s)) (b : Fin (n₂ s)),
      bwd s (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) =
        Pi.single (finProdFinEquiv (a, b)) (1 : K) := by
    intro s a b; ext r
    simp only [bwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases hr : r = finProdFinEquiv (a, b)
    · subst hr; simp
    · have hne : finProdFinEquiv.symm r ≠ (a, b) := fun hp => hr (by rw [← hp, Equiv.apply_symm_apply])
      rw [if_neg hr]
      by_cases h1 : (finProdFinEquiv.symm r).1 = a
      · have h2 : (finProdFinEquiv.symm r).2 ≠ b := fun h2 => hne (Prod.ext h1 h2)
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  have hinter : ∀ (v₁ : ∀ s, finSpace K n₁ s) (v₂ : ∀ s, finSpace K n₂ s),
      MME.interchange (tprod K v₁) (tprod K v₂) = tprod K (fun s => v₁ s ⊗ₜ[K] v₂ s) := by
    intro v₁ v₂
    show (MME.interchange (tprod K v₁)) (tprod K v₂) = _
    unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  let eIdx : (∀ s, Fin (n₁ s) × Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    Equiv.piCongrRight fun _ => finProdFinEquiv
  let eSplit : (∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s) × Fin (n₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  constructor
  · refine ⟨fwd, ?_⟩
    show PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t =
      MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t
    change PiTensorProduct.map fwd
      (∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _) =
      MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)
    rw [map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      PiTensorProduct.map_tprod, hfwd_single, hinter, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i₂ i₁ => _), ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]
  · refine ⟨bwd, ?_⟩
    show PiTensorProduct.map bwd (MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t) =
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t
    change PiTensorProduct.map bwd
      (MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)) =
      ∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      hinter, PiTensorProduct.map_tprod, hbwd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]

private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s + n₂ s) s →ₗ[K] (finSpace K n₁ s × finSpace K n₂ s) := fun s =>
    { toFun := fun v => (fun i => v ⟨i.1, Nat.lt_add_right _ i.2⟩,
                         fun j => v ⟨n₁ s + j.1, Nat.add_lt_add_left j.2 _⟩)
      map_add' := fun u v => by ext <;> rfl
      map_smul' := fun a v => by ext <;> rfl }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s × finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun p k =>
        if h : k.1 < n₁ s then p.1 ⟨k.1, h⟩
        else p.2 ⟨k.1 - n₁ s, by have hk : k.1 < n₁ s + n₂ s := k.2; omega⟩
      map_add' := fun p q => by ext k; dsimp; split_ifs <;> rfl
      map_smul' := fun a p => by ext k; dsimp; split_ifs <;> rfl }
  have hbwd_eq : PiTensorProduct.map bwd (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t =
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    let t1 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₁ c₁).t
    let t2 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₂ c₂).t
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map bwd (t1 + t2))) = addCoord c₁ c₂ idx
    rw [map_add, map_add, map_add]
    have hL1 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t1)) =
        if h1 : ∀ s, (idx s).1 < n₁ s then c₁ (fun s => ⟨(idx s).1, h1 s⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inl K _ _)
            (∑ j, c₁ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h1 : ∀ s, (idx s).1 < n₁ s
      · rw [dif_pos h1, Finset.sum_eq_single (fun s => ⟨(idx s).1, h1 s⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply, dif_pos (h1 _), Pi.single_eq_same, Finset.prod_const_one, mul_one]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1, h1 s⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [h1 s₀, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h1]
        push Not at h1; obtain ⟨s₀, hs₀⟩ := h1
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inl_apply]
        have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr hs₀
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt]), mul_zero]
    have hL2 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t2)) =
        if h2 : ∀ s, n₁ s ≤ (idx s).1 then
          c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inr K _ _)
            (∑ j, c₂ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · rw [dif_pos h2, Finset.sum_eq_single (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have : ∀ s, ¬ (idx s).1 < n₁ s := fun s => not_lt.mpr (h2 s)
          simp [this]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr (h2 s₀)
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h2]
        push Not at h2; obtain ⟨s₀, hs₀⟩ := h2
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inr_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    rw [hL1, hL2]
    dsimp only [addCoord]
    by_cases h1 : ∀ s, (idx s).1 < n₁ s
    · have h2 : ¬ ∀ s, n₁ s ≤ (idx s).1 := fun h2 =>
        absurd (h1 ⟨0, h0d⟩) (not_lt.mpr (h2 ⟨0, h0d⟩))
      simp [h1, h2]
    · by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · simp [h1, h2]
      · simp [h1, h2]
  have hfwd_bwd : ∀ s, fwd s ∘ₗ bwd s = LinearMap.id := fun s => by
    apply LinearMap.ext; rintro ⟨p1, p2⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  constructor
  · refine ⟨fwd, ?_⟩
    let X := (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    change PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t = X.t
    have hbwd' : PiTensorProduct.map bwd X.t =
        (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := hbwd_eq
    rw [← hbwd']
    have hcomp := LinearMap.congr_fun (PiTensorProduct.map_comp fwd bwd).symm X.t
    have hid : (fun s => fwd s ∘ₗ bwd s) = fun s => LinearMap.id := funext hfwd_bwd
    exact hcomp.trans (by rw [hid, PiTensorProduct.map_id]; rfl)
  · exact ⟨bwd, hbwd_eq⟩

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (coordTensor K (fun _ => q) (diagCoord K d q)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have ht_eq : (MME.TensorObj.diagObj K d q).t =
      (coordTensor K (fun _ => q) (diagCoord K d q)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    show (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ k : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single k (1 : K)))) = _
    rw [map_sum, map_sum]
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx s = idx t
    · rw [if_pos hall, Finset.sum_eq_single (idx s₀)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        refine Finset.prod_eq_one fun s _ => ?_
        rw [hall s s₀, Pi.single_eq_same]
      · intro k _ hk
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hk)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ k := by
        by_contra h; push Not at h; exact hall fun s t => (h s).trans (h t).symm
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Pi.single_eq_of_ne hs])
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq.symm
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq

private lemma oneObj_iso_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => (1 : K))) := by
  have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (MME.TensorObj.diagObj K d 1) := by
    have : MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj K d) =
        MME.TensorQ.toQ (MME.TensorObj.diagObj K d 1) := by
      rw [← MME.TensorQ.toQ_one]; show (1 : MME.TensorQ K d) = ((1 : ℕ) : MME.TensorQ K d); simp
    exact MME.TensorQ.toQ_eq_iff.mp this
  refine MME.TensorObj.Isomorphic.trans h1 ?_
  have h2 := diagObj_eq_coordTensor (K := K) h0d 1
  have hdiag : diagCoord K d 1 = fun _ => (1 : K) := by
    funext idx; simp only [diagCoord]; rw [if_pos (fun s t => Subsingleton.elim _ _)]
  rwa [hdiag] at h2

private lemma kronPow_iso_kronPowCoord {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (m : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) m)
      (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) := by
  induction m with
  | zero => exact oneObj_iso_coordTensor h0d
  | succ m ih =>
    show MME.TensorObj.Isomorphic (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
      (coordTensor K (fun s => n s ^ m * n s) (kronCoord (kronPowCoord c m) c))
    have hk : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
        (MME.TensorObj.kron (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) (coordTensor K n c)) := by
      rw [← MME.TensorQ.toQ_eq_iff, ← MME.TensorQ.toQ_mul, ← MME.TensorQ.toQ_mul,
        MME.TensorQ.toQ_eq_iff.mpr ih]
    exact MME.TensorObj.Isomorphic.trans hk (coordTensor_kron_iso (kronPowCoord c m) c)

private lemma coordTensor_smul_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (a : K) (ha : a ≠ 0) (c : (∀ s, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic (coordTensor K n (fun idx => a * c idx)) (coordTensor K n c) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have hfwd : CoordRestrictOver Set.univ (fun idx => a * c idx) c := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ, mul_comm]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd : CoordRestrictOver Set.univ c (fun idx => a * c idx) := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a⁻¹ else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
      rw [mul_comm (a * c idx₁), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨(coordTensor_restrict_iff _ _).mpr hfwd, (coordTensor_restrict_iff _ _).mpr hbwd⟩

private lemma coordTensor_restrict_diag_prod {A : Type} [CommSemiring A] (S : Set A)
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} (h0d : 0 < d) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (hcS : ∀ idx, c idx ∈ S) :
    CoordRestrictOver S c (diagCoord A d (∏ s : Fin d, n s)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  let e : (∀ s : Fin d, Fin (n s)) ≃ Fin (∏ s : Fin d, n s) :=
    (Fintype.equivFin (∀ s : Fin d, Fin (n s))).trans
      (finCongr (by simp [Fintype.card_pi]))
  refine ⟨fun s i j =>
      if (e.symm j) s = i then (if s = s₀ then c (e.symm j) else 1) else 0,
    fun s i j => by dsimp only; split_ifs; exact hcS _; exact h1; exact h0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun _ => e idx₁)]
  · simp [diagCoord]
  · intro idx₂ _ hne
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx₂ s = idx₂ t
    · rw [if_pos hall, one_mul]
      let q := idx₂ s₀
      have hq : e.symm q ≠ idx₁ := by
        intro heq
        apply hne; funext s
        rw [hall s s₀, ← heq, Equiv.apply_symm_apply]
      have hex : ∃ s, (e.symm q) s ≠ idx₁ s := by
        by_contra h; push Not at h; exact hq (funext h)
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hall s s₀, if_neg hs])
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 1: Extending `H` to `H_E : ScalePrice E d hd` -/

section ExtendHE

private abbrev FieldE (F U_idx : Type) [Field F] := FractionRing (MvPolynomial U_idx F)

private def phiF {F : Type} [Field F] {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)
    (X : MME.TensorObj F d) : ℝ :=
  H.point (MME.TensorQ.toQ X)

private lemma phiF_nonneg {F : Type} [Field F] {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)
    (X : MME.TensorObj F d) : 0 ≤ phiF H X :=
  H.point.nonneg _

private lemma one_le_phiF {F : Type} [Field F] {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)
    {X : MME.TensorObj F d} (hX : X.t ≠ 0) : 1 ≤ phiF H X := by
  have hne : MME.TensorQ.toQ X ≠ 0 := by
    intro hq; obtain ⟨g, hg⟩ := (MME.TensorQ.toQ_eq_iff.mp hq).1
    have hz : (MME.TensorObj.zeroObj : MME.TensorObj F d).t = 0 := rfl
    rw [hz, map_zero] at hg; exact hX hg.symm
  rcases (MME.TensorQ.tensorStrassen F d hd).lower_archimedean (MME.TensorQ.toQ X) with h | h
  · exact absurd h hne
  · have := H.point.monotone' h; rwa [map_one] at this

private lemma phiF_eq_exp_eval {F : Type} [Field F] {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)
    {X : MME.TensorObj F d} (hX : X.t ≠ 0) :
    phiF H X = Real.exp (Price.eval (some H) X / H.scale) := by
  have hpos : 0 < H.point (MME.TensorQ.toQ X) := lt_of_lt_of_le zero_lt_one (one_le_phiF H hX)
  simp only [Price.eval, phiF]
  rw [mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos), Real.exp_log hpos]

private lemma phiF_eq_zero_of_t_eq_zero {F : Type} [Field F] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice F d hd) {X : MME.TensorObj F d} (hX : X.t = 0) :
    phiF H X = 0 := by
  have hq : MME.TensorQ.toQ X = 0 := by
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
    · have hz : (MME.TensorObj.zeroObj : MME.TensorObj F d).t = 0 := rfl
      rw [hz, map_zero, hX]
    · rw [hX, map_zero]; rfl
  rw [phiF, hq, map_zero]

private lemma phiF_coord_le_prod {F : Type} [Field F] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice F d hd) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F) :
    phiF H (coordTensor F n c) ≤ (∏ s : Fin d, n s : ℝ) := by
  have hres : MME.TensorObj.Restrict (coordTensor F n c)
      (MME.TensorObj.diagObj F d (∏ s : Fin d, n s)) := by
    have h1 := (coordTensor_restrict_iff c (diagCoord F d (∏ s : Fin d, n s))).mpr
      (coordTensor_restrict_diag_prod Set.univ trivial trivial (by omega) c fun _ => trivial)
    exact MME.TensorObj.Restrict.trans h1 (diagObj_eq_coordTensor (K := F) (by omega) _).2
  have hle : H.point (MME.TensorQ.toQ (coordTensor F n c)) ≤
      H.point (MME.TensorQ.toQ (MME.TensorObj.diagObj F d (∏ s : Fin d, n s))) :=
    H.point.monotone' ((MME.TensorQ.le_toQ _ _).mpr hres)
  have hdiag : H.point (MME.TensorQ.toQ (MME.TensorObj.diagObj F d (∏ s : Fin d, n s))) =
      ((∏ s : Fin d, n s : ℕ) : ℝ) := by
    show H.point ((∏ s : Fin d, n s : ℕ) : MME.TensorQ F d) = _
    exact map_natCast H.point _
  simpa [phiF, hdiag, Nat.cast_prod] using hle

private lemma mvPoly_eval_eq_of_eq_on_vars {R σ : Type} [CommSemiring R]
    (p : MvPolynomial σ R) (a b : σ → R) (h : ∀ u ∈ p.vars, a u = b u) :
    MvPolynomial.eval a p = MvPolynomial.eval b p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu_vars : u ∈ p.vars := by
    simp only [MvPolynomial.vars, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hu⟩
  rw [h u hu_vars]

/-- Zariski closure of sublevel sets for `MvPolynomial U_idx F` (lifted from `Fin m`). -/
private lemma zariski_closure_mvPoly {F U_idx : Type} [Field F] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice F d hd) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) (r : ℝ) (a₀ : U_idx → F)
    (h0 : (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))).t ≠ 0)
    (hvan : ∀ g : MvPolynomial U_idx F,
      (∀ a : U_idx → F,
        ((coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0 ∨
          Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) ≤ r) →
        MvPolynomial.eval a g = 0) →
      MvPolynomial.eval a₀ g = 0) :
    Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) ≤ r := by
  let S : Finset U_idx := Finset.univ.biUnion (fun idx => (c idx).vars)
  let m : ℕ := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let red : MvPolynomial U_idx F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval (fun u => if hu : u ∈ S then MvPolynomial.X (e.symm ⟨u, hu⟩) else 0)
  let lift : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial U_idx F :=
    MvPolynomial.rename (fun i : Fin m => (e i).1)
  have heval_red_all : ∀ (a : U_idx → F) (p : MvPolynomial U_idx F),
      MvPolynomial.eval (fun i => a (e i).1) (red p) =
      MvPolynomial.eval (fun u => if u ∈ S then a u else 0) p := by
    intro a p
    induction p using MvPolynomial.induction_on with
    | C k => simp [red]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p u ih =>
      simp only [map_mul, ih, red, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      by_cases hu : u ∈ S
      · simp [hu]
      · simp [hu]
  have heval_red : ∀ (a : U_idx → F) (idx : ∀ s, Fin (n s)),
      MvPolynomial.eval (fun i => a (e i).1) (red (c idx)) = MvPolynomial.eval a (c idx) := by
    intro a idx
    rw [heval_red_all]
    apply mvPoly_eval_eq_of_eq_on_vars
    intro u hu
    have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hu⟩
    simp [huS]
  have hmain := price_basics.2.2.2.2.2.1 F hd (some H) n (fun idx => red (c idx)) r
    (fun i => a₀ (e i).1)
  dsimp only at hmain
  have hfun : ∀ a : U_idx → F,
      (fun idx => MvPolynomial.eval (fun i => a (e i).1) (red (c idx))) =
      (fun idx => MvPolynomial.eval a (c idx)) := fun a => funext (heval_red a)
  rw [hfun a₀] at hmain
  refine hmain h0 fun g hg => ?_
  have hlift : MvPolynomial.eval a₀ (lift g) = MvPolynomial.eval (fun i => a₀ (e i).1) g :=
    MvPolynomial.eval_rename (fun i : Fin m => (e i).1) a₀ g
  rw [← hlift]
  apply hvan (lift g)
  intro a ha
  have hl : MvPolynomial.eval a (lift g) = MvPolynomial.eval (fun i => a (e i).1) g :=
    MvPolynomial.eval_rename (fun i : Fin m => (e i).1) a g
  rw [hl]
  refine hg (fun i => a (e i).1) ?_
  show (coordTensor F n (fun idx => MvPolynomial.eval (fun i => a (e i).1) (red (c idx)))).t = 0 ∨
    Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval (fun i => a (e i).1) (red (c idx)))) ≤ r
  rw [hfun a]
  exact ha

variable {F : Type} [Field F] [Infinite F] {U_idx : Type}
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)

omit [Infinite F] in
private lemma poly_sup_bddAbove (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) :
    BddAbove { r : ℝ | ∃ a : U_idx → F,
      r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } := by
  refine ⟨(∏ s : Fin d, n s : ℝ), ?_⟩
  rintro _ ⟨a, rfl⟩
  exact phiF_coord_le_prod H n _

/-- `sSup` of `phiF(A(a))` is unchanged by restricting to `{g(a) ≠ 0}` for any nonzero `g`. -/
private lemma phiF_sup_eq_of_ne_zero (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F)
    (g : MvPolynomial U_idx F) (hg : g ≠ 0) :
    sSup { r : ℝ | ∃ a : U_idx → F, MvPolynomial.eval a g ≠ 0 ∧
      r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } =
    sSup { r : ℝ | ∃ a : U_idx → F,
      r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } := by
  let S₁ : Set ℝ := { r : ℝ | ∃ a : U_idx → F, MvPolynomial.eval a g ≠ 0 ∧
    r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }
  let S₂ : Set ℝ := { r : ℝ | ∃ a : U_idx → F,
    r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }
  have hg_ex : ∃ a : U_idx → F, MvPolynomial.eval a g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  obtain ⟨a_g, ha_g⟩ := hg_ex
  have hS₁_ne : S₁.Nonempty := ⟨_, a_g, ha_g, rfl⟩
  have hS₂_bdd : BddAbove S₂ := poly_sup_bddAbove H n c
  have hS₁_bdd : BddAbove S₁ := hS₂_bdd.mono (by rintro _ ⟨a, _, ha⟩; exact ⟨a, ha⟩)
  apply le_antisymm
  · exact csSup_le_csSup hS₂_bdd hS₁_ne (fun _ ⟨a, _, ha⟩ => ⟨a, ha⟩)
  · refine csSup_le ⟨phiF H (coordTensor F n (fun idx => MvPolynomial.eval a_g (c idx))), a_g, rfl⟩ ?_
    rintro _ ⟨a₀, rfl⟩
    by_cases h0 : (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))).t = 0
    · rw [phiF_eq_zero_of_t_eq_zero H h0]
      exact le_trans (phiF_nonneg H _) (le_csSup hS₁_bdd (show _ ∈ S₁ from ⟨a_g, ha_g, rfl⟩))
    · by_cases hS1_zero : sSup S₁ = 0
      · exfalso
        have hzero : ∀ a : U_idx → F, MvPolynomial.eval a g ≠ 0 →
            ∀ idx, MvPolynomial.eval a (c idx) = 0 := by
          intro a ha idx
          by_contra hne
          have ht : (coordTensor F n (fun i => MvPolynomial.eval a (c i))).t ≠ 0 :=
            (coordTensor_t_ne_zero_iff _).mpr ⟨idx, hne⟩
          have h1 : 1 ≤ phiF H (coordTensor F n (fun i => MvPolynomial.eval a (c i))) :=
            one_le_phiF H ht
          have hle : phiF H (coordTensor F n (fun i => MvPolynomial.eval a (c i))) ≤ sSup S₁ :=
            le_csSup hS₁_bdd (show _ ∈ S₁ from ⟨a, ha, rfl⟩)
          linarith
        obtain ⟨idx₀, hidx₀⟩ := (coordTensor_t_ne_zero_iff _).mp h0
        have hmul0 : g * c idx₀ = 0 := MvPolynomial.funext fun a => by
          rw [map_mul, map_zero]
          by_cases ha : MvPolynomial.eval a g = 0
          · rw [ha, zero_mul]
          · rw [hzero a ha idx₀, mul_zero]
        rcases mul_eq_zero.mp hmul0 with h | h
        · exact hg h
        · rw [h, map_zero] at hidx₀; exact hidx₀ rfl
      · have hS1_pos : 0 < sSup S₁ := lt_of_le_of_ne
          (le_trans (phiF_nonneg H _) (le_csSup hS₁_bdd (show _ ∈ S₁ from ⟨a_g, ha_g, rfl⟩)))
          (Ne.symm hS1_zero)
        have hlog_le : Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) ≤
            H.scale * Real.log (sSup S₁) := by
          apply zariski_closure_mvPoly H n c (H.scale * Real.log (sSup S₁)) a₀ h0
          intro f hf
          have hfg : f * g = 0 := MvPolynomial.funext fun a => by
            rw [map_mul, map_zero]
            by_cases ha : MvPolynomial.eval a g = 0
            · rw [ha, mul_zero]
            · have hmem : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0 ∨
                  Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) ≤
                    H.scale * Real.log (sSup S₁) := by
                by_cases hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0
                · exact Or.inl hta
                · right
                  have hle : phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) ≤ sSup S₁ :=
                    le_csSup hS₁_bdd (show _ ∈ S₁ from ⟨a, ha, rfl⟩)
                  have hpos : 0 < phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) :=
                    lt_of_lt_of_le zero_lt_one (one_le_phiF H hta)
                  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (le_of_lt H.scale_pos)
              rw [hf a hmem, zero_mul]
          rcases mul_eq_zero.mp hfg with hf0 | hg0
          · rw [hf0, map_zero]
          · exact absurd hg0 hg
        rw [phiF_eq_exp_eval H h0]
        have hdiv : Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) / H.scale ≤
            Real.log (sSup S₁) := by
          rw [div_le_iff₀ H.scale_pos, mul_comm]; exact hlog_le
        calc Real.exp (Price.eval (some H) _ / H.scale)
            ≤ Real.exp (Real.log (sSup S₁)) := Real.exp_le_exp.mpr hdiv
          _ = sSup S₁ := Real.exp_log hS1_pos

/-- Zariski open nonempty intersection: if `r₁ < sup phiF(c₁)` and `r₂ < sup phiF(c₂)` (both > 0),
there exists a single point `a : U_idx → F` where BOTH exceed `r₁` and `r₂`. -/
private lemma exists_common_eval_gt {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → MvPolynomial U_idx F)
    (c₂ : (∀ s, Fin (n₂ s)) → MvPolynomial U_idx F)
    {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂)
    (h₁ : r₁ < sSup { r : ℝ | ∃ a : U_idx → F,
      r = phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (c₁ idx))) })
    (h₂ : r₂ < sSup { r : ℝ | ∃ a : U_idx → F,
      r = phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (c₂ idx))) }) :
    ∃ a : U_idx → F,
      r₁ < phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (c₁ idx))) ∧
      r₂ < phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (c₂ idx))) := by
  have hex_poly : ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) {r : ℝ},
      0 < r → r < sSup { x : ℝ | ∃ a : U_idx → F,
        x = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } →
      ∃ f : MvPolynomial U_idx F, f ≠ 0 ∧
        ∀ a : U_idx → F, MvPolynomial.eval a f ≠ 0 →
          r < phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) := by
    intro n c r hr_pos hr_lt
    have hne : { x : ℝ | ∃ a : U_idx → F,
        x = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }.Nonempty :=
      ⟨_, fun _ => 0, rfl⟩
    obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := exists_lt_of_lt_csSup hne hr_lt
    have hta₀ : (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))).t ≠ 0 := by
      intro h0; rw [phiF_eq_zero_of_t_eq_zero H h0] at ha₀; linarith
    have hnot : ¬ (Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) ≤
        H.scale * Real.log r) := by
      intro hle
      have hdiv : Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) / H.scale ≤
          Real.log r := by rw [div_le_iff₀ H.scale_pos, mul_comm]; exact hle
      have : phiF H (coordTensor F n (fun idx => MvPolynomial.eval a₀ (c idx))) ≤ r := by
        rw [phiF_eq_exp_eval H hta₀]
        exact (Real.exp_le_exp.mpr hdiv).trans_eq (Real.exp_log hr_pos)
      linarith
    have hnot_van : ¬ (∀ f : MvPolynomial U_idx F,
        (∀ a : U_idx → F,
          ((coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0 ∨
            Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) ≤
              H.scale * Real.log r) →
          MvPolynomial.eval a f = 0) →
        MvPolynomial.eval a₀ f = 0) :=
      fun hall => hnot (zariski_closure_mvPoly H n c (H.scale * Real.log r) a₀ hta₀ hall)
    push Not at hnot_van
    obtain ⟨f, hf_van, hf_a₀⟩ := hnot_van
    refine ⟨f, fun hf0 => hf_a₀ (by rw [hf0, map_zero]), fun a hfa => ?_⟩
    by_contra hle; push Not at hle
    apply hfa
    apply hf_van a
    by_cases hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0
    · exact Or.inl hta
    · right
      have hpos : 0 < phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) :=
        lt_of_lt_of_le zero_lt_one (one_le_phiF H hta)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (le_of_lt H.scale_pos)
  obtain ⟨f₁, hf₁_ne, hf₁⟩ := hex_poly n₁ c₁ hr₁_pos h₁
  obtain ⟨f₂, hf₂_ne, hf₂⟩ := hex_poly n₂ c₂ hr₂_pos h₂
  have hprod_ne : f₁ * f₂ ≠ 0 := mul_ne_zero hf₁_ne hf₂_ne
  have hex_a : ∃ a : U_idx → F, MvPolynomial.eval a (f₁ * f₂) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  obtain ⟨a, ha⟩ := hex_a
  rw [map_mul] at ha
  exact ⟨a, hf₁ a (left_ne_zero_of_mul ha), hf₂ a (right_ne_zero_of_mul ha)⟩

private lemma exists_common_denom {A : Type} [CommRing A] [IsDomain A] {ι : Type} [Fintype ι]
    (c : ι → FractionRing A) :
    ∃ (g : A) (_ : g ≠ 0) (A_c : ι → A),
      ∀ i, algebraMap A (FractionRing A) (A_c i) = algebraMap A (FractionRing A) g * c i := by
  have h1 : ∀ i : ι, ∃ p : A × A, p.2 ≠ 0 ∧
      algebraMap A (FractionRing A) p.1 = algebraMap A (FractionRing A) p.2 * c i := by
    intro i
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective A (c i)
    have hy0 : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    have hmap_ne : algebraMap A (FractionRing A) y ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hy0
    refine ⟨(x, y), hy0, ?_⟩
    rw [← hxy, mul_div_cancel₀ _ hmap_ne]
  choose p hp_ne hp_eq using h1
  let g : A := ∏ i : ι, (p i).2
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp_ne i
  refine ⟨g, hg, fun i => (p i).1 * ∏ j ∈ Finset.univ.erase i, (p j).2, fun i => ?_⟩
  rw [map_mul, hp_eq i]
  have hg_split : g = (p i).2 * ∏ j ∈ Finset.univ.erase i, (p j).2 :=
    (Finset.mul_prod_erase Finset.univ (fun j => (p j).2) (Finset.mem_univ i)).symm
  rw [hg_split, map_mul]
  ring

private def phiEPoly (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) : ℝ :=
  sSup { r : ℝ | ∃ a : U_idx → F,
    r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }

private lemma phiEPoly_smul_eq (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F)
    (g : MvPolynomial U_idx F) (hg : g ≠ 0) :
    phiEPoly H n (fun idx => g * c idx) = phiEPoly H n c := by
  rw [phiEPoly, phiEPoly, ← phiF_sup_eq_of_ne_zero H n (fun idx => g * c idx) g hg,
    ← phiF_sup_eq_of_ne_zero H n c g hg]
  congr 1; ext r
  constructor <;> rintro ⟨a, hga, rfl⟩ <;> refine ⟨a, hga, ?_⟩
  · have hiso := coordTensor_smul_iso (K := F) (by omega) (MvPolynomial.eval a g) hga
      (fun idx => MvPolynomial.eval a (c idx))
    have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
    simpa [phiF, map_mul] using congrArg H.point hq
  · have hiso := coordTensor_smul_iso (K := F) (by omega) (MvPolynomial.eval a g) hga
      (fun idx => MvPolynomial.eval a (c idx))
    have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
    simpa [phiF, map_mul] using (congrArg H.point hq).symm

private def phiECoord (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → FieldE F U_idx) : ℝ :=
  let h := exists_common_denom c
  phiEPoly H n (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

private lemma phiECoord_eq_of_denom {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → FieldE F U_idx)
    (g : MvPolynomial U_idx F) (hg : g ≠ 0)
    (A : (∀ s, Fin (n s)) → MvPolynomial U_idx F)
    (hA : ∀ idx, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (A idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) g * c idx) :
    phiECoord H n c = phiEPoly H n A := by
  unfold phiECoord
  set g₀ := Classical.choose (exists_common_denom c)
  set hg₀ : g₀ ≠ 0 := Classical.choose (Classical.choose_spec (exists_common_denom c))
  set A₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_common_denom c)))
  have hA₀ : ∀ idx, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (A₀ idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) g₀ * c idx :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_common_denom c)))
  have heq : (fun idx => g * A₀ idx) = (fun idx => g₀ * A idx) := by
    funext idx
    apply IsFractionRing.injective (MvPolynomial U_idx F) (FieldE F U_idx)
    rw [map_mul, map_mul, hA₀ idx, hA idx]; ring
  calc phiEPoly H n A₀
      = phiEPoly H n (fun idx => g * A₀ idx) := (phiEPoly_smul_eq H n A₀ g hg).symm
    _ = phiEPoly H n (fun idx => g₀ * A idx) := by rw [heq]
    _ = phiEPoly H n A := phiEPoly_smul_eq H n A g₀ hg₀

private lemma phiECoord_poly {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) :
    phiECoord H n (fun idx => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (c idx)) =
      phiEPoly H n c :=
  phiECoord_eq_of_denom H _ 1 one_ne_zero c (fun idx => by simp)

private lemma phiECoord_mono {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx}
    (hres : CoordRestrictOver Set.univ c₁ c₂) :
    phiECoord H n₁ c₁ ≤ phiECoord H n₂ c₂ := by
  obtain ⟨M, _, hM⟩ := hres
  obtain ⟨g₁, hg₁, A₁, hA₁⟩ := exists_common_denom c₁
  obtain ⟨g₂, hg₂, A₂, hA₂⟩ := exists_common_denom c₂
  have hMden : ∀ s : Fin d, ∃ (h : MvPolynomial U_idx F) (_ : h ≠ 0)
      (B : Fin (n₁ s) → Fin (n₂ s) → MvPolynomial U_idx F),
      ∀ i j, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (B i j) =
        algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) h * M s i j := by
    intro s
    obtain ⟨h, hh, B', hB'⟩ := exists_common_denom (fun p : Fin (n₁ s) × Fin (n₂ s) => M s p.1 p.2)
    exact ⟨h, hh, fun i j => B' (i, j), fun i j => hB' (i, j)⟩
  choose hs hhs Bs hBs using hMden
  let q : MvPolynomial U_idx F := g₁ * g₂ * ∏ s : Fin d, hs s
  have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero hg₁ hg₂)
    (Finset.prod_ne_zero_iff.mpr fun s _ => hhs s)
  have hpoly_rel : ∀ idx₁,
      g₂ * (∏ s : Fin d, hs s) * A₁ idx₁ =
      g₁ * ∑ idx₂, A₂ idx₂ * ∏ s : Fin d, Bs s (idx₁ s) (idx₂ s) := by
    intro idx₁
    apply IsFractionRing.injective (MvPolynomial U_idx F) (FieldE F U_idx)
    simp only [map_mul, map_sum, map_prod, hA₁, hA₂, hBs]
    rw [hM idx₁]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [phiECoord_eq_of_denom H c₁ g₁ hg₁ A₁ hA₁, phiECoord_eq_of_denom H c₂ g₂ hg₂ A₂ hA₂]
  rw [phiEPoly, phiEPoly, ← phiF_sup_eq_of_ne_zero H n₁ A₁ q hq,
    ← phiF_sup_eq_of_ne_zero H n₂ A₂ q hq]
  have hq_ex : ∃ a : U_idx → F, MvPolynomial.eval a q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  obtain ⟨a_q, ha_q⟩ := hq_ex
  let S₂q : Set ℝ := { r : ℝ | ∃ a : U_idx → F, MvPolynomial.eval a q ≠ 0 ∧
    r = phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (A₂ idx))) }
  have hbdd : BddAbove S₂q := (poly_sup_bddAbove H n₂ A₂).mono (by rintro _ ⟨a, _, ha⟩; exact ⟨a, ha⟩)
  refine csSup_le ⟨phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a_q (A₁ idx))), a_q, ha_q, rfl⟩ ?_
  rintro _ ⟨a, haq, rfl⟩
  have hq_parts : MvPolynomial.eval a g₁ ≠ 0 ∧ MvPolynomial.eval a g₂ ≠ 0 ∧
      ∀ s : Fin d, MvPolynomial.eval a (hs s) ≠ 0 := by
    simp only [q, map_mul, map_prod] at haq
    have h12 := left_ne_zero_of_mul haq
    have hp := right_ne_zero_of_mul haq
    exact ⟨left_ne_zero_of_mul h12, right_ne_zero_of_mul h12,
      fun s => Finset.prod_ne_zero_iff.mp hp s (Finset.mem_univ s)⟩
  have hres_a : CoordRestrictOver Set.univ
      (fun idx₁ => MvPolynomial.eval a (A₁ idx₁))
      (fun idx₂ => MvPolynomial.eval a (A₂ idx₂)) := by
    let α : F := MvPolynomial.eval a g₁ * (MvPolynomial.eval a g₂)⁻¹
    let s₀ : Fin d := ⟨0, by omega⟩
    refine ⟨fun s i j =>
      (if s = s₀ then α else 1) * (MvPolynomial.eval a (hs s))⁻¹ * MvPolynomial.eval a (Bs s i j),
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    have hev := congrArg (MvPolynomial.eval a) (hpoly_rel idx₁)
    simp only [map_mul, map_sum, map_prod] at hev
    have hprod_hs : (∏ s : Fin d, MvPolynomial.eval a (hs s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hq_parts.2.2 s
    have hscale : ∀ idx₂ : ∀ s, Fin (n₂ s),
        (∏ s : Fin d, (if s = s₀ then α else 1) * (MvPolynomial.eval a (hs s))⁻¹ *
          MvPolynomial.eval a (Bs s (idx₁ s) (idx₂ s))) =
        α * (∏ s : Fin d, MvPolynomial.eval a (hs s))⁻¹ *
        (∏ s : Fin d, MvPolynomial.eval a (Bs s (idx₁ s) (idx₂ s))) := by
      intro idx₂
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        if_pos (Finset.mem_univ s₀), Finset.prod_inv_distrib]
    simp_rw [hscale]
    have hg2_ne := hq_parts.2.1
    have hne : MvPolynomial.eval a g₂ * (∏ s : Fin d, MvPolynomial.eval a (hs s)) ≠ 0 :=
      mul_ne_zero hg2_ne hprod_hs
    apply mul_left_cancel₀ hne
    rw [hev, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    dsimp only [α]
    field_simp [hg2_ne, hprod_hs]
  have hle_a : phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (A₁ idx))) ≤
      phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (A₂ idx))) :=
    H.point.monotone' ((MME.TensorQ.le_toQ _ _).mpr ((coordTensor_restrict_iff _ _).mpr hres_a))
  exact le_trans hle_a (le_csSup hbdd (show _ ∈ S₂q from ⟨a, haq, rfl⟩))

omit [Infinite F] in
private lemma phiEPoly_eq_zero_of_zero {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) (hc : ∀ idx, c idx = 0) :
    phiEPoly H n c = 0 := by
  have hS : { r : ℝ | ∃ a : U_idx → F,
      r = phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } = {0} := by
    ext r; constructor
    · rintro ⟨a, rfl⟩
      have ht : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0 := by
        by_contra hne
        obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
        exact hidx (by simp [hc idx])
      exact phiF_eq_zero_of_t_eq_zero H ht
    · rintro rfl
      refine ⟨fun _ => 0, ?_⟩
      have ht : (coordTensor F n (fun idx => MvPolynomial.eval (fun _ => 0) (c idx))).t = 0 := by
        by_contra hne
        obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
        exact hidx (by simp [hc idx])
      exact (phiF_eq_zero_of_t_eq_zero H ht).symm
  rw [phiEPoly, hS, csSup_singleton]

private lemma one_le_phiEPoly {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) (hc : ∃ idx, c idx ≠ 0) :
    1 ≤ phiEPoly H n c := by
  obtain ⟨idx₀, hidx₀⟩ := hc
  have hex : ∃ a : U_idx → F, MvPolynomial.eval a (c idx₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hidx₀ (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  obtain ⟨a, ha⟩ := hex
  have ht : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t ≠ 0 :=
    (coordTensor_t_ne_zero_iff _).mpr ⟨idx₀, ha⟩
  exact le_trans (one_le_phiF H ht) (le_csSup (poly_sup_bddAbove H n c) ⟨a, rfl⟩)

private lemma phiECoord_kron {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx) :
    phiECoord H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) =
      phiECoord H n₁ c₁ * phiECoord H n₂ c₂ := by
  obtain ⟨g₁, hg₁, A₁, hA₁⟩ := exists_common_denom c₁
  obtain ⟨g₂, hg₂, A₂, hA₂⟩ := exists_common_denom c₂
  have hkron_den : ∀ idx,
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (kronCoord A₁ A₂ idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (g₁ * g₂) * kronCoord c₁ c₂ idx := by
    intro idx; simp only [kronCoord, map_mul, hA₁, hA₂]; ring
  rw [phiECoord_eq_of_denom H c₁ g₁ hg₁ A₁ hA₁, phiECoord_eq_of_denom H c₂ g₂ hg₂ A₂ hA₂,
    phiECoord_eq_of_denom H (kronCoord c₁ c₂) (g₁ * g₂) (mul_ne_zero hg₁ hg₂) (kronCoord A₁ A₂) hkron_den]
  have heval_kron : ∀ a : U_idx → F,
      phiF H (coordTensor F (fun s => n₁ s * n₂ s) (fun idx => MvPolynomial.eval a (kronCoord A₁ A₂ idx))) =
      phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (A₁ idx))) *
      phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (A₂ idx))) := by
    intro a
    have hfun : (fun idx => MvPolynomial.eval a (kronCoord A₁ A₂ idx)) =
        kronCoord (fun idx => MvPolynomial.eval a (A₁ idx)) (fun idx => MvPolynomial.eval a (A₂ idx)) :=
      map_kronCoord (MvPolynomial.eval a) A₁ A₂
    rw [hfun]
    have hiso := (coordTensor_kron_iso (fun idx => MvPolynomial.eval a (A₁ idx))
      (fun idx => MvPolynomial.eval a (A₂ idx))).symm
    have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
    rw [phiF, hq, ← MME.TensorQ.toQ_mul, map_mul]; rfl
  by_cases h1 : ∃ idx, A₁ idx ≠ 0
  · by_cases h2 : ∃ idx, A₂ idx ≠ 0
    · apply le_antisymm
      · refine csSup_le ⟨_, fun _ => 0, rfl⟩ ?_
        rintro _ ⟨a, rfl⟩
        rw [heval_kron a]
        exact mul_le_mul
          (le_csSup (poly_sup_bddAbove H n₁ A₁) ⟨a, rfl⟩)
          (le_csSup (poly_sup_bddAbove H n₂ A₂) ⟨a, rfl⟩)
          (phiF_nonneg H _) (le_trans zero_le_one (one_le_phiEPoly H A₁ h1))
      · by_contra hlt; push Not at hlt
        let p1 := phiEPoly H n₁ A₁
        let p2 := phiEPoly H n₂ A₂
        let p12 := phiEPoly H (fun s => n₁ s * n₂ s) (kronCoord A₁ A₂)
        have hp1 : 0 < p1 := lt_of_lt_of_le zero_lt_one (one_le_phiEPoly H A₁ h1)
        have hp2 : 0 < p2 := lt_of_lt_of_le zero_lt_one (one_le_phiEPoly H A₂ h2)
        have hlt' : p12 < p1 * p2 := hlt
        have hrat : p12 / (p1 * p2) < 1 := (div_lt_one (mul_pos hp1 hp2)).mpr hlt'
        let ρ := max 0 (p12 / (p1 * p2))
        have hρ0 : 0 ≤ ρ := le_max_left _ _
        have hρ1 : ρ < 1 := max_lt zero_lt_one hrat
        let t := (1 + Real.sqrt ρ) / 2
        have hsq : Real.sqrt ρ < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
        have ht0 : 0 < t := by dsimp only [t]; have := Real.sqrt_nonneg ρ; linarith
        have ht1 : t < 1 := by dsimp only [t]; linarith
        have ht_sq : ρ < t ^ 2 := by
          have h1' : Real.sqrt ρ < t := by dsimp only [t]; linarith
          calc ρ = Real.sqrt ρ ^ 2 := (Real.sq_sqrt hρ0).symm
            _ < t ^ 2 := by nlinarith [Real.sqrt_nonneg ρ]
        obtain ⟨a, ha1, ha2⟩ := exists_common_eval_gt H A₁ A₂
          (mul_pos ht0 hp1) (mul_pos ht0 hp2)
          (show t * p1 < p1 by nlinarith) (show t * p2 < p2 by nlinarith)
        have hmul : t ^ 2 * (p1 * p2) <
            phiF H (coordTensor F (fun s => n₁ s * n₂ s) (fun idx => MvPolynomial.eval a (kronCoord A₁ A₂ idx))) := by
          rw [heval_kron a]
          have hmul_pos := mul_lt_mul'' ha1 ha2 (le_of_lt (mul_pos ht0 hp1)) (le_of_lt (mul_pos ht0 hp2))
          nlinarith
        have hle : phiF H (coordTensor F (fun s => n₁ s * n₂ s)
            (fun idx => MvPolynomial.eval a (kronCoord A₁ A₂ idx))) ≤ p12 :=
          le_csSup (poly_sup_bddAbove H (fun s => n₁ s * n₂ s) (kronCoord A₁ A₂)) ⟨a, rfl⟩
        have hρ_le : p12 ≤ ρ * (p1 * p2) :=
          (div_le_iff₀ (mul_pos hp1 hp2)).mp (le_max_right 0 (p12 / (p1 * p2)))
        nlinarith [mul_pos hp1 hp2]
    · push Not at h2
      rw [phiEPoly_eq_zero_of_zero H A₂ h2, mul_zero]
      exact phiEPoly_eq_zero_of_zero H (kronCoord A₁ A₂) fun idx => by simp [kronCoord, h2]
  · push Not at h1
    rw [phiEPoly_eq_zero_of_zero H A₁ h1, zero_mul]
    exact phiEPoly_eq_zero_of_zero H (kronCoord A₁ A₂) fun idx => by simp [kronCoord, h1]

private lemma phiECoord_add {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx) :
    phiECoord H (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
      phiECoord H n₁ c₁ + phiECoord H n₂ c₂ := by
  obtain ⟨g₁, hg₁, A₁, hA₁⟩ := exists_common_denom c₁
  obtain ⟨g₂, hg₂, A₂, hA₂⟩ := exists_common_denom c₂
  let B₁ := fun idx => g₂ * A₁ idx
  let B₂ := fun idx => g₁ * A₂ idx
  have hB₁ : ∀ idx, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (B₁ idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (g₁ * g₂) * c₁ idx := by
    intro idx; simp only [B₁, map_mul, hA₁]; ring
  have hB₂ : ∀ idx, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (B₂ idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (g₁ * g₂) * c₂ idx := by
    intro idx; simp only [B₂, map_mul, hA₂]; ring
  have hadd_den : ∀ idx,
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (addCoord B₁ B₂ idx) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (g₁ * g₂) * addCoord c₁ c₂ idx := by
    intro idx; simp only [addCoord]; split_ifs <;> simp [hB₁, hB₂]
  have hg12 : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
  rw [phiECoord_eq_of_denom H c₁ (g₁ * g₂) hg12 B₁ hB₁,
    phiECoord_eq_of_denom H c₂ (g₁ * g₂) hg12 B₂ hB₂,
    phiECoord_eq_of_denom H (addCoord c₁ c₂) (g₁ * g₂) hg12 (addCoord B₁ B₂) hadd_den]
  have heval_add : ∀ a : U_idx → F,
      phiF H (coordTensor F (fun s => n₁ s + n₂ s) (fun idx => MvPolynomial.eval a (addCoord B₁ B₂ idx))) =
      phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (B₁ idx))) +
      phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (B₂ idx))) := by
    intro a
    have hfun : (fun idx => MvPolynomial.eval a (addCoord B₁ B₂ idx)) =
        addCoord (fun idx => MvPolynomial.eval a (B₁ idx)) (fun idx => MvPolynomial.eval a (B₂ idx)) :=
      map_addCoord (MvPolynomial.eval a) B₁ B₂
    rw [hfun]
    have hiso := (coordTensor_add_iso (K := F) (by omega)
      (fun idx => MvPolynomial.eval a (B₁ idx)) (fun idx => MvPolynomial.eval a (B₂ idx))).symm
    have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
    rw [phiF, hq, ← MME.TensorQ.toQ_add, map_add]; rfl
  apply le_antisymm
  · refine csSup_le ⟨_, fun _ => 0, rfl⟩ ?_
    rintro _ ⟨a, rfl⟩
    rw [heval_add a]
    exact add_le_add (le_csSup (poly_sup_bddAbove H n₁ B₁) ⟨a, rfl⟩)
      (le_csSup (poly_sup_bddAbove H n₂ B₂) ⟨a, rfl⟩)
  · by_cases h1 : ∃ idx, B₁ idx ≠ 0
    · by_cases h2 : ∃ idx, B₂ idx ≠ 0
      · by_contra hlt; push Not at hlt
        let p1 := phiEPoly H n₁ B₁
        let p2 := phiEPoly H n₂ B₂
        let p12 := phiEPoly H (fun s => n₁ s + n₂ s) (addCoord B₁ B₂)
        have hlt' : p12 < p1 + p2 := hlt
        let δ := (p1 + p2 - p12) / 3
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have hp1 : 0 < p1 := lt_of_lt_of_le zero_lt_one (one_le_phiEPoly H B₁ h1)
        have hp2 : 0 < p2 := lt_of_lt_of_le zero_lt_one (one_le_phiEPoly H B₂ h2)
        let ε := min δ (min (p1 / 2) (p2 / 2))
        have hε_pos : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
        have hε_le_δ : ε ≤ δ := min_le_left _ _
        have hε1 : ε ≤ p1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hε2 : ε ≤ p2 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        obtain ⟨a, ha1, ha2⟩ := exists_common_eval_gt H B₁ B₂
          (by linarith) (by linarith) (show p1 - ε < p1 by linarith) (show p2 - ε < p2 by linarith)
        have hle : phiF H (coordTensor F (fun s => n₁ s + n₂ s)
            (fun idx => MvPolynomial.eval a (addCoord B₁ B₂ idx))) ≤ p12 :=
          le_csSup (poly_sup_bddAbove H (fun s => n₁ s + n₂ s) (addCoord B₁ B₂)) ⟨a, rfl⟩
        rw [heval_add a] at hle
        dsimp only [δ] at hε_le_δ
        linarith
      · push Not at h2
        rw [phiEPoly_eq_zero_of_zero H B₂ h2, add_zero]
        refine csSup_le ⟨_, fun _ => 0, rfl⟩ ?_
        rintro _ ⟨a, rfl⟩
        have h2a : phiF H (coordTensor F n₂ (fun idx => MvPolynomial.eval a (B₂ idx))) = 0 :=
          phiF_eq_zero_of_t_eq_zero H (by
            by_contra hne; obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
            exact hidx (by simp [h2 idx]))
        have hle := le_csSup (poly_sup_bddAbove H (fun s => n₁ s + n₂ s) (addCoord B₁ B₂)) ⟨a, rfl⟩
        rw [heval_add a, h2a, add_zero] at hle; exact hle
    · push Not at h1
      rw [phiEPoly_eq_zero_of_zero H B₁ h1, zero_add]
      refine csSup_le ⟨_, fun _ => 0, rfl⟩ ?_
      rintro _ ⟨a, rfl⟩
      have h1a : phiF H (coordTensor F n₁ (fun idx => MvPolynomial.eval a (B₁ idx))) = 0 :=
        phiF_eq_zero_of_t_eq_zero H (by
          by_contra hne; obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
          exact hidx (by simp [h1 idx]))
      have hle := le_csSup (poly_sup_bddAbove H (fun s => n₁ s + n₂ s) (addCoord B₁ B₂)) ⟨a, rfl⟩
      rw [heval_add a, h1a, zero_add] at hle; exact hle

private def phiEObj (X : MME.TensorObj (FieldE F U_idx) d) : ℝ :=
  let h := exists_iso_coordTensor X
  phiECoord H (Classical.choose h) (Classical.choose (Classical.choose_spec h))

private lemma phiEObj_eq_coord {X : MME.TensorObj (FieldE F U_idx) d}
    {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldE F U_idx}
    (hiso : MME.TensorObj.Isomorphic X (coordTensor (FieldE F U_idx) n c)) :
    phiEObj H X = phiECoord H n c := by
  unfold phiEObj
  set n₀ := Classical.choose (exists_iso_coordTensor X)
  set c₀ := Classical.choose (Classical.choose_spec (exists_iso_coordTensor X))
  have hiso₀ : MME.TensorObj.Isomorphic X (coordTensor (FieldE F U_idx) n₀ c₀) :=
    Classical.choose_spec (Classical.choose_spec (exists_iso_coordTensor X))
  have heq := MME.TensorObj.Isomorphic.trans hiso₀.symm hiso
  exact le_antisymm
    (phiECoord_mono H ((coordTensor_restrict_iff c₀ c).mp heq.1))
    (phiECoord_mono H ((coordTensor_restrict_iff c c₀).mp heq.2))

private lemma phiEObj_mono {X Y : MME.TensorObj (FieldE F U_idx) d}
    (hXY : MME.TensorObj.Restrict X Y) : phiEObj H X ≤ phiEObj H Y := by
  obtain ⟨n₁, c₁, h₁⟩ := exists_iso_coordTensor X
  obtain ⟨n₂, c₂, h₂⟩ := exists_iso_coordTensor Y
  rw [phiEObj_eq_coord H h₁, phiEObj_eq_coord H h₂]
  have hres := MME.TensorObj.Restrict.trans (MME.TensorObj.Restrict.trans h₁.2 hXY) h₂.1
  exact phiECoord_mono H ((coordTensor_restrict_iff c₁ c₂).mp hres)

private def pointE :
    MME.AsymptoticSpectrumPoint (MME.TensorQ (FieldE F U_idx) d)
      (MME.TensorQ.tensorStrassen (FieldE F U_idx) d hd) where
  toFun := Quotient.lift (phiEObj H) fun _ _ h =>
    le_antisymm (phiEObj_mono H h.1) (phiEObj_mono H h.2)
  map_zero' := by
    change phiEObj H MME.TensorObj.zeroObj = 0
    have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.zeroObj : MME.TensorObj (FieldE F U_idx) d)
        (coordTensor (FieldE F U_idx) (fun _ : Fin d => 1) (fun _ => (0 : FieldE F U_idx))) := by
      have ht : (coordTensor (FieldE F U_idx) (fun _ : Fin d => 1) (fun _ => (0 : FieldE F U_idx))).t = 0 := by
        by_contra hne; obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne; exact hidx rfl
      refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
      · show PiTensorProduct.map (fun _ => 0) _ = (0 : PiTensorProduct (FieldE F U_idx) (fun _ => PUnit))
        rw [ht, map_zero]
      · show PiTensorProduct.map (fun _ => 0) (0 : PiTensorProduct (FieldE F U_idx) (fun _ => PUnit)) = _
        rw [ht, map_zero]
    rw [phiEObj_eq_coord H hiso]
    have h0 : (fun _ : ∀ _ : Fin d, Fin 1 => (0 : FieldE F U_idx)) =
        fun _ => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) 0 := by funext _; simp
    rw [h0, phiECoord_poly]
    exact phiEPoly_eq_zero_of_zero H _ fun _ => rfl
  map_one' := by
    change phiEObj H MME.TensorObj.oneObj = 1
    have h0d : 0 < d := by omega
    rw [phiEObj_eq_coord H (oneObj_iso_coordTensor (K := FieldE F U_idx) h0d)]
    have h1 : (fun _ : ∀ _ : Fin d, Fin 1 => (1 : FieldE F U_idx)) =
        fun _ => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) 1 := by funext _; simp
    rw [h1, phiECoord_poly, phiEPoly]
    have hS : { r : ℝ | ∃ a : U_idx → F,
        r = phiF H (coordTensor F (fun _ => 1) (fun _ => MvPolynomial.eval a 1)) } = {1} := by
      ext r; constructor
      · rintro ⟨a, rfl⟩
        simp only [map_one]
        have hiso := (oneObj_iso_coordTensor (K := F) h0d).symm
        have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
        rw [phiF, hq, ← MME.TensorQ.toQ_one, map_one]; rfl
      · rintro rfl
        refine ⟨fun _ => 0, ?_⟩
        simp only [map_one]
        have hiso := (oneObj_iso_coordTensor (K := F) h0d).symm
        have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
        rw [phiF, hq, ← MME.TensorQ.toQ_one, map_one]
    rw [hS, csSup_singleton]
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with | _ X =>
    induction y using Quotient.inductionOn with | _ Y =>
    change phiEObj H (MME.TensorObj.add X Y) = phiEObj H X + phiEObj H Y
    obtain ⟨n₁, c₁, h₁⟩ := exists_iso_coordTensor X
    obtain ⟨n₂, c₂, h₂⟩ := exists_iso_coordTensor Y
    have h0d : 0 < d := by omega
    have hadd_iso : MME.TensorObj.Isomorphic (MME.TensorObj.add X Y)
        (coordTensor (FieldE F U_idx) (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)) :=
      MME.TensorObj.Isomorphic.trans (MME.TensorQ.add_respects_iso h₁ h₂)
        (coordTensor_add_iso h0d c₁ c₂)
    rw [phiEObj_eq_coord H hadd_iso, phiEObj_eq_coord H h₁, phiEObj_eq_coord H h₂]
    exact phiECoord_add H c₁ c₂
  map_mul' := by
    intro x y
    induction x using Quotient.inductionOn with | _ X =>
    induction y using Quotient.inductionOn with | _ Y =>
    change phiEObj H (MME.TensorObj.kron X Y) = phiEObj H X * phiEObj H Y
    obtain ⟨n₁, c₁, h₁⟩ := exists_iso_coordTensor X
    obtain ⟨n₂, c₂, h₂⟩ := exists_iso_coordTensor Y
    have hk_iso : MME.TensorObj.Isomorphic (MME.TensorObj.kron X Y)
        (coordTensor (FieldE F U_idx) (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)) := by
      have h12 : MME.TensorObj.Isomorphic (MME.TensorObj.kron X Y)
          (MME.TensorObj.kron (coordTensor (FieldE F U_idx) n₁ c₁) (coordTensor (FieldE F U_idx) n₂ c₂)) := by
        rw [← MME.TensorQ.toQ_eq_iff, ← MME.TensorQ.toQ_mul, ← MME.TensorQ.toQ_mul,
          MME.TensorQ.toQ_eq_iff.mpr h₁, MME.TensorQ.toQ_eq_iff.mpr h₂]
      exact MME.TensorObj.Isomorphic.trans h12 (coordTensor_kron_iso c₁ c₂)
    rw [phiEObj_eq_coord H hk_iso, phiEObj_eq_coord H h₁, phiEObj_eq_coord H h₂]
    exact phiECoord_kron H c₁ c₂
  monotone' := by
    intro x y hxy
    induction x using Quotient.inductionOn with | _ X =>
    induction y using Quotient.inductionOn with | _ Y =>
    exact phiEObj_mono H hxy

private def scalePriceE : ScalePrice (FieldE F U_idx) d hd where
  scale := H.scale
  scale_pos := H.scale_pos
  point := pointE H

private lemma scalePriceE_eval_poly {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F) (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n (fun idx => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (c idx))) =
    sSup { r : ℝ | ∃ a : U_idx → F, (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
      r = Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } := by
  have hpt : (scalePriceE (U_idx := U_idx) H).point
      (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n
        (fun idx => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (c idx)))) =
      phiEPoly H n c := by
    change phiEObj H _ = _
    rw [phiEObj_eq_coord H (MME.TensorObj.Isomorphic.refl _), phiECoord_poly]
  show H.scale * Real.log _ = _
  rw [hpt]
  set S_log : Set ℝ := { r : ℝ | ∃ a : U_idx → F, (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
    r = Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }
  obtain ⟨idx₀, hidx₀⟩ := hc
  have hex_a : ∃ a : U_idx → F, MvPolynomial.eval a (c idx₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hidx₀ (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  obtain ⟨a₀, ha₀⟩ := hex_a
  have hS_ne : S_log.Nonempty := ⟨_, a₀, ⟨idx₀, ha₀⟩, rfl⟩
  have hS_bdd : BddAbove S_log := by
    refine ⟨H.scale * Real.log (∏ s : Fin d, n s : ℝ), ?_⟩
    rintro _ ⟨a, ha_ne, rfl⟩
    have hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t ≠ 0 :=
      (coordTensor_t_ne_zero_iff _).mpr ha_ne
    have hpos : 0 < phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) :=
      lt_of_lt_of_le zero_lt_one (one_le_phiF H hta)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (phiF_coord_le_prod H n _))
      (le_of_lt H.scale_pos)
  have hphi_pos : 0 < phiEPoly H n c :=
    lt_of_lt_of_le zero_lt_one (one_le_phiEPoly H c ⟨idx₀, hidx₀⟩)
  apply le_antisymm
  · rw [mul_comm, ← le_div_iff₀ H.scale_pos, Real.log_le_iff_le_exp hphi_pos]
    refine csSup_le ⟨_, fun _ => 0, rfl⟩ ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha_ne : ∃ idx, MvPolynomial.eval a (c idx) ≠ 0
    · have hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t ≠ 0 :=
        (coordTensor_t_ne_zero_iff _).mpr ha_ne
      rw [phiF_eq_exp_eval H hta]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (le_csSup hS_bdd (show _ ∈ S_log from ⟨a, ha_ne, rfl⟩))
        (le_of_lt H.scale_pos)
    · have hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t = 0 := by
        by_contra hne; exact ha_ne ((coordTensor_t_ne_zero_iff _).mp hne)
      rw [phiF_eq_zero_of_t_eq_zero H hta]
      exact le_of_lt (Real.exp_pos _)
  · refine csSup_le hS_ne ?_
    rintro _ ⟨a, ha_ne, rfl⟩
    have hta : (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))).t ≠ 0 :=
      (coordTensor_t_ne_zero_iff _).mpr ha_ne
    have hpos : 0 < phiF H (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) :=
      lt_of_lt_of_le zero_lt_one (one_le_phiF H hta)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (le_csSup (poly_sup_bddAbove H n c) ⟨a, rfl⟩))
      (le_of_lt H.scale_pos)

private lemma scalePriceE_eval_base {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → F) (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n (fun idx => algebraMap F (FieldE F U_idx) (c idx))) =
    Price.eval (some H) (coordTensor F n c) := by
  have hcomp : (fun idx => algebraMap F (FieldE F U_idx) (c idx)) =
      fun idx => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.C (c idx)) := by
    funext idx
    exact IsScalarTower.algebraMap_apply F (MvPolynomial U_idx F) (FieldE F U_idx) (c idx)
  have hc' : ∃ idx, (MvPolynomial.C (c idx) : MvPolynomial U_idx F) ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc
    exact ⟨idx, by simpa using hidx⟩
  rw [hcomp, scalePriceE_eval_poly H _ hc']
  have hS : { r : ℝ | ∃ a : U_idx → F, (∃ idx, MvPolynomial.eval a (MvPolynomial.C (c idx)) ≠ 0) ∧
      r = Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (MvPolynomial.C (c idx)))) } =
      {Price.eval (some H) (coordTensor F n c)} := by
    ext r; constructor
    · rintro ⟨a, _, rfl⟩; simp
    · rintro rfl; exact ⟨fun _ => 0, by simpa using hc, by simp⟩
  rw [hS, csSup_singleton]

end ExtendHE

/-! ## Section 2: Valuation `ν` on `K` and `Sym(U_idx)` action `σ_K` -/

section ValAndSym

variable {F : Type} [Field F] {U_idx : Type}

private abbrev RingR (F U_idx : Type) [Field F] := AddMonoidAlgebra (FieldE F U_idx) ℚ
private abbrev FieldK (F U_idx : Type) [Field F] := FractionRing (RingR F U_idx)

private def valR (a : RingR F U_idx) : WithTop ℚ := a.coeff.support.min

private lemma valR_zero : valR (0 : RingR F U_idx) = ⊤ := by
  simp [valR]

private lemma valR_eq_top_iff (a : RingR F U_idx) : valR a = ⊤ ↔ a = 0 := by
  simp only [valR, Finset.min_eq_top, Finsupp.support_eq_empty]
  constructor
  · intro h; exact AddMonoidAlgebra.coeff_injective (by simpa using h)
  · rintro rfl; simp

private lemma valR_ne_top_iff (a : RingR F U_idx) : valR a ≠ ⊤ ↔ a ≠ 0 :=
  not_congr (valR_eq_top_iff a)

private lemma valR_eq_min' {a : RingR F U_idx} (ha : a ≠ 0) :
    valR a = ↑(a.coeff.support.min' (Finsupp.support_nonempty_iff.mpr
      (fun h => ha (AddMonoidAlgebra.coeff_injective (by simpa using h))))) := by
  exact (Finset.coe_min' (s := a.coeff.support) _).symm

private lemma valR_le_of_mem_support {a : RingR F U_idx} {j : ℚ}
    (hj : a.coeff j ≠ 0) : valR a ≤ ↑j :=
  Finset.min_le (Finsupp.mem_support_iff.mpr hj)

private lemma valR_single (q : ℚ) {e : FieldE F U_idx} (he : e ≠ 0) :
    valR (AddMonoidAlgebra.single q e : RingR F U_idx) = ↑q := by
  simp [valR, AddMonoidAlgebra.coeff_single, Finsupp.support_single, he]

private lemma valR_mul (a b : RingR F U_idx) : valR (a * b) = valR a + valR b := by
  by_cases ha : a = 0
  · subst ha; simp [valR_zero]
  by_cases hb : b = 0
  · subst hb; simp [valR_zero]
  have ha_ne : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    fun h => ha (AddMonoidAlgebra.coeff_injective (by simpa using h))
  have hb_ne : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    fun h => hb (AddMonoidAlgebra.coeff_injective (by simpa using h))
  let ja := a.coeff.support.min' ha_ne
  let jb := b.coeff.support.min' hb_ne
  have hja_mem : ja ∈ a.coeff.support := Finset.min'_mem _ ha_ne
  have hjb_mem : jb ∈ b.coeff.support := Finset.min'_mem _ hb_ne
  have hja_ne : a.coeff ja ≠ 0 := Finsupp.mem_support_iff.mp hja_mem
  have hjb_ne : b.coeff jb ≠ 0 := Finsupp.mem_support_iff.mp hjb_mem
  have hcoeff_min : (a * b).coeff (ja + jb) = a.coeff ja * b.coeff jb := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single ja]
    · rw [Finsupp.sum, Finset.sum_eq_single jb]
      · simp
      · intro m₂ hm₂ hne
        have : ja + m₂ ≠ ja + jb := fun h => hne (add_left_cancel h)
        simp [this]
      · intro h; exact absurd hjb_mem h
    · intro m₁ hm₁ hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have hm1_ge : ja ≤ m₁ := Finset.min'_le _ _ hm₁
      have hm2_ge : jb ≤ m₂ := Finset.min'_le _ _ hm₂
      have hne_sum : m₁ + m₂ ≠ ja + jb := by
        intro heq
        have : m₁ = ja := le_antisymm (by linarith) hm1_ge
        exact hne this
      simp [hne_sum]
    · intro h; exact absurd hja_mem h
  have hab_mem : ja + jb ∈ (a * b).coeff.support :=
    Finsupp.mem_support_iff.mpr (by rw [hcoeff_min]; exact mul_ne_zero hja_ne hjb_ne)
  have hab_ge : ∀ k ∈ (a * b).coeff.support, ja + jb ≤ k := by
    intro k hk
    by_contra hlt; push Not at hlt
    apply Finsupp.mem_support_iff.mp hk
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    have hm1_ge : ja ≤ m₁ := Finset.min'_le _ _ hm₁
    have hm2_ge : jb ≤ m₂ := Finset.min'_le _ _ hm₂
    have : m₁ + m₂ ≠ k := by linarith
    simp [this]
  have hval_ab : valR (a * b) = ↑(ja + jb) := by
    apply le_antisymm
    · exact Finset.min_le hab_mem
    · exact Finset.le_min fun k hk => WithTop.coe_le_coe.mpr (hab_ge k hk)
  rw [hval_ab, valR_eq_min' ha, valR_eq_min' hb]
  rfl

private lemma valR_add (a b : RingR F U_idx) : min (valR a) (valR b) ≤ valR (a + b) := by
  refine Finset.le_min fun k hk => ?_
  have hne : (a + b).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
  by_cases ha : a.coeff k ≠ 0
  · exact le_trans (min_le_left _ _) (valR_le_of_mem_support ha)
  · push Not at ha
    have hb : b.coeff k ≠ 0 := by rw [ha, zero_add] at hne; exact hne
    exact le_trans (min_le_right _ _) (valR_le_of_mem_support hb)

private lemma valR_neg (a : RingR F U_idx) : valR (-a) = valR a := by
  have : (-a).coeff.support = a.coeff.support := by
    ext k; simp [Finsupp.mem_support_iff]
  simp only [valR, this]

private def valK : FieldK F U_idx → WithTop ℚ := fun x =>
  Localization.liftOn x
    (fun a b =>
      if ha : a = 0 then ⊤
      else
        let ha_ne := Finsupp.support_nonempty_iff.mpr fun h => ha (AddMonoidAlgebra.coeff_injective (by simp [h]))
        let hb : (b : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
        let hb_ne := Finsupp.support_nonempty_iff.mpr fun h => hb (AddMonoidAlgebra.coeff_injective (by simp [h]))
        ↑(a.coeff.support.min' ha_ne - (b : RingR F U_idx).coeff.support.min' hb_ne))
    (by
      intro a c b d hr
      obtain ⟨u, hu⟩ := Localization.r_iff_exists.mp hr
      have hu0 : (u : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u.2
      have hbd : (d : RingR F U_idx) * a = (b : RingR F U_idx) * c := by
        have := mul_left_cancel₀ hu0 hu
        simpa [mul_comm] using this
      have hb0 : (b : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hd0 : (d : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
      by_cases ha : a = 0
      · have hc : c = 0 := by
          rw [ha, mul_zero] at hbd
          exact (mul_eq_zero.mp hbd.symm).resolve_left hb0
        simp [ha, hc]
      · have hc : c ≠ 0 := by
          intro hc; rw [hc, mul_zero] at hbd
          exact ha ((mul_eq_zero.mp hbd).resolve_left hd0)
        simp only [dif_neg ha, dif_neg hc]
        have hval := congrArg valR hbd
        rw [valR_mul, valR_mul, valR_eq_min' ha, valR_eq_min' hb0, valR_eq_min' hc, valR_eq_min' hd0] at hval
        norm_cast at hval ⊢
        linarith)

private lemma valK_mk (a : RingR F U_idx) (b : nonZeroDivisors (RingR F U_idx)) :
    valK (Localization.mk a b) + valR (b : RingR F U_idx) = valR a := by
  have hb0 : (b : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  simp only [valK, Localization.liftOn_mk]
  by_cases ha : a = 0
  · subst ha; simp [valR_zero]
  · simp only [dif_neg ha]
    rw [valR_eq_min' ha, valR_eq_min' hb0]
    norm_cast
    ring

private lemma valK_algebraMap (a : RingR F U_idx) :
    valK (algebraMap (RingR F U_idx) (FieldK F U_idx) a) = valR a := by
  have h1 : algebraMap (RingR F U_idx) (FieldK F U_idx) a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  rw [h1]
  have h := valK_mk a 1
  have hv1 : valR (1 : RingR F U_idx) = 0 := by
    have : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 1 := rfl
    rw [this, valR_single 0 one_ne_zero]; rfl
  simpa [hv1] using h

private lemma valK_zero : valK (0 : FieldK F U_idx) = ⊤ := by
  have : (0 : FieldK F U_idx) = algebraMap (RingR F U_idx) (FieldK F U_idx) 0 := (map_zero _).symm
  rw [this, valK_algebraMap, valR_zero]

private lemma valK_eq_top_iff (x : FieldK F U_idx) : valK x = ⊤ ↔ x = 0 := by
  induction x using Localization.induction_on with | H p =>
  rcases p with ⟨a, b⟩
  simp only [valK, Localization.liftOn_mk]
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha; exact Localization.mk_zero b
    · simp [ha] at h
  · intro h
    have ha : a = 0 := by
      have h0 : Localization.mk a b = Localization.mk 0 1 := h.trans (Localization.mk_zero 1).symm
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      obtain ⟨u, hu⟩ := h0
      have hu0 : (u : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u.2
      have := mul_left_cancel₀ hu0 hu
      simpa using this
    simp [ha]

private lemma valK_mul (x y : FieldK F U_idx) : valK (x * y) = valK x + valK y := by
  induction x using Localization.induction_on with | H p =>
  induction y using Localization.induction_on with | H q =>
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  dsimp only
  have hb0 : (b : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd0 : (d : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  rw [Localization.mk_mul]
  by_cases ha : a = 0
  · subst ha; simp [valK_zero]
  by_cases hc : c = 0
  · subst hc; simp [valK_zero]
  have h1 := valK_mk (a * c) (b * d)
  have h2 := valK_mk a b
  have h3 := valK_mk c d
  obtain ⟨qa, hqa⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff a).mpr ha)
  obtain ⟨qb, hqb⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff _).mpr hb0)
  obtain ⟨qc, hqc⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff c).mpr hc)
  obtain ⟨qd, hqd⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff _).mpr hd0)
  have hne_ab : valK (Localization.mk a b) ≠ ⊤ := fun ht => by
    rw [ht, WithTop.top_add] at h2; rw [← hqa] at h2; exact WithTop.coe_ne_top h2.symm
  have hne_cd : valK (Localization.mk c d) ≠ ⊤ := fun ht => by
    rw [ht, WithTop.top_add] at h3; rw [← hqc] at h3; exact WithTop.coe_ne_top h3.symm
  have hne_prod : valK (Localization.mk (a * c) (b * d)) ≠ ⊤ := fun ht => by
    rw [ht, WithTop.top_add, valR_mul, ← hqa, ← hqc, ← WithTop.coe_add] at h1
    exact WithTop.coe_ne_top h1.symm
  obtain ⟨x1, hx1⟩ := WithTop.ne_top_iff_exists.mp hne_ab
  obtain ⟨x2, hx2⟩ := WithTop.ne_top_iff_exists.mp hne_cd
  obtain ⟨x3, hx3⟩ := WithTop.ne_top_iff_exists.mp hne_prod
  rw [← hx1, ← hx2, ← hx3]
  rw [← hx3, Submonoid.coe_mul, valR_mul, valR_mul, ← hqa, ← hqb, ← hqc, ← hqd] at h1
  rw [← hx1, ← hqa, ← hqb] at h2
  rw [← hx2, ← hqc, ← hqd] at h3
  norm_cast at h1 h2 h3 ⊢
  linarith

private lemma valK_add (x y : FieldK F U_idx) : min (valK x) (valK y) ≤ valK (x + y) := by
  induction x using Localization.induction_on with | H p =>
  induction y using Localization.induction_on with | H q =>
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  dsimp only
  rw [Localization.add_mk]
  have hb0 : (b : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd0 : (d : RingR F U_idx) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have h1 := valK_mk ((b : RingR F U_idx) * c + (d : RingR F U_idx) * a) (b * d)
  have h2 := valK_mk a b
  have h3 := valK_mk c d
  obtain ⟨qb, hqb⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff _).mpr hb0)
  obtain ⟨qd, hqd⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff _).mpr hd0)
  have hadd_r : min (valR ((b : RingR F U_idx) * c)) (valR ((d : RingR F U_idx) * a)) ≤
      valR ((b : RingR F U_idx) * c + (d : RingR F U_idx) * a) := valR_add _ _
  rw [valR_mul, valR_mul, ← h2, ← h3, ← h1, Submonoid.coe_mul, valR_mul, ← hqb, ← hqd] at hadd_r
  cases hV : valK (Localization.mk ((b : RingR F U_idx) * c + (d : RingR F U_idx) * a) (b * d)) with
  | top => exact le_top
  | coe qR =>
    cases hX : valK (Localization.mk a b) with
    | top =>
      cases hY : valK (Localization.mk c d) with
      | top =>
        rw [hV, hX, hY] at hadd_r
        simp only [WithTop.top_add, WithTop.add_top, min_self] at hadd_r
        have htop : (↑qR + (↑qb + ↑qd) : WithTop ℚ) = ⊤ := top_le_iff.mp hadd_r
        rw [← WithTop.coe_add, ← WithTop.coe_add] at htop
        exact absurd htop WithTop.coe_ne_top
      | coe qY =>
        rw [hV, hX, hY] at hadd_r
        simp only [WithTop.top_add, WithTop.add_top, min_eq_left (le_top : (↑qb + (↑qY + ↑qd) : WithTop ℚ) ≤ ⊤)] at hadd_r
        norm_cast at hadd_r ⊢
        simp only [min_eq_right (le_top : (↑qY : WithTop ℚ) ≤ ⊤)]
        exact WithTop.coe_le_coe.mpr (by linarith)
    | coe qX =>
      cases hY : valK (Localization.mk c d) with
      | top =>
        rw [hV, hX, hY] at hadd_r
        simp only [WithTop.top_add, WithTop.add_top, min_eq_right (le_top : (↑qd + (↑qX + ↑qb) : WithTop ℚ) ≤ ⊤)] at hadd_r
        norm_cast at hadd_r ⊢
        simp only [min_eq_left (le_top : (↑qX : WithTop ℚ) ≤ ⊤)]
        exact WithTop.coe_le_coe.mpr (by linarith)
      | coe qY =>
        rw [hV, hX, hY] at hadd_r
        norm_cast at hadd_r ⊢
        rcases le_total qX qY with hle | hle
        · rw [min_eq_left hle]
          have : qd + (qX + qb) ≤ qb + (qY + qd) := by linarith
          rw [min_eq_right this] at hadd_r; linarith
        · rw [min_eq_right hle]
          have : qb + (qY + qd) ≤ qd + (qX + qb) := by linarith
          rw [min_eq_left this] at hadd_r; linarith

private lemma valK_neg (x : FieldK F U_idx) : valK (-x) = valK x := by
  have h1 : valK (-1 : FieldK F U_idx) = 0 := by
    have : (-1 : FieldK F U_idx) = algebraMap (RingR F U_idx) (FieldK F U_idx) (-1) := by simp
    rw [this, valK_algebraMap, valR_neg]
    have h1' : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 1 := rfl
    rw [h1', valR_single 0 one_ne_zero]; rfl
  rw [← neg_one_mul, valK_mul, h1, zero_add]

private lemma valK_tPow (q : ℚ) :
    valK (algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single q (1 : FieldE F U_idx))) = ↑q := by
  rw [valK_algebraMap, valR_single q one_ne_zero]

private lemma valK_fieldE (e : FieldE F U_idx) (he : e ≠ 0) :
    valK (algebraMap (FieldE F U_idx) (FieldK F U_idx) e) = 0 := by
  have h : algebraMap (FieldE F U_idx) (FieldK F U_idx) e =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single 0 e) := by
    rw [IsScalarTower.algebraMap_apply (FieldE F U_idx) (RingR F U_idx) (FieldK F U_idx)]
    rfl
  rw [h, valK_algebraMap, valR_single 0 he]; rfl

/-! ### `Sym(U_idx)` action on `MvPolynomial`, `E`, `R`, and `K` -/

private def sigmaPoly (π : Equiv.Perm U_idx) : MvPolynomial U_idx F ≃+* MvPolynomial U_idx F :=
  (MvPolynomial.renameEquiv F π).toRingEquiv

private def sigmaE (π : Equiv.Perm U_idx) : FieldE F U_idx ≃+* FieldE F U_idx :=
  IsFractionRing.ringEquivOfRingEquiv (sigmaPoly (F := F) π)

private def sigmaR (π : Equiv.Perm U_idx) : RingR F U_idx ≃+* RingR F U_idx where
  toFun a := AddMonoidAlgebra.coeffEquiv.symm (a.coeff.mapRange (sigmaE (F := F) π) (map_zero _))
  invFun a := AddMonoidAlgebra.coeffEquiv.symm (a.coeff.mapRange (sigmaE (F := F) π).symm (map_zero _))
  left_inv a := AddMonoidAlgebra.coeff_injective (by
    change (AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.coeffEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply]
    ext q; simp [AddMonoidAlgebra.coeffEquiv])
  right_inv a := AddMonoidAlgebra.coeff_injective (by
    change (AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.coeffEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply]
    ext q; simp [AddMonoidAlgebra.coeffEquiv])
  map_add' a b := AddMonoidAlgebra.coeff_injective (by
    change (AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.coeffEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply]
    ext q
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeffEquiv])
  map_mul' a b := AddMonoidAlgebra.coeff_injective (by
    have hcoeff : ∀ x : RingR F U_idx,
        (AddMonoidAlgebra.coeffEquiv.symm (x.coeff.mapRange (sigmaE (F := F) π) (map_zero _))).coeff =
        x.coeff.mapRange (sigmaE (F := F) π) (map_zero _) := fun x =>
      AddMonoidAlgebra.coeffEquiv.apply_symm_apply _
    ext q
    rw [hcoeff (a * b), Finsupp.mapRange_apply, AddMonoidAlgebra.coeff_mul,
      AddMonoidAlgebra.coeff_mul, hcoeff a, hcoeff b, Finsupp.sum, Finsupp.sum, map_sum]
    have hsupp : ∀ x : RingR F U_idx,
        (x.coeff.mapRange (sigmaE (F := F) π) (map_zero _)).support = x.coeff.support := fun x => by
      ext j; simp [Finsupp.mem_support_iff]
    rw [hsupp a]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finsupp.sum, Finsupp.sum, hsupp b, map_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    split_ifs <;> simp)

private def sigmaK (π : Equiv.Perm U_idx) : FieldK F U_idx ≃+* FieldK F U_idx :=
  IsFractionRing.ringEquivOfRingEquiv (sigmaR (F := F) π)

private lemma sigmaE_algebraMap (π : Equiv.Perm U_idx) (p : MvPolynomial U_idx F) :
    sigmaE π (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) p) =
    algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (sigmaPoly π p) := by
  unfold sigmaE IsFractionRing.ringEquivOfRingEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq _ p

private lemma sigmaK_algebraMap (π : Equiv.Perm U_idx) (r : RingR F U_idx) :
    sigmaK π (algebraMap (RingR F U_idx) (FieldK F U_idx) r) =
    algebraMap (RingR F U_idx) (FieldK F U_idx) (sigmaR π r) := by
  unfold sigmaK IsFractionRing.ringEquivOfRingEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq _ r

private lemma sigmaR_coeff (π : Equiv.Perm U_idx) (a : RingR F U_idx) (q : ℚ) :
    (sigmaR π a).coeff q = sigmaE π (a.coeff q) := by
  have h : (sigmaR π a).coeff = a.coeff.mapRange (sigmaE (F := F) π) (map_zero _) :=
    AddMonoidAlgebra.coeffEquiv.apply_symm_apply _
  rw [h, Finsupp.mapRange_apply]

private lemma sigmaR_single (π : Equiv.Perm U_idx) (q : ℚ) (e : FieldE F U_idx) :
    sigmaR π (AddMonoidAlgebra.single q e) = AddMonoidAlgebra.single q (sigmaE π e) := by
  apply AddMonoidAlgebra.coeff_injective; ext j
  rw [sigmaR_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hj : j = q
  · subst hj; simp
  · rw [Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj, map_zero]

private lemma valR_sigmaR (π : Equiv.Perm U_idx) (a : RingR F U_idx) :
    valR (sigmaR π a) = valR a := by
  have hsupp : (sigmaR π a).coeff.support = a.coeff.support := by
    ext q; simp [Finsupp.mem_support_iff, sigmaR_coeff]
  simp only [valR, hsupp]

private lemma valK_sigmaK (π : Equiv.Perm U_idx) (x : FieldK F U_idx) :
    valK (sigmaK π x) = valK x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (RingR F U_idx) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [map_div₀, sigmaK_algebraMap, sigmaK_algebraMap]
  have hdiv : ∀ (u v : RingR F U_idx), v ≠ 0 →
      valK (algebraMap (RingR F U_idx) (FieldK F U_idx) u /
        algebraMap (RingR F U_idx) (FieldK F U_idx) v) + valR v = valR u := by
    intro u v hv
    have hv_ne : algebraMap (RingR F U_idx) (FieldK F U_idx) v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hv
    rw [← valK_algebraMap v, ← valK_mul, div_mul_cancel₀ _ hv_ne, valK_algebraMap]
  have h1 := hdiv (sigmaR π a) (sigmaR π b) (by simpa using hb0)
  have h2 := hdiv a b hb0
  rw [valR_sigmaR, valR_sigmaR] at h1
  obtain ⟨qb, hqb⟩ := WithTop.ne_top_iff_exists.mp ((valR_ne_top_iff b).mpr hb0)
  rw [← hqb] at h1 h2
  cases hL : valK (algebraMap (RingR F U_idx) (FieldK F U_idx) (sigmaR π a) /
      algebraMap (RingR F U_idx) (FieldK F U_idx) (sigmaR π b)) with
  | top =>
    cases hR : valK (algebraMap (RingR F U_idx) (FieldK F U_idx) a /
        algebraMap (RingR F U_idx) (FieldK F U_idx) b) with
    | top => rfl
    | coe qR =>
      rw [hL, WithTop.top_add] at h1; rw [hR, ← h1] at h2
      rw [← WithTop.coe_add] at h2; exact absurd h2 WithTop.coe_ne_top
  | coe qL =>
    cases hR : valK (algebraMap (RingR F U_idx) (FieldK F U_idx) a /
        algebraMap (RingR F U_idx) (FieldK F U_idx) b) with
    | top =>
      rw [hR, WithTop.top_add] at h2; rw [hL, ← h2] at h1
      rw [← WithTop.coe_add] at h1; exact absurd h1 WithTop.coe_ne_top
    | coe qR =>
      rw [hL] at h1; rw [hR] at h2; rw [← h2] at h1
      norm_cast at h1 ⊢; linarith

private lemma algebraMap_fieldE_ringR (e : FieldE F U_idx) :
    algebraMap (FieldE F U_idx) (RingR F U_idx) e = AddMonoidAlgebra.single 0 e := rfl

private lemma sigmaK_base (π : Equiv.Perm U_idx) (a : F) :
    sigmaK π (algebraMap F (FieldK F U_idx) a) = algebraMap F (FieldK F U_idx) a := by
  have hE : sigmaE π (algebraMap F (FieldE F U_idx) a) = algebraMap F (FieldE F U_idx) a := by
    rw [IsScalarTower.algebraMap_apply F (MvPolynomial U_idx F) (FieldE F U_idx) a]
    change sigmaE π (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.C a)) = _
    rw [sigmaE_algebraMap]
    simp [sigmaPoly]
  rw [IsScalarTower.algebraMap_apply F (FieldE F U_idx) (FieldK F U_idx) a,
    IsScalarTower.algebraMap_apply (FieldE F U_idx) (RingR F U_idx) (FieldK F U_idx),
    algebraMap_fieldE_ringR, sigmaK_algebraMap, sigmaR_single, hE]

private lemma sigmaK_tPow (π : Equiv.Perm U_idx) (q : ℚ) :
    sigmaK π (algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single q (1 : FieldE F U_idx))) =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single q (1 : FieldE F U_idx)) := by
  rw [sigmaK_algebraMap, sigmaR_single, map_one]

private lemma sigmaK_varU (π : Equiv.Perm U_idx) (u : U_idx) :
    sigmaK π (algebraMap (FieldE F U_idx) (FieldK F U_idx)
        (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X u))) =
      algebraMap (FieldE F U_idx) (FieldK F U_idx)
        (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X (π u))) := by
  have hE : sigmaE π (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X u)) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X (π u)) := by
    rw [sigmaE_algebraMap]; simp [sigmaPoly]
  rw [IsScalarTower.algebraMap_apply (FieldE F U_idx) (RingR F U_idx) (FieldK F U_idx),
    IsScalarTower.algebraMap_apply (FieldE F U_idx) (RingR F U_idx) (FieldK F U_idx),
    algebraMap_fieldE_ringR, algebraMap_fieldE_ringR, sigmaK_algebraMap, sigmaR_single, hE]

private lemma sigmaK_one : sigmaK (F := F) (U_idx := U_idx) 1 = RingEquiv.refl (FieldK F U_idx) := by
  have hE : ∀ e : FieldE F U_idx, sigmaE (F := F) (U_idx := U_idx) 1 e = e := by
    intro e
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial U_idx F) e
    simp [map_div₀, sigmaE_algebraMap, sigmaPoly]
  have hR : ∀ r : RingR F U_idx, sigmaR (F := F) (U_idx := U_idx) 1 r = r := by
    intro r; apply AddMonoidAlgebra.coeff_injective; ext q
    simp [sigmaR_coeff, hE]
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (RingR F U_idx) x
  simp [map_div₀, sigmaK_algebraMap, hR]

private lemma sigmaK_mul (π₁ π₂ : Equiv.Perm U_idx) (x : FieldK F U_idx) :
    sigmaK (F := F) (π₁ * π₂) x = sigmaK π₁ (sigmaK π₂ x) := by
  have hP : ∀ p : MvPolynomial U_idx F, sigmaPoly (π₁ * π₂) p = sigmaPoly π₁ (sigmaPoly π₂ p) := by
    intro p
    show MvPolynomial.rename (⇑π₁ ∘ ⇑π₂) p = MvPolynomial.rename π₁ (MvPolynomial.rename π₂ p)
    exact (MvPolynomial.rename_rename π₂ π₁ p).symm
  have hE : ∀ e : FieldE F U_idx, sigmaE (π₁ * π₂) e = sigmaE π₁ (sigmaE π₂ e) := by
    intro e
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial U_idx F) e
    simp [map_div₀, sigmaE_algebraMap, hP]
  have hR : ∀ r : RingR F U_idx, sigmaR (π₁ * π₂) r = sigmaR π₁ (sigmaR π₂ r) := by
    intro r; apply AddMonoidAlgebra.coeff_injective; ext q
    simp [sigmaR_coeff, hE]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (RingR F U_idx) x
  simp [map_div₀, sigmaK_algebraMap, hR]

private lemma sigmaK_finite_support (x : FieldK F U_idx) :
    ∃ S : Finset U_idx, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → sigmaK π x = x := by
  have hP : ∀ p : MvPolynomial U_idx F, ∀ π : Equiv.Perm U_idx,
      (∀ v ∈ p.vars, π v = v) → sigmaPoly π p = p := by
    intro p π hπ
    show MvPolynomial.rename π p = p
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.rename_monomial]
    have hmd : Finsupp.mapDomain (⇑π) m = m := by
      ext v
      have hmap : (Finsupp.mapDomain (⇑π) m) v = m (π.symm v) := by
        have := Finsupp.mapDomain_apply π.injective m (π.symm v)
        simp only [Equiv.apply_symm_apply] at this
        exact this
      rw [hmap]
      by_cases hv : v ∈ m.support
      · have hv_vars : v ∈ p.vars := by
          simp only [MvPolynomial.vars, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hv⟩
        have hfix : π v = v := hπ v hv_vars
        have hsymm : π.symm v = v := π.symm_apply_eq.mpr hfix.symm
        rw [hsymm]
      · have h0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
        by_cases hv' : π.symm v ∈ m.support
        · have hv'_vars : π.symm v ∈ p.vars := by
            simp only [MvPolynomial.vars, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
            exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hv'⟩
          have hfix := hπ (π.symm v) hv'_vars
          rw [Equiv.apply_symm_apply] at hfix
          rw [← hfix]
        · rw [Finsupp.notMem_support_iff.mp hv', h0]
    rw [hmd]
  have hE : ∀ e : FieldE F U_idx, ∃ S : Finset U_idx,
      ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → sigmaE π e = e := by
    intro e
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial U_idx F) e
    refine ⟨a.vars ∪ b.vars, fun π hπ => ?_⟩
    rw [map_div₀, sigmaE_algebraMap, sigmaE_algebraMap]
    rw [hP a π fun v hv => hπ v (Finset.mem_union_left _ hv),
      hP b π fun v hv => hπ v (Finset.mem_union_right _ hv)]
  have hR : ∀ r : RingR F U_idx, ∃ S : Finset U_idx,
      ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → sigmaR π r = r := by
    intro r
    choose f hf using fun q : r.coeff.support => hE (r.coeff q.1)
    refine ⟨Finset.univ.biUnion f, fun π hπ => ?_⟩
    apply AddMonoidAlgebra.coeff_injective; ext q
    rw [sigmaR_coeff]
    by_cases hq : q ∈ r.coeff.support
    · exact hf ⟨q, hq⟩ π fun v hv => hπ v (Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, hv⟩)
    · rw [Finsupp.notMem_support_iff.mp hq, map_zero]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (RingR F U_idx) x
  obtain ⟨Sa, hSa⟩ := hR a
  obtain ⟨Sb, hSb⟩ := hR b
  refine ⟨Sa ∪ Sb, fun π hπ => ?_⟩
  rw [map_div₀, sigmaK_algebraMap, sigmaK_algebraMap]
  rw [hSa π fun v hv => hπ v (Finset.mem_union_left _ hv),
    hSb π fun v hv => hπ v (Finset.mem_union_right _ hv)]

private lemma scalePriceE_sigmaE [Infinite F] {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)
    (π : Equiv.Perm U_idx) {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → FieldE F U_idx) :
    (scalePriceE (U_idx := U_idx) H).point
      (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n (fun idx => sigmaE π (c idx)))) =
    (scalePriceE (U_idx := U_idx) H).point
      (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c)) := by
  change phiEObj H _ = phiEObj H _
  rw [phiEObj_eq_coord H (MME.TensorObj.Isomorphic.refl _),
    phiEObj_eq_coord H (MME.TensorObj.Isomorphic.refl _)]
  obtain ⟨g, hg, A, hA⟩ := exists_common_denom c
  have hA' : ∀ idx, algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (sigmaPoly π (A idx)) =
      algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (sigmaPoly π g) * sigmaE π (c idx) := by
    intro idx
    have h1 := congrArg (sigmaE π) (hA idx)
    rw [map_mul, sigmaE_algebraMap, sigmaE_algebraMap] at h1
    exact h1
  rw [phiECoord_eq_of_denom H c g hg A hA,
    phiECoord_eq_of_denom H (fun idx => sigmaE π (c idx)) (sigmaPoly π g) (by simpa using hg)
      (fun idx => sigmaPoly π (A idx)) hA']
  simp only [phiEPoly]
  congr 1; ext r; constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a ∘ π, ?_⟩
    congr 1; congr 1; funext idx
    exact MvPolynomial.eval_rename π a (A idx)
  · rintro ⟨a, rfl⟩
    refine ⟨a ∘ π.symm, ?_⟩
    congr 1; congr 1; funext idx
    rw [show MvPolynomial.eval (a ∘ π.symm) (sigmaPoly π (A idx)) =
      MvPolynomial.eval ((a ∘ π.symm) ∘ π) (A idx) from MvPolynomial.eval_rename π (a ∘ π.symm) (A idx)]
    have : (a ∘ π.symm) ∘ π = a := by funext u; simp
    rw [this]

end ValAndSym

private lemma valK_varUK {F : Type} [Field F] {U_idx : Type} (u : U_idx) :
    valK (F := F) (U_idx := U_idx)
      (algebraMap (FieldE F U_idx) (FieldK F U_idx)
        (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X u))) = 0 := by
  apply valK_fieldE
  have hX : (MvPolynomial.X u : MvPolynomial U_idx F) ≠ 0 := MvPolynomial.X_ne_zero u
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hX

end SimpleOmega94.LaurentExtVal

section FinalSolution

open SimpleOmega94 SimpleOmega94.LaurentExtVal

theorem solution :
    ∀ (F : Type) [Field F] [Infinite F] (U_idx : Type)
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd),
      let E := FractionRing (MvPolynomial U_idx F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let D : ℝ := H.scale
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : U_idx) : K :=
        algebraMap E K (algebraMap (MvPolynomial U_idx F) E (MvPolynomial.X u))
      ∃ (H_E : ScalePrice E d hd)
        (ν : K → WithTop ℚ)
        (σ_E : Equiv.Perm U_idx → (E ≃+* E))
        (σ_R : Equiv.Perm U_idx → (R ≃+* R))
        (σ_K : Equiv.Perm U_idx → (K ≃+* K)),
        -- (1) Extended price `H_E` on `E`
        (H_E.scale = D ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E) (coordTensor E n (fun idx => algebraMap F E (c idx))) =
              Price.eval (some H) (coordTensor F n c)) ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E)
              (coordTensor E n (fun idx => algebraMap (MvPolynomial U_idx F) E (c idx))) =
              sSup { r : ℝ | ∃ a : U_idx → F,
                (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
                r = Price.eval (some H)
                      (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }) ∧
          (∀ (π : Equiv.Perm U_idx) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → E),
            H_E.point (MME.TensorQ.toQ (coordTensor E n (fun idx => σ_E π (c idx)))) =
              H_E.point (MME.TensorQ.toQ (coordTensor E n c)))) ∧
        -- (2) Valuation `ν` on `K`
        (ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : U_idx, ν (varU u) = 0)) ∧
        -- (3) Compatible `Sym(U_idx)` actions `σ_E`, `σ_R`, `σ_K`
        ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset U_idx,
            ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → σ_K π x = x) ∧
          (∀ π : Equiv.Perm U_idx, ∀ r : R, σ_K π (algebraMap R K r) = algebraMap R K (σ_R π r)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ r : R, ∀ q : ℚ, (σ_R π r).coeff q = σ_E π (r.coeff q))) := by
  intro F _ _ U_idx d hd H
  refine ⟨scalePriceE (U_idx := U_idx) H, valK (F := F) (U_idx := U_idx),
    sigmaE (F := F) (U_idx := U_idx), sigmaR (F := F) (U_idx := U_idx),
    sigmaK (F := F) (U_idx := U_idx), ?_, ?_, ?_⟩
  · refine ⟨rfl, fun n c hc => scalePriceE_eval_base H c hc,
      fun n c hc => scalePriceE_eval_poly H c hc,
      fun π n c => scalePriceE_sigmaE H π c⟩
  · refine ⟨valK_zero, valK_eq_top_iff, valK_algebraMap, valK_mul, valK_add, valK_neg,
      valK_tPow, valK_fieldE, valK_varUK⟩
  · refine ⟨sigmaK_base, sigmaK_tPow, sigmaK_varU, valK_sigmaK, sigmaK_one, sigmaK_mul,
      sigmaK_finite_support, sigmaK_algebraMap, sigmaR_coeff⟩

end FinalSolution
