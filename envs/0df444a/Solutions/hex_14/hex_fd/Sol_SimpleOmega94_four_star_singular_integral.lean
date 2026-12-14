-- Prove2me | solution 1 for SimpleOmega94.four_star_singular_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T16:22:49.446659+00:00
-- url     : https://prove2.me/submissions/3ce138d6-e6fd-48e2-adf5-a61bb8a3da50

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_b5.hex_01.Thm_SimpleOmega94_kstar_upper_and_rigidity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

noncomputable section

namespace SimpleOmega94.FourStarSingularIntegral

/-! ## Section 0: Accessors for `price_basics`, `coordTensor` / `polyMulKObj` toolkit, and general `polyProfile` -/

private lemma pb_scale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    0 ≤ P.scale := (SimpleOmega94.price_basics.1 K hd P).1

private lemma pb_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.1 X hX

private lemma pb_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.eval X ≤ P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.1 X Y hXY hX

private lemma pb_eval_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval X = P.eval Y :=
  le_antisymm (pb_eval_mono P hXY.1 hX) (pb_eval_mono P hXY.2 hY)

private lemma pb_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.1 X Y hX hY

private lemma pb_eval_kronPow {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (n : ℕ) (hX : X.t ≠ 0) :
    P.eval (kronPow X n) = (n : ℝ) * P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.1 X n hX

private lemma pb_eval_diag {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {q : ℕ} (hq : 0 < q) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.1 q hq

private lemma pb_eval_sum {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (n : Fin d → ℕ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : (∑ j : Fin m, f j) ≠ 0)
    (hB : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) :
    P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.2 n hm f B hsum hB

private lemma pb_dist_le_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j ≤ P.scale :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.1 i j

private lemma pb_eval_edge {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma pb_poly_degen {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
    (X : MME.TensorObj K d) (hX : X.t ≠ 0)
    (h0 : (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0)
    (hε : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) :
    P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X :=
  SimpleOmega94.price_basics.2.2.2.2.2.2.1 K hd P n c X hX h0 hε

/-! ### Coordinate tensor helpers -/

private lemma tprod_basis_coord_sum {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : ∀ s : Fin d, Fin (n s),
          c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx := by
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

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx :=
  tprod_basis_coord_sum c idx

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
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    have := LinearMap.congr_fun key t
    simpa [Module.Basis.coord_apply] using this
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma mkFinObj_eq_of_t_eq {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)} (h : t₁ = t₂) :
    mkFinObj K n t₁ = mkFinObj K n t₂ := by rw [h]

private lemma iso_of_linearEquivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ s : Fin d, letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      X.V s ≃ₗ[K] Y.V s)
    (hfwd : letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      PiTensorProduct.map (fun s => (e s).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  let := X.acg; let := X.mod; let := Y.acg; let := Y.mod
  refine ⟨⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, hfwd⟩⟩
  rw [← hfwd, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hcomp : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) = fun _ => LinearMap.id := by
    funext s; ext x; exact (e s).left_inv x
  rw [hcomp, PiTensorProduct.map_id, LinearMap.id_apply]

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
      ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
        ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ = ∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s) := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) =
        c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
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

private lemma coordTensor_restrict_diag_scale {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s : Fin d, Fin (n s)) → K)
    (w : ∀ s : Fin d, Fin (n s) → K)
    (h : ∀ idx, c₁ idx = c₂ idx * ∏ s : Fin d, w s (idx s)) :
    MME.TensorObj.Restrict (coordTensor K n c₁) (coordTensor K n c₂) := by
  rw [coordTensor_restrict_iff]
  refine ⟨fun s i j => if i = j then w s i else 0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp [h idx₁]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma coordTensor_iso_of_equiv {K : Type} [Field K] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (h : ∀ idx₁, c₁ idx₁ = c₂ (fun s => e s (idx₁ s))) :
    MME.TensorObj.Isomorphic (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) := by
  constructor
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s i j => if e s i = j then 1 else 0, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [h idx₁]
    · intro idx₂ _ hne
      have hex : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s j i => if (e s).symm j = i then 1 else 0, fun idx₂ => ?_⟩
    rw [Finset.sum_eq_single (fun s => (e s).symm (idx₂ s))]
    · simp [h, Equiv.apply_symm_apply]
    · intro idx₁ _ hne
      have hex : ∃ s, (e s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma interchange_tprod_gen {K : Type} [Field K] {d : ℕ}
    {V W : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]; rfl

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) fun idx =>
        c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
        c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)) := by
  let b₁ (s : Fin d) := Pi.basisFun K (Fin (n₁ s))
  let b₂ (s : Fin d) := Pi.basisFun K (Fin (n₂ s))
  let b₁₂ (s : Fin d) := Pi.basisFun K (Fin (n₁ s * n₂ s))
  let e_lin (s : Fin d) :
      ((Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K)) ≃ₗ[K] (Fin (n₁ s * n₂ s) → K) :=
    ((b₁ s).tensorProduct (b₂ s)).equiv (b₁₂ s) finProdFinEquiv
  have he_tmul : ∀ (s : Fin d) (i : Fin (n₁ s)) (j : Fin (n₂ s)),
      e_lin s ((Pi.single i (1 : K) : Fin (n₁ s) → K) ⊗ₜ[K]
        (Pi.single j (1 : K) : Fin (n₂ s) → K)) =
      Pi.single (finProdFinEquiv (i, j)) (1 : K) := by
    intro s i j
    have h1 : (Pi.single i (1 : K) : Fin (n₁ s) → K) = b₁ s i := by
      ext x; simp [b₁, Pi.basisFun_apply, Pi.single_apply]
    have h2 : (Pi.single j (1 : K) : Fin (n₂ s) → K) = b₂ s j := by
      ext x; simp [b₂, Pi.basisFun_apply, Pi.single_apply]
    have h3 : (Pi.single (finProdFinEquiv (i, j)) (1 : K) : Fin (n₁ s * n₂ s) → K) =
        b₁₂ s (finProdFinEquiv (i, j)) := by
      ext x; simp [b₁₂, Pi.basisFun_apply, Pi.single_apply]
    rw [h1, h2, h3, ← Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j]
    exact Module.Basis.equiv_apply _ _ _ _
  let c₁₂ : (∀ s : Fin d, Fin (n₁ s * n₂ s)) → K := fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hfwd : PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      ((MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t :
        PiTensorProduct K (fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))) =
      ((coordTensor K (fun s => n₁ s * n₂ s) c₁₂).t :
        PiTensorProduct K (finSpace K (fun s => n₁ s * n₂ s))) := by
    change PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      (MME.interchange
        (∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
        (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
      ∑ idx, c₁₂ idx • tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
        (fun s => Pi.single (idx s) (1 : K))
    have hlin1 : MME.interchange
        (∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) =
        ∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => map_smul ..
    rw [hlin1, LinearMap.sum_apply, map_sum]
    have hstep : ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
        PiTensorProduct.map (R := K)
          (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
          (t := finSpace K (fun s => n₁ s * n₂ s))
          (fun s => (e_lin s).toLinearMap)
          (c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
            (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
        ∑ idx₂, (c₁ idx₁ * c₂ idx₂) •
          tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
            (fun s => Pi.single (finProdFinEquiv (idx₁ s, idx₂ s)) (1 : K)) := by
      intro idx₁
      rw [map_smul, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => ?_
      rw [map_smul, map_smul, smul_smul, interchange_tprod_gen, PiTensorProduct.map_tprod]
      congr 2; funext s; exact he_tmul s (idx₁ s) (idx₂ s)
    simp_rw [LinearMap.smul_apply, hstep]
    let eAll : (∀ s : Fin d, Fin (n₁ s)) × (∀ s : Fin d, Fin (n₂ s)) ≃
        (∀ s : Fin d, Fin (n₁ s * n₂ s)) :=
      { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
        invFun := fun idx =>
          (fun s => (finProdFinEquiv.symm (idx s)).1, fun s => (finProdFinEquiv.symm (idx s)).2)
        left_inv := fun ⟨p1, p2⟩ => by ext s <;> simp
        right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply finProdFinEquiv (idx s) }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun ⟨idx₁, idx₂⟩ _ => ?_
    congr 1; dsimp only [eAll, c₁₂]; congr 1 <;> (congr 1; funext s; simp)
  exact iso_of_linearEquivs (X := MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    (Y := coordTensor K (fun s => n₁ s * n₂ s) c₁₂) e_lin hfwd

private def finFunEquiv (m r : ℕ) : (Fin r → Fin m) ≃ Fin (m ^ r) :=
  Fintype.equivFinOfCardEq (by simp)

private lemma coordTensor_kronPow_iso {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) (r : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) r)
      (coordTensor K (fun s => n s ^ r) fun idx =>
        ∏ t : Fin r, c (fun s => (finFunEquiv (n s) r).symm (idx s) t)) := by
  induction r with
  | zero =>
    let e0 (s : Fin d) : K ≃ₗ[K] (Fin (n s ^ 0) → K) :=
      { toFun := fun x _ => x
        invFun := fun v => v ⟨0, by simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun v => by
          ext i; have hi : i = ⟨0, by simp⟩ := Fin.ext (by change i.1 = 0; have := i.2; simp at this; omega)
          rw [hi] }
    refine iso_of_linearEquivs (X := MME.TensorObj.oneObj)
      (Y := coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))) e0 ?_
    change PiTensorProduct.map (R := K) (s := fun _ : Fin d => K) (t := finSpace K (fun s => n s ^ 0))
      (fun s => (e0 s).toLinearMap) (tprod K (fun _ : Fin d => (1 : K))) =
      (coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))).t
    rw [PiTensorProduct.map_tprod]
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
    exact Finset.prod_eq_one fun _ _ => rfl
  | succ r ih =>
    have hmul := MME.TensorQ.mul_respects_iso ih (MME.TensorObj.Isomorphic.refl (coordTensor K n c))
    refine hmul.trans ((coordTensor_kron_iso _ _).trans ?_)
    let snocEquiv (m : ℕ) : (Fin r → Fin m) × Fin m ≃ (Fin (r + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨f, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    let eS (s : Fin d) : Fin (n s ^ r * n s) ≃ Fin (n s ^ (r + 1)) :=
      (finProdFinEquiv.symm.trans
        (((finFunEquiv (n s) r).symm.prodCongr (Equiv.refl (Fin (n s)))).trans
          ((snocEquiv (n s)).trans (finFunEquiv (n s) (r + 1)))))
    refine coordTensor_iso_of_equiv eS _ _ fun idx => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_castSucc]
    · congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_last]

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (hd : 0 < d) (q : ℕ) :
    MME.TensorObj.diagObj K d q =
      coordTensor K (fun _ : Fin d => q) (fun idx =>
        if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0) := by
  let c : (Fin d → Fin q) → K := fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0
  have ht : (MME.TensorObj.diagObj K d q).t = (coordTensor K (fun _ : Fin d => q) c).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : Fin q, tprod K (s := finSpace K (fun _ => q)) (fun _ => Pi.single j (1 : K)))) = c idx
    rw [map_sum, map_sum]; dsimp only [c]
    by_cases hall : ∀ s : Fin d, idx s = idx ⟨0, hd⟩
    · rw [if_pos hall, Finset.sum_eq_single (idx ⟨0, hd⟩)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_one fun s _ => by rw [hall s, Pi.single_eq_same]
      · intro j _ hj
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          (by simp [Pi.single_eq_of_ne (Ne.symm hj)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ j := by
        by_contra h; push Not at h
        exact hall fun s => (h s).trans (h ⟨0, hd⟩).symm
      obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne hs₀])
  exact mkFinObj_eq_of_t_eq ht

private lemma diagObj_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  rw [diagObj_eq_coordTensor hd q, coordTensor_t_ne_zero_iff]
  exact ⟨fun _ => ⟨0, hq⟩, by simp⟩

private lemma edgeObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (q : ℕ) :
    edgeObj K d i j q =
      coordTensor K (fun s => if s = i ∨ s = j then q else 1) (fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0) := by
  unfold edgeObj; rw [dif_neg hij]
  let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  let c : (∀ s : Fin d, Fin (dims s)) → K := fun idx => if (idx i).1 = (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ k : Fin q, tprod K (s := finSpace K dims) fun s =>
        if hs : s = i ∨ s = j then
          Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]; dsimp only [c]
  by_cases heq : (idx i).1 = (idx j).1
  · rw [if_pos heq]
    have hi_lt : (idx i).1 < q := by simpa using (idx i).2
    rw [Finset.sum_eq_single (⟨(idx i).1, hi_lt⟩ : Fin q)]
    · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hs : s = i ∨ s = j
      · rw [dif_pos hs]
        have hfin : (⟨(idx i).1, by simp only [dims, if_pos hs]; exact hi_lt⟩ : Fin (dims s)) = idx s := by
          apply Fin.ext
          rcases hs with rfl | rfl
          · rfl
          · exact heq
        rw [hfin, Pi.single_eq_same]
      · rw [dif_neg hs]
        have h0 : idx s = ⟨0, by simp only [if_neg hs]; omega⟩ := by
          apply Fin.ext; change (idx s).1 = 0; have h : (idx s).1 < 1 := by simpa [hs] using (idx s).2
          omega
        rw [h0, Pi.single_eq_same]
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hk (Fin.ext (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg heq]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    by_cases hki : (idx i).1 = k.1
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos (Or.inr rfl)]
      have hne : idx j ≠ ⟨k.1, by simp⟩ := fun h => heq (hki.trans (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hki (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne hne]

private lemma edgeObj_ne_zero {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {q : ℕ} (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  rw [edgeObj_eq_coordTensor hij q, coordTensor_t_ne_zero_iff]
  exact ⟨fun s => ⟨0, by split_ifs <;> omega⟩, by simp⟩

private lemma polyMulKObj_eq_coordTensor {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (_hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    polyMulKObj K out L =
      coordTensor K (fun s => if s = out then ∑ j ∈ Finset.univ.erase out, L j else L s)
        (fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0) := by
  unfold polyMulKObj
  let outDim : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  let dims : Fin k → ℕ := fun s => if s = out then outDim else L s
  let c : (∀ s : Fin k, Fin (dims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin k) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ degs : (j : { j : Fin k // j ≠ out }) → Fin (L j.1),
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = out then
            if hlt : (∑ j : { j : Fin k // j ≠ out }, (degs j).1) < dims s then
              Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (degs j).1, hlt⟩ : Fin (dims s)) (1 : K)
            else 0
          else
            Pi.single (⟨(degs ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ :
              Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]; dsimp only [c]
  let deg0 : (j : { j : Fin k // j ≠ out }) → Fin (L j.1) := fun j =>
    ⟨(idx j.1).1, by have h := (idx j.1).2; simp only [if_neg j.2] at h; exact h⟩
  have hsum_deg0 : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) =
      ∑ j ∈ Finset.univ.erase out, (idx j).1 :=
    (Finset.sum_subtype (Finset.univ.erase out) (fun j => by simp) (fun j => (idx j).1)).symm
  have hsum_lt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims out := by
    rw [hsum_deg0]; simp only [dims, ↓reduceIte, outDim]
    have hne : (Finset.univ.erase out).Nonempty := by
      have hcard : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have hne' : j ≠ out := Finset.ne_of_mem_erase hj
      have h := (idx j).2; simp only [if_neg hne'] at h; exact h
  rw [Finset.sum_eq_single deg0]
  · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hrest : (∏ s ∈ Finset.univ.erase out,
        (if hs : s = out then
          if hlt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims s then
            (Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (deg0 j).1, hlt⟩ : Fin (dims s)) (1 : K) :
              finSpace K dims s)
          else 0
        else
          Pi.single (⟨(deg0 ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (deg0 ⟨s, hs⟩).2⟩ :
            Fin (dims s)) (1 : K)) (idx s)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      rw [dif_neg (Finset.ne_of_mem_erase hs)]; exact Pi.single_eq_same _ _
    rw [hrest, mul_one, dif_pos rfl, dif_pos hsum_lt, Pi.single_apply]
    by_cases hcond : (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1
    · rw [if_pos hcond, if_pos (Fin.ext (by simpa [hsum_deg0] using hcond))]
    · rw [if_neg hcond, if_neg (fun h => hcond (by simpa [hsum_deg0] using congrArg Fin.val h))]
  · intro degs _ hne
    have hex : ∃ j : { j : Fin k // j ≠ out }, degs j ≠ deg0 j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨⟨j₀, hj₀⟩, hjne⟩ := hex
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [dif_neg hj₀]
    have hne' : idx j₀ ≠ ⟨(degs ⟨j₀, hj₀⟩).1, by
        simp only [if_neg hj₀]; exact (degs ⟨j₀, hj₀⟩).2⟩ :=
      fun h => hjne (Fin.ext (congrArg Fin.val h).symm)
    simp [Pi.single_eq_of_ne hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyMulKObj_ne_zero {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    (polyMulKObj K out L).t ≠ 0 := by
  rw [polyMulKObj_eq_coordTensor hk out L hL, coordTensor_t_ne_zero_iff]
  have hout_pos : 0 < ∑ j ∈ Finset.univ.erase out, L j := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  exact ⟨fun s => ⟨0, by by_cases hs : s = out <;> simp [hs, hout_pos, hL]⟩, by simp⟩

private lemma polyMulKObj_mono {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (hle : ∀ j : Fin k, j ≠ out → L₁ j ≤ L₂ j) :
    MME.TensorObj.Restrict (polyMulKObj K out L₁) (polyMulKObj K out L₂) := by
  have hL₂ : ∀ j : Fin k, j ≠ out → 0 < L₂ j := fun j hj =>
    lt_of_lt_of_le (hL₁ j hj) (hle j hj)
  rw [polyMulKObj_eq_coordTensor hk out L₁ hL₁, polyMulKObj_eq_coordTensor hk out L₂ hL₂,
    coordTensor_restrict_iff]
  let d₁ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₁ j else L₁ s
  let d₂ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₂ j else L₂ s
  have hd_le : ∀ s : Fin k, d₁ s ≤ d₂ s := fun s => by
    dsimp only [d₁, d₂]; split_ifs with hs
    · exact Finset.sum_le_sum fun j hj => hle j (Finset.ne_of_mem_erase hj)
    · exact hle s hs
  refine ⟨fun s i j => if i.1 = j.1 then 1 else 0, fun idx₁ => ?_⟩
  let idx₂₀ : ∀ s : Fin k, Fin (d₂ s) := fun s => ⟨(idx₁ s).1, lt_of_lt_of_le (idx₁ s).2 (hd_le s)⟩
  rw [Finset.sum_eq_single idx₂₀]
  · simp [idx₂₀]
  · intro idx₂ _ hne
    have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun s => Fin.ext (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyMulKObj_congr_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (heq : ∀ j : Fin k, j ≠ out → L₁ j = L₂ j) :
    MME.TensorObj.Isomorphic (polyMulKObj K out L₁) (polyMulKObj K out L₂) :=
  ⟨polyMulKObj_mono hk out hL₁ fun j hj => (heq j hj).le,
   polyMulKObj_mono hk out (fun j hj => by rw [← heq j hj]; exact hL₁ j hj) fun j hj => (heq j hj).ge⟩

private lemma relabelObj_diagObj_restrict {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d' → Fin d) (q : ℕ) :
    MME.TensorObj.Restrict (relabelObj K f (MME.TensorObj.diagObj K d' q))
      (MME.TensorObj.diagObj K d q) := by
  let g (s : Fin d) : (Fin q → K) →ₗ[K]
      PiTensorProduct K (fun i : { a : Fin d' // f a = s } => Fin q → K) :=
    { toFun := fun v => ∑ j : Fin q, v j • tprod K (fun _ => (Pi.single j (1 : K) : Fin q → K))
      map_add' := fun u v => by
        simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; rfl }
  refine ⟨g, ?_⟩
  let L := PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' q))
  change PiTensorProduct.map g
      (∑ j : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single j (1 : K))) =
    L (∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K d' q).V) (fun _ => Pi.single j (1 : K)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiTensorProduct.map_tprod]
  dsimp only [L]
  let v : ∀ i : Fin d', (MME.TensorObj.diagObj K d' q).V i := fun _ => Pi.single j (1 : K)
  have hlift : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' q))
      (tprod K v) = relabelMultilinear K f (MME.TensorObj.diagObj K d' q) v :=
    PiTensorProduct.lift.tprod v
  erw [hlift]
  change tprod K (fun s : Fin d => g s (Pi.single j (1 : K))) =
    tprod K (fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } => (Pi.single j (1 : K) : Fin q → K)))
  congr 1; funext s
  change ∑ j' : Fin q, (Pi.single j (1 : K) : Fin q → K) j' •
      tprod K (fun _ : { a : Fin d' // f a = s } => (Pi.single j' (1 : K) : Fin q → K)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma relabelObj_id_iso {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (relabelObj K id X) X := by
  let := X.acg; let := X.mod
  let e (s : Fin d) :
      PiTensorProduct K (fun i : { a : Fin d // a = s } => X.V i.1) ≃ₗ[K] X.V s :=
    have : Unique { a : Fin d // a = s } :=
      { default := ⟨s, rfl⟩, uniq := fun ⟨a, ha⟩ => Subtype.ext ha }
    PiTensorProduct.subsingletonEquiv (⟨s, rfl⟩ : { a : Fin d // a = s })
  refine iso_of_linearEquivs (X := relabelObj K id X) (Y := X) e ?_
  have key : PiTensorProduct.map (fun s => (e s).toLinearMap) ∘ₗ
      PiTensorProduct.lift (relabelMultilinear K id X) = LinearMap.id := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, LinearMap.id_apply]
    change PiTensorProduct.map (fun s => (e s).toLinearMap)
        (tprod K fun j : Fin d => tprod K (fun i : { a : Fin d // a = j } => v i.1)) =
      tprod K v
    rw [PiTensorProduct.map_tprod]
    congr 1; funext s
    let : Unique { a : Fin d // a = s } :=
      { default := ⟨s, rfl⟩, uniq := fun ⟨a, ha⟩ => Subtype.ext ha }
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  exact LinearMap.congr_fun key X.t

/-! ### General `polyMulKObj` Lagrange upper bound, supermultiplicativity, and `polyProfile` -/

private lemma polyMulKObj_restrict_diag {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 2 ≤ k) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    MME.TensorObj.Restrict (polyMulKObj K out L)
      (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) := by
  set N : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  rw [polyMulKObj_eq_coordTensor hk out L hL, diagObj_eq_coordTensor (by omega : 0 < k) N,
    coordTensor_restrict_iff]
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let α : Fin N → K := fun q => emb q.1
  have hα_inj : Set.InjOn α ↑(Finset.univ : Finset (Fin N)) := fun i _ j _ h =>
    Fin.ext (emb.injective h)
  let w : Fin N → Fin N → K := fun q ℓ => (Lagrange.basis Finset.univ α q).coeff ℓ.1
  have hlag : ∀ (deg : ℕ) (hdeg : deg < N) (ℓ : Fin N),
      ∑ q : Fin N, (α q) ^ deg * w q ℓ = if ℓ.1 = deg then 1 else 0 := by
    intro deg hdeg ℓ
    let P : Polynomial K := Polynomial.X ^ deg
    have hPdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]; exact_mod_cast hdeg
    have hinterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P :=
      (Lagrange.eq_interpolate hα_inj hPdeg).symm
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ℓ.1) hinterp
    simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      P, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, w] using hcoeff
  let dims : Fin k → ℕ := fun s => if s = out then N else L s
  let M : ∀ s : Fin k, Fin (dims s) → Fin N → K := fun s i q =>
    if hs : s = out then
      w q (⟨i.1, by have := i.2; simpa [dims, hs] using this⟩ : Fin N)
    else (α q) ^ i.1
  refine ⟨M, fun idx => ?_⟩
  have hdeg_lt : ∑ j ∈ Finset.univ.erase out, (idx j).1 < N := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have h := (idx j).2; simpa [dims, Finset.ne_of_mem_erase hj] using h
  have hdiag_sum :
      (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
      ∑ q : Fin N, ∏ s : Fin k, M s (idx s) q := by
    have hfilt : (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
        ∑ idx₂ ∈ Finset.univ.filter (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩),
          ∏ s : Fin k, M s (idx s) (idx₂ s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun f : Fin k → Fin N => ¬ ∀ s, f s = f ⟨0, by omega⟩),
          (if ∀ s : Fin k, x s = x ⟨0, by omega⟩ then (1 : K) else 0) *
            ∏ s : Fin k, M s (idx s) (x s) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun q _ => q) (fun _ _ => by simp)
      (fun _ _ _ _ h => congrFun h ⟨0, by omega⟩) (fun f hf => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨f ⟨0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), funext fun s => (hf s).symm⟩
  rw [hdiag_sum]
  let outFin : Fin N := ⟨(idx out).1, by have := (idx out).2; simpa [dims] using this⟩
  have hprod_eq : ∀ q : Fin N,
      (∏ s : Fin k, M s (idx s) q) =
      (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) * w q outFin := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hout : M out (idx out) q = w q outFin := by simp [M, outFin]
    have hrest : (∏ s ∈ Finset.univ.erase out, M s (idx s) q) =
        (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun s hs => by simp [M, Finset.ne_of_mem_erase hs]
    rw [hout, hrest, mul_comm]
  simp_rw [hprod_eq]
  exact (hlag _ hdeg_lt outFin).symm

private lemma polyMulKObj_eval_le_scale_log_sum {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    P.eval (polyMulKObj K out L) ≤
      P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) := by
  have hne : (Finset.univ.erase out).Nonempty := by
    have : (Finset.univ.erase out).card = k - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne
  have hNpos : 0 < ∑ j ∈ Finset.univ.erase out, L j :=
    lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  calc P.eval (polyMulKObj K out L)
      ≤ P.eval (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) :=
        pb_eval_mono P (polyMulKObj_restrict_diag (by omega) out L hL)
          (polyMulKObj_ne_zero (by omega) out L hL)
    _ = P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) :=
        pb_eval_diag P hNpos

private lemma max_zero_sum_ge {α : Type*} (A : Finset α) (x : α → ℤ)
    (hx : ∀ j ∈ A, x j ≠ 0) :
    max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) ∧
      (∑ j ∈ A, max 0 (x j) = max 0 (∑ j ∈ A, x j) ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, 0 < x j₁ ↔ 0 < x j₂) := by
  have hle : max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) :=
    max_le (Finset.sum_nonneg fun j _ => le_max_left 0 (x j))
      (Finset.sum_le_sum fun j _ => le_max_right 0 (x j))
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq j₁ hj₁ j₂ hj₂
    suffices h1 : ∀ a ∈ A, ∀ b ∈ A, 0 < x a → 0 < x b by
      exact ⟨h1 j₁ hj₁ j₂ hj₂, h1 j₂ hj₂ j₁ hj₁⟩
    intro a ha b hb hxa
    by_contra hxb
    have hxb_neg : x b < 0 := lt_of_le_of_ne (not_lt.mp hxb) (hx b hb)
    by_cases hsum : 0 < ∑ j ∈ A, x j
    · rw [max_eq_right (le_of_lt hsum)] at heq
      have hdiff : ∑ j ∈ A, (max 0 (x j) - x j) = 0 := by
        rw [Finset.sum_sub_distrib, heq, sub_self]
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le_max_right 0 (x j)))).mp hdiff b hb
      have : max 0 (x b) = 0 := max_eq_left (le_of_lt hxb_neg)
      omega
    · rw [max_eq_left (not_lt.mp hsum)] at heq
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_left 0 (x j))).mp heq a ha
      have : max 0 (x a) = x a := max_eq_right (le_of_lt hxa)
      omega
  · intro hsame
    rcases A.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    · by_cases hpos : 0 < x j₀
      · have hall : ∀ j ∈ A, 0 < x j := fun j hj => (hsame j hj j₀ hj₀).mpr hpos
        rw [max_eq_right (Finset.sum_nonneg fun j hj => le_of_lt (hall j hj))]
        exact Finset.sum_congr rfl fun j hj => max_eq_right (le_of_lt (hall j hj))
      · have hall : ∀ j ∈ A, x j ≤ 0 := fun j hj =>
          not_lt.mp fun h => hpos ((hsame j hj j₀ hj₀).mp h)
        rw [max_eq_left (Finset.sum_nonpos hall)]
        exact Finset.sum_eq_zero fun j hj => max_eq_left (hall j hj)

private lemma polyMulKObj_supermul {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k)
    {q : ℕ} (hq : 1 ≤ q) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 1 ≤ L j) :
    P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) ≤
      P.eval (polyMulKObj K out (fun j => q * L j)) := by
  let A : Finset (Fin k) := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  let S : ℕ := ∑ j ∈ A, L j
  have hqL : ∀ j : Fin k, j ≠ out → 0 < q * L j := fun j hj => Nat.mul_pos (by omega) (hL j hj)
  have hLpos : ∀ j : Fin k, j ≠ out → 0 < L j := fun j hj => hL j hj
  have hSpos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  have hqS : ∑ j ∈ A, (q * L j) = q * S := by rw [← Finset.mul_sum]
  let posNat (z : ℤ) : ℕ := (max 0 z).toNat
  let dims : Fin k → ℕ := fun s => if s = out then ∑ j ∈ A, q * L j else q * L s
  let wIn (j : Fin k) (μ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (μ : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))
  let wOut (ℓ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (ℓ : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))
  have hsum_z_eq : ∀ (idx : ∀ s : Fin k, Fin (dims s)), (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ∀ p : ℕ, (∑ j ∈ A, (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)) := by
    intro idx heq p
    rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [S, Nat.cast_sum]
  have hle_p : ∀ (idx : ∀ s : Fin k, Fin (dims s)), (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ∀ p ∈ Finset.Ico 1 q,
        posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ≤
        ∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
    intro idx heq p _
    have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
    have h1 := (max_zero_sum_ge A _ hnz).1
    rw [hsum_z_eq idx heq p] at h1
    have hcast : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℤ)) ≤
        ∑ j ∈ A, (posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℤ) := by
      simp only [posNat, Int.toNat_of_nonneg (le_max_left 0 _)]; exact h1
    exact_mod_cast hcast
  have hexp_ge : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      wOut (idx out).1 ≤ ∑ j ∈ A, wIn j (idx j).1 := by
    intro idx heq; simp only [wOut, wIn]; rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p hp => hle_p idx heq p hp
  have hexp_zero_iff : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂) := by
    intro idx heq
    have hge := hexp_ge idx heq
    rw [show (∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∑ j ∈ A, wIn j (idx j).1 = wOut (idx out).1 by omega]
    simp only [wIn, wOut]; rw [Finset.sum_comm]
    have hsum_eq : (∑ p ∈ Finset.Ico 1 q, ∑ j ∈ A,
          posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        ∑ p ∈ Finset.Ico 1 q,
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ↔
        ∀ p ∈ Finset.Ico 1 q,
          (∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) :=
      ⟨fun h p hp => ((Finset.sum_eq_sum_iff_of_le (hle_p idx heq)).mp h.symm p hp).symm,
       fun h => Finset.sum_congr rfl h⟩
    rw [hsum_eq]
    have hp_iff : ∀ p ∈ Finset.Ico 1 q,
        ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
        (∀ j₁ ∈ A, ∀ j₂ ∈ A, p ≤ (idx j₁).1 / L j₁ ↔ p ≤ (idx j₂).1 / L j₂) := by
      intro p _
      have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
      have hnat_int :
          ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
          ((∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) := by
        have h1 : ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℕ) : ℤ) =
            ∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
          push_cast; exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (le_max_left 0 _)
        have h2 : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℕ) : ℤ) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) :=
          Int.toNat_of_nonneg (le_max_left 0 _)
        rw [← h1, ← h2]; exact Nat.cast_inj.symm
      rw [hnat_int, ← hsum_z_eq idx heq p, (max_zero_sum_ge A _ hnz).2]
      have hpos_div : ∀ j ∈ A,
          0 < 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ↔ p ≤ (idx j).1 / L j := by
        intro j hj
        rw [Nat.le_div_iff_mul_le (hL j (Finset.ne_of_mem_erase hj))]
        constructor <;> intro h
        · exact_mod_cast (show (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) by omega)
        · have : (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) := by exact_mod_cast h
          omega
      exact ⟨fun hall j₁ hj₁ j₂ hj₂ => by rw [← hpos_div j₁ hj₁, ← hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂,
        fun hall j₁ hj₁ j₂ hj₂ => by rw [hpos_div j₁ hj₁, hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂⟩
    have hdiv_lt : ∀ j ∈ A, (idx j).1 / L j < q := fun j hj => by
      have hlt := (idx j).2; simp only [dims, if_neg (Finset.ne_of_mem_erase hj)] at hlt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm q (L j)))
    constructor
    · intro hall j₁ hj₁ j₂ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (idx j₂).1 / L j₂ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt), hdiv_lt j₂ hj₂⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mpr (le_refl _); omega
      · have hp : (idx j₁).1 / L j₁ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hgt), hdiv_lt j₁ hj₁⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mp (le_refl _); omega
    · intro heq' p hp
      exact (hp_iff p hp).mpr fun j₁ hj₁ j₂ hj₂ => by rw [heq' j₁ hj₁ j₂ hj₂]
  let cPoly : (∀ s : Fin k, Fin (dims s)) → Polynomial K := fun idx =>
    if (idx out).1 = ∑ j ∈ A, (idx j).1 then
      Polynomial.X ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
    else 0
  have hdegen : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K dims (fun idx => (cPoly idx).eval ε))
        (polyMulKObj K out (fun j => q * L j)) := by
    intro ε hε
    rw [polyMulKObj_eq_coordTensor (by omega) out (fun j => q * L j) hqL]
    refine coordTensor_restrict_diag_scale _ _
      (fun s i => if s = out then (ε⁻¹) ^ (wOut i.1) else ε ^ (wIn s i.1)) fun idx => ?_
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · change (cPoly idx).eval ε =
          (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) *
            ∏ s : Fin k, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)
      simp only [cPoly, if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
      have hrest_w : (∏ s ∈ A, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)) =
          ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs)
      rw [if_pos rfl, hrest_w]
      have hge := hexp_ge idx hcond
      have hadd : ∑ j ∈ A, wIn j (idx j).1 =
          ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) + wOut (idx out).1 := by omega
      calc ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
          = ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) *
              ((ε⁻¹ * ε) ^ (wOut (idx out).1)) := by rw [inv_mul_cancel₀ hε, one_pow, mul_one]
        _ = (ε⁻¹) ^ (wOut (idx out).1) *
              (ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) * ε ^ (wOut (idx out).1)) := by
            rw [mul_pow]; ring
        _ = (ε⁻¹) ^ (wOut (idx out).1) * ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
            rw [← pow_add, ← hadd]
    · change (cPoly idx).eval ε = (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) * _
      simp [cPoly, hcond]
  let c0 : (∀ s : Fin k, Fin (dims s)) → K := fun idx => (cPoly idx).eval 0
  have hc0_eq : ∀ idx : ∀ s : Fin k, Fin (dims s),
      c0 idx = if (idx out).1 = ∑ j ∈ A, (idx j).1 ∧
          ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂ then 1 else 0 := by
    intro idx; dsimp only [c0, cPoly]
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · simp only [if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
      exact if_congr ((hexp_zero_iff idx hcond).trans (by simp [hcond])) rfl rfl
    · simp [hcond]
  let baseDims : Fin k → ℕ := fun s => if s = out then S else L s
  let baseC : (∀ s : Fin k, Fin (baseDims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ A, (idx j).1 then 1 else 0
  let kronTarget := coordTensor K (fun s => q * baseDims s) fun idx =>
    (if ∀ s : Fin k, (finProdFinEquiv.symm (idx s)).1 =
        (finProdFinEquiv.symm (idx ⟨0, by omega⟩)).1 then (1 : K) else 0) *
    baseC (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hkron_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) kronTarget := by
    rw [diagObj_eq_coordTensor (by omega : 0 < k) q, polyMulKObj_eq_coordTensor (by omega) out L hLpos]
    exact coordTensor_kron_iso _ _
  have hkron_restrict : MME.TensorObj.Restrict kronTarget (coordTensor K dims c0) := by
    rw [coordTensor_restrict_iff]
    have hmul_dims : ∀ s : Fin k, q * baseDims s = dims s := fun s => by
      dsimp only [baseDims, dims]
      split_ifs with hs
      · exact hqS.symm
      · rfl
    refine ⟨fun s i j =>
      if (finProdFinEquiv.symm i).1.1 * baseDims s + (finProdFinEquiv.symm i).2.1 = j.1 then 1 else 0,
      fun idx₁ => ?_⟩
    let b₀ : Fin k → Fin q := fun s => (finProdFinEquiv.symm (idx₁ s)).1
    let r₀ : ∀ s : Fin k, Fin (baseDims s) := fun s => (finProdFinEquiv.symm (idx₁ s)).2
    have hlt_j : ∀ s : Fin k, (b₀ s).1 * baseDims s + (r₀ s).1 < dims s := fun s => by
      rw [← hmul_dims s]; have := (b₀ s).2; have := (r₀ s).2; nlinarith
    let idx₂₀ : ∀ s : Fin k, Fin (dims s) := fun s => ⟨(b₀ s).1 * baseDims s + (r₀ s).1, hlt_j s⟩
    rw [Finset.sum_eq_single idx₂₀]
    · rw [Finset.prod_eq_one (fun s _ => if_pos rfl), mul_one, hc0_eq]
      have hdiv_r0 : ∀ j ∈ A, (idx₂₀ j).1 / L j = (b₀ j).1 := fun j hj => by
        have hne : j ≠ out := Finset.ne_of_mem_erase hj
        have hbd : baseDims j = L j := if_neg hne
        have hr_lt : (r₀ j).1 < L j := by rw [← hbd]; exact (r₀ j).2
        have hmul_eq : (b₀ j).1 * baseDims j + (r₀ j).1 = (b₀ j).1 * L j + (r₀ j).1 := by congr 2
        change ((b₀ j).1 * baseDims j + (r₀ j).1) / L j = (b₀ j).1
        rw [hmul_eq, mul_comm, Nat.mul_add_div (hL j hne), Nat.div_eq_of_lt hr_lt, add_zero]
      change (if ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩ then (1 : K) else 0) * baseC r₀ = _
      by_cases hall : ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩
      · have hall_A : ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx₂₀ j₁).1 / L j₁ = (idx₂₀ j₂).1 / L j₂ :=
          fun j₁ hj₁ j₂ hj₂ => by rw [hdiv_r0 j₁ hj₁, hdiv_r0 j₂ hj₂, hall j₁, hall j₂]
        have hsum_eq : (idx₂₀ out).1 = ∑ j ∈ A, (idx₂₀ j).1 ↔
            (r₀ out).1 = ∑ j ∈ A, (r₀ j).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ ⟨0, by omega⟩).1 * S + (r₀ out).1 := by
            change (b₀ out).1 * baseDims out + (r₀ out).1 = _; rw [hall out]; simp [baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) = (b₀ ⟨0, by omega⟩).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) = ∑ j ∈ A, ((b₀ ⟨0, by omega⟩).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall j]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hout_val, hsum_val]; omega
        rw [if_pos hall, one_mul]; dsimp only [baseC]
        exact if_congr ⟨fun h => ⟨hsum_eq.mpr h, hall_A⟩, fun h => hsum_eq.mp h.1⟩ rfl rfl
      · rw [if_neg hall, zero_mul]; symm; apply if_neg; rintro ⟨hsum_eq, hall_A⟩; apply hall
        obtain ⟨j₀, hj₀⟩ := hA_ne
        have hall_b_A : ∀ j ∈ A, (b₀ j).1 = (b₀ j₀).1 := fun j hj => by
          rw [← hdiv_r0 j hj, ← hdiv_r0 j₀ hj₀]; exact hall_A j hj j₀ hj₀
        have hout_b : (b₀ out).1 = (b₀ j₀).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ out).1 * S + (r₀ out).1 := by simp [idx₂₀, baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) = (b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) = ∑ j ∈ A, ((b₀ j₀).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall_b_A j hj]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hr_out_lt : (r₀ out).1 < S := by
            have := (r₀ out).2; simp only [baseDims, ↓reduceIte] at this; exact this
          have hsum_r_lt : ∑ j ∈ A, (r₀ j).1 < S :=
            Finset.sum_lt_sum_of_nonempty ⟨j₀, hj₀⟩ fun j hj => by
              have := (r₀ j).2; simp only [baseDims, if_neg (Finset.ne_of_mem_erase hj)] at this; exact this
          have heq_div : ((b₀ out).1 * S + (r₀ out).1) / S =
              ((b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1) / S := by rw [← hout_val, ← hsum_val, hsum_eq]
          rw [mul_comm (b₀ out).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hr_out_lt, add_zero,
            mul_comm (b₀ j₀).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hsum_r_lt, add_zero] at heq_div
          exact heq_div
        have hall_eq_j0 : ∀ s : Fin k, b₀ s = b₀ j₀ := fun s => Fin.ext <| by
          by_cases hs : s = out
          · subst hs; exact hout_b
          · exact hall_b_A s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
        intro s; rw [hall_eq_j0 s, hall_eq_j0 ⟨0, by omega⟩]
    · intro idx₂ _ hne
      have hex : ∃ s, (idx₂₀ s).1 ≠ (idx₂ s).1 := by
        by_contra hall; push Not at hall; exact hne (funext fun s => Fin.ext (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)).t ≠ 0 := by
    intro h0
    have hkt_ne : kronTarget.t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => ⟨0, Nat.mul_pos (by omega)
        (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩, ?_⟩
      have h0_pair : ∀ s : Fin k, finProdFinEquiv.symm (⟨0, Nat.mul_pos (by omega)
          (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩ :
          Fin (q * baseDims s)) = (⟨0, by omega⟩, ⟨0, by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs⟩) := by
        intro s; rw [Equiv.symm_apply_eq]; apply Fin.ext; change (0 : ℕ) + baseDims s * 0 = 0; omega
      simp [h0_pair, baseC]
    obtain ⟨f, hf⟩ := hkron_iso.2; rw [h0, map_zero] at hf; exact hkt_ne hf.symm
  have hc0_ne : (coordTensor K dims c0).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin k, Fin (dims s) := fun s => ⟨0, by
      dsimp only [dims]
      by_cases hs : s = out
      · rw [if_pos hs, hqS]; exact Nat.mul_pos (by omega) hSpos
      · rw [if_neg hs]; exact hqL s hs⟩
    refine ⟨idx0, ?_⟩
    rw [hc0_eq idx0]; simp [idx0]
  have hstep1 := pb_eval_mono P (hkron_iso.1.trans hkron_restrict) hkron_ne
  have hstep2 := pb_poly_degen P dims cPoly (polyMulKObj K out (fun j => q * L j))
    (polyMulKObj_ne_zero (by omega) out (fun j => q * L j) hqL) hc0_ne hdegen
  have heval_kron : P.eval (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) =
      P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) := by
    rw [pb_eval_kron P (diagObj_ne_zero (by omega : 0 < k) (by omega))
        (polyMulKObj_ne_zero (by omega) out L hLpos),
      pb_eval_diag P (by omega)]
  linarith

/-! ### General `polyProfile` for any `k ≥ 2`, `P : Price K k hk`, `out : Fin k` -/

private def polyProfile {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) (t : Fin k → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
    r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }

private lemma polyProfile_set_nonempty {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
      r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }.Nonempty := by
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  let M : ℕ := max 1 (A.sup fun j => ⌈(t j)⁻¹⌉₊)
  refine ⟨_, M, by omega, fun j hj => ?_, rfl⟩
  have hjA : j ∈ A := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hle : ⌈(t j)⁻¹⌉₊ ≤ M := le_trans (Finset.le_sup (f := fun j => ⌈(t j)⁻¹⌉₊) hjA) (le_max_right 1 _)
  have h1 : (t j)⁻¹ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h2 : (1 : ℝ) ≤ (M : ℝ) * t j := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt (ht j hj))
    rwa [inv_mul_cancel₀ (ne_of_gt (ht j hj))] at this
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.floor_pos.mpr h2))

private lemma polyProfile_set_bddAbove {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    BddAbove { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
      r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) } := by
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  have hSpos : 0 < ∑ j ∈ A, t j := Finset.sum_pos (fun j hj => ht j (Finset.ne_of_mem_erase hj)) hA_ne
  refine ⟨P.scale * Real.log (∑ j ∈ A, t j), ?_⟩
  rintro r ⟨N, hNpos, hfloor, rfl⟩
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hle := polyMulKObj_eval_le_scale_log_sum hk P out (fun j => ⌊(N : ℝ) * t j⌋₊) hfloor
  have hsum_le : ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * ∑ j ∈ A, t j := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      Nat.floor_le (mul_nonneg hN_r.le (ht j (Finset.ne_of_mem_erase hj)).le)
  have hsum_pos : (0 : ℝ) < ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_pos (fun j hj => hfloor j (Finset.ne_of_mem_erase hj)) hA_ne
  have hlog : Real.log ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log (∑ j ∈ A, t j) := by
    rw [← Real.log_mul hN_r.ne' hSpos.ne']
    exact Real.log_le_log hsum_pos hsum_le
  have hsc := pb_scale_nonneg P
  nlinarith

private lemma polyProfile_tendsto {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    Tendsto (fun N : ℕ =>
      P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ))
      atTop (𝓝 (polyProfile P out t)) := by
  let A := Finset.univ.erase out
  let S_set := { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
    r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }
  have hne := polyProfile_set_nonempty P out ht
  have hbdd := polyProfile_set_bddAbove P out ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r₀, ⟨M, hMpos, hMfloor, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S_set) (half_pos hε))
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hlog_tend : Tendsto (fun N : ℕ => P.scale * Real.log (((N / M) * M : ℕ) / (N : ℝ))) atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun N : ℕ => (((N / M) * M : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun N : ℕ => 1 - (M : ℝ) / (N : ℝ)) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (M : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_ge_atTop M] with N hNM
        have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hM_r (by exact_mod_cast hNM)
        have hrem : N % M < M := Nat.mod_lt N hMpos
        have hdiv : (N / M) * M + N % M = N := by rw [mul_comm]; exact Nat.div_add_mod N M
        have h1 : (N : ℝ) - (M : ℝ) ≤ (((N / M) * M : ℕ) : ℝ) := by
          have : N ≤ (N / M) * M + M := by omega
          have : (N : ℝ) ≤ (((N / M) * M : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast this
          linarith
        rw [le_div_iff₀ hNpos, sub_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']; linarith
      · filter_upwards [eventually_ge_atTop M] with N hNM
        have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hM_r (by exact_mod_cast hNM)
        rw [div_le_one hNpos]
        exact_mod_cast Nat.div_mul_le_self N M
    have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hq_tend
    rw [Real.log_one] at hlog1
    simpa using hlog1.const_mul P.scale
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlog_tend) (ε / 2) (half_pos hε)
  refine ⟨max M N₁, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le hMpos hNM
  have hNfloor : ∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊ := fun j hj =>
    le_trans (hMfloor j hj) (Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hNM) (ht j hj).le))
  have hcongr : P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) =
      P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) :=
    pb_eval_iso P (polyMulKObj_congr_iso (by omega) out (fun j hj => by omega)
      (fun j hj => max_eq_right (hNfloor j hj)))
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
      (polyMulKObj_ne_zero (by omega) out _ hNfloor)
  have hup : P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) ≤
      polyProfile P out t := by
    rw [hcongr]
    exact le_csSup hbdd ⟨N, hNpos, hNfloor, rfl⟩
  let q := N / M
  have hqpos : 1 ≤ q := Nat.div_pos hNM hMpos
  have hqM_le : q * M ≤ N := Nat.div_mul_le_self N M
  have hmul_floor : ∀ j : Fin k, j ≠ out → q * ⌊(M : ℝ) * t j⌋₊ ≤ ⌊(N : ℝ) * t j⌋₊ := fun j hj => by
    have h1 : (q : ℝ) * (⌊(M : ℝ) * t j⌋₊ : ℝ) ≤ (q : ℝ) * ((M : ℝ) * t j) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hM_r.le (ht j hj).le)) (Nat.cast_nonneg q)
    have h2 : (q : ℝ) * ((M : ℝ) * t j) ≤ (N : ℝ) * t j := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqM_le) (ht j hj).le
    exact Nat.le_floor (by push_cast; exact h1.trans h2)
  have hmono := pb_eval_mono P (polyMulKObj_mono (by omega) out
      (fun j hj => Nat.mul_pos (by omega) (hMfloor j hj)) hmul_floor)
    (polyMulKObj_ne_zero (by omega) out _ fun j hj => Nat.mul_pos (by omega) (hMfloor j hj))
  have hsup := polyMulKObj_supermul hk P out hqpos (fun j => ⌊(M : ℝ) * t j⌋₊) hMfloor
  have hlog_split : P.scale * Real.log (q : ℝ) + P.scale * Real.log (M : ℝ) - P.scale * Real.log (N : ℝ) =
      P.scale * Real.log (((q * M : ℕ) : ℝ) / (N : ℝ)) := by
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hqM_r : (0 : ℝ) < ((q * M : ℕ) : ℝ) := by push_cast; exact mul_pos hq_r hM_r
    rw [Real.log_div hqM_r.ne' hN_r.ne', Nat.cast_mul, Real.log_mul hq_r.ne' hM_r.ne']; ring
  have hlow_err := hN₁ N hNN₁
  rw [Real.dist_eq, sub_zero] at hlow_err
  have hlow_err' : -(ε / 2) < P.scale * Real.log (((q * M : ℕ) : ℝ) / (N : ℝ)) := by
    have := (abs_lt.mp hlow_err).1; exact this
  rw [Real.dist_eq, abs_lt]
  constructor
  · change -(ε) < P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
      P.scale * Real.log (N : ℝ) - polyProfile P out t
    rw [hcongr]
    change -(ε) < _ - sSup S_set
    linarith
  · linarith

private lemma polyProfile_le_scale_log_sum {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    polyProfile P out t ≤ P.scale * Real.log (∑ j ∈ Finset.univ.erase out, t j) := by
  refine csSup_le (polyProfile_set_nonempty P out ht) ?_
  rintro r ⟨N, hNpos, hfloor, rfl⟩
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hSpos : 0 < ∑ j ∈ A, t j := Finset.sum_pos (fun j hj => ht j (Finset.ne_of_mem_erase hj)) hA_ne
  have hle := polyMulKObj_eval_le_scale_log_sum hk P out (fun j => ⌊(N : ℝ) * t j⌋₊) hfloor
  have hsum_le : ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * ∑ j ∈ A, t j := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => Nat.floor_le (mul_nonneg hN_r.le (ht j (Finset.ne_of_mem_erase hj)).le)
  have hsum_pos : (0 : ℝ) < ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_pos (fun j hj => hfloor j (Finset.ne_of_mem_erase hj)) hA_ne
  have hlog : Real.log ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log (∑ j ∈ A, t j) := by
    rw [← Real.log_mul hN_r.ne' hSpos.ne']; exact Real.log_le_log hsum_pos hsum_le
  have hsc := pb_scale_nonneg P
  nlinarith

private lemma eval_polyMulKObj_le_polyProfile {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 1 ≤ L j) :
    P.eval (polyMulKObj K out L) ≤ polyProfile P out (fun j => (L j : ℝ)) := by
  have ht : ∀ j, j ≠ out → 0 < (L j : ℝ) := fun j hj => by exact_mod_cast hL j hj
  have hbdd := polyProfile_set_bddAbove P out ht
  have hmem : P.eval (polyMulKObj K out L) ∈
      { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * (L j : ℝ)⌋₊) ∧
        r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * (L j : ℝ)⌋₊)) - P.scale * Real.log (N : ℝ) } := by
    refine ⟨1, Nat.one_pos, fun j hj => ?_, ?_⟩
    · simp [hL j hj]
    · simp only [Nat.cast_one, one_mul, Nat.floor_natCast, Real.log_one, mul_zero, sub_zero]
  exact le_csSup hbdd hmem

private lemma polyProfile_mono {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, j ≠ out → 0 < t j) (hle : ∀ j, j ≠ out → t j ≤ t' j) :
    polyProfile P out t ≤ polyProfile P out t' := by
  have ht' : ∀ j, j ≠ out → 0 < t' j := fun j hj => lt_of_lt_of_le (ht j hj) (hle j hj)
  refine le_of_tendsto_of_tendsto (polyProfile_tendsto P out ht) (polyProfile_tendsto P out ht') ?_
  filter_upwards with N
  have h1 := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega)
      (fun j hj => max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left (hle j hj) (Nat.cast_nonneg N)))))
    (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
  linarith

private lemma polyProfile_congr {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, j ≠ out → 0 < t j) (heq : ∀ j, j ≠ out → t j = t' j) :
    polyProfile P out t = polyProfile P out t' :=
  le_antisymm (polyProfile_mono P out ht fun j hj => (heq j hj).le)
    (polyProfile_mono P out (fun j hj => by rw [← heq j hj]; exact ht j hj) fun j hj => (heq j hj).ge)

private lemma polyProfile_scale {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j)
    {c : ℝ} (hc : 0 < c) :
    polyProfile P out (fun j => c * t j) = polyProfile P out t + P.scale * Real.log c := by
  have hct : ∀ j, j ≠ out → 0 < c * t j := fun j hj => mul_pos hc (ht j hj)
  have hlim_c := polyProfile_tendsto P out hct
  have hlim_t := polyProfile_tendsto P out ht
  have hM_top : Tendsto (fun N : ℕ => ⌊(N : ℝ) * c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  have hM1_top : Tendsto (fun N : ℕ => ⌊(N : ℝ) * c⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hM_top
  have hrat_lo : Tendsto (fun N : ℕ => (⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => c - 1 / (N : ℝ)) (h := fun _ => c) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [le_div_iff₀ hN_r, sub_mul, one_div_mul_cancel hN_r.ne']
      linarith [Nat.lt_floor_add_one ((N : ℝ) * c)]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_iff₀ hN_r, mul_comm]
      exact Nat.floor_le (by positivity)
  have hrat_hi : Tendsto (fun N : ℕ => ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    have h1 : (fun N : ℕ => ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)) =
        fun N : ℕ => (⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      funext N; push_cast; rw [add_div]
    rw [h1]
    simpa using hrat_lo.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlo : Tendsto (fun N : ℕ =>
      (P.eval (polyMulKObj K out (fun j => max 1 ⌊(⌊(N : ℝ) * c⌋₊ : ℝ) * t j⌋₊)) -
        P.scale * Real.log (⌊(N : ℝ) * c⌋₊ : ℝ)) +
      P.scale * Real.log ((⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ)))
      atTop (𝓝 (polyProfile P out t + P.scale * Real.log c)) :=
    (hlim_t.comp hM_top).add (((Real.continuousAt_log hc.ne').tendsto.comp hrat_lo).const_mul P.scale)
  have hhi : Tendsto (fun N : ℕ =>
      (P.eval (polyMulKObj K out (fun j => max 1 ⌊((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) * t j⌋₊)) -
        P.scale * Real.log ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ)) +
      P.scale * Real.log (((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 (polyProfile P out t + P.scale * Real.log c)) :=
    (hlim_t.comp hM1_top).add (((Real.continuousAt_log hc.ne').tendsto.comp hrat_hi).const_mul P.scale)
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto hlim_c hhi ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM1_r : (0 : ℝ) < ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ∀ j, j ≠ out → max 1 ⌊(N : ℝ) * (c * t j)⌋₊ ≤ max 1 ⌊((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) * t j⌋₊ := fun j hj => by
      refine max_le_max_left 1 (Nat.floor_mono ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (ht j hj).le
      push_cast; exact (Nat.lt_floor_add_one _).le
    have hm := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega) hle1)
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
    rw [Real.log_div hM1_r.ne' hN_r.ne']; linarith
  · refine le_of_tendsto_of_tendsto hlo hlim_c ?_
    filter_upwards [hM_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hMpos hN
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM_r : (0 : ℝ) < (⌊(N : ℝ) * c⌋₊ : ℝ) := by exact_mod_cast hMpos
    have hle1 : ∀ j, j ≠ out → max 1 ⌊(⌊(N : ℝ) * c⌋₊ : ℝ) * t j⌋₊ ≤ max 1 ⌊(N : ℝ) * (c * t j)⌋₊ := fun j hj => by
      refine max_le_max_left 1 (Nat.floor_mono ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hN_r.le hc.le)) (ht j hj).le
    have hm := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega) hle1)
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
    rw [Real.log_div hM_r.ne' hN_r.ne']; linarith

/-! ## Section 1: `StarCtx`, `D_k` (`k ∈ {3, 4}`) geometry, convexity, monotonicity, Lipschitz, continuity -/

private structure StarCtx where
  F : Type
  [field : Field F]
  [inf : Infinite F]
  X : SpectralSpace F
  hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (_ : 1 < m) (x : Fin d → X.carrier)
      (a b z : Fin m → Fin d) (t : Fin m → ℝ),
    (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
    (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
          dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
    ∀ (μ : (Fin m → Bool) → ℝ),
      (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
      (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
      ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
        (X.price hd x).eval (relabelObj F z T) ≤
          ∑ v : Fin m → Bool, μ v *
            (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T)
  O : X.carrier
  ray : Fin 4 → ℝ → X.carrier
  hray0 : ∀ i : Fin 4, ray i 0 = O
  hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r
  hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
    dist (ray i a) (ray j b) = a + b
  hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    dist (ray i a) (ray i b) = |a - b|
  hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
    (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
        lam * (X.price hd (fun s => ray (idx s) (r s))).eval T
  hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
    (idx : Fin d → Fin 4) (r : Fin d → ℝ),
    (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
        (X.price hd (fun s => ray (idx s) (r s))).eval T
  hDiagConcav : ∀ (K : Type) [Field K] [Infinite K]
    (H : ScalePrice K 4 (by omega)) (b : ℝ), 0 < b →
    (∀ i j : Fin 4, i ≠ j →
      Price.dist (some H) i j =
        (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j) →
    ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
      (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
    (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
    ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
    (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
    (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 0 1 (fun j => lam * t j) =
        c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam) →
    (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t))) →
    (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
    let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + b₂₃)
    let B₂₃ : ℝ := H.scale - 2
    let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
    (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
      c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
    (0 < B₂₃ / (2 * b) ∧
      c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃)
  hRadialDeriv : ∀ (k : ℕ) (hk : 2 < k) (idx : Fin k → Fin 4), Function.Injective idx →
    ∀ (a ℓ : Fin k → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < ℓ i) →
    let P_A : Price F (k + 1) (by omega) :=
      X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ray (idx i) (a i)) O)
    let polyProf : (Fin (k + 1) → ℝ) → ℝ := fun t =>
      sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin (k + 1), j ≠ Fin.last k → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
        r = P_A.eval (polyMulKObj F (Fin.last k) (fun j => ⌊(N : ℝ) * t j⌋₊)) - P_A.scale * Real.log (N : ℝ) }
    let Q_A : (Fin k → ℝ) → ℝ := fun ℓ' =>
      P_A.scale + sSup { y : ℝ | ∃ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) ∧
        y = polyProf t - ∑ i : Fin k, ℓ' i * t i.castSucc }
    HasDerivAt (fun t : ℝ => Q_A (fun i => ℓ i + t))
      (-(X.price (by omega : 1 < k) (fun i => ray (idx i) (a i / ℓ i))).scale) 0

attribute [instance] StarCtx.field StarCtx.inf

private def starPrice4 (ctx : StarCtx) (a : Fin 4 → ℝ) : Price ctx.F 4 (by omega) :=
  ctx.X.price (by omega : 1 < 4) (fun i => ctx.ray i (a i))

private def starPrice3 (ctx : StarCtx) (a : Fin 3 → ℝ) : Price ctx.F 3 (by omega) :=
  ctx.X.price (by omega : 1 < 3) (fun i => ctx.ray i.castSucc (a i))

private def D4 (ctx : StarCtx) (a : Fin 4 → ℝ) : ℝ := (starPrice4 ctx a).scale
private def D3 (ctx : StarCtx) (a : Fin 3 → ℝ) : ℝ := (starPrice3 ctx a).scale

private lemma price_scale_le_of_comp {K : Type} [Field K] (X : SpectralSpace K)
    {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d' → Fin d) (x : Fin d → X.carrier) :
    (X.price hd' (x ∘ f)).scale ≤ (X.price hd x).scale := by
  have hne : (MME.TensorObj.diagObj K d' 2).t ≠ 0 := diagObj_ne_zero (by omega) (by omega)
  have h1 : (X.price hd' (x ∘ f)).eval (MME.TensorObj.diagObj K d' 2) =
      (X.price hd x).eval (relabelObj K f (MME.TensorObj.diagObj K d' 2)) :=
    X.price_relabel hd' hd f x _ hne
  have hrel_ne : (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t ≠ 0 := by
    intro h0
    let ev0 (s : Fin d) : PiTensorProduct K (fun i : { a : Fin d' // f a = s } => Fin 2 → K) →ₗ[K] K :=
      PiTensorProduct.lift
        { toFun := fun v => ∏ i : { a : Fin d' // f a = s }, v i 0
          map_update_add' := fun v i₀ x y => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [Function.update_self, Pi.add_apply]
            have hrest : ∀ z : Fin 2 → K,
                (∏ i ∈ Finset.univ.erase i₀, Function.update v i₀ z i 0) =
                ∏ i ∈ Finset.univ.erase i₀, v i 0 := fun z =>
              Finset.prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest (x + y), hrest x, hrest y, add_mul]
          map_update_smul' := fun v i₀ c x => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
            have hrest : ∀ z : Fin 2 → K,
                (∏ i ∈ Finset.univ.erase i₀, Function.update v i₀ z i 0) =
                ∏ i ∈ Finset.univ.erase i₀, v i 0 := fun z =>
              Finset.prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest (c • x), hrest x, mul_assoc] }
    have hval0 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t) = 0 := by
      have h1' : (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t =
          (0 : PiTensorProduct K (fun s : Fin d =>
            PiTensorProduct K (fun _ : { a : Fin d' // f a = s } => Fin 2 → K))) := h0
      rw [h1', map_zero, map_zero]
    have hcalc : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t) = 1 := by
      let L := PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
      have hsum_L : L (MME.TensorObj.diagObj K d' 2).t =
          ∑ j : Fin 2, L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K))) := by
        show L (∑ j : Fin 2, tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K))) = _
        exact map_sum L _ _
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (L (MME.TensorObj.diagObj K d' 2).t)) = 1
      rw [hsum_L]
      have hmap_sum : PiTensorProduct.map ev0
          (∑ j : Fin 2, L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K)))) =
          ∑ j : Fin 2, PiTensorProduct.map ev0
            (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
              (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K)))) :=
        map_sum (PiTensorProduct.map ev0) _ _
      erw [hmap_sum]
      rw [map_sum, Fin.sum_univ_two]
      have hterm0 : (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single 0 (1 : K) : Fin 2 → K))))) = 1 := by
        dsimp only [L]
        let v0 : ∀ i : Fin d', (MME.TensorObj.diagObj K d' 2).V i := fun _ => Pi.single 0 (1 : K)
        have hl0 : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
            (tprod K v0) = relabelMultilinear K f (MME.TensorObj.diagObj K d' 2) v0 :=
          PiTensorProduct.lift.tprod v0
        erw [hl0]
        change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (tprod K fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } =>
            (Pi.single 0 (1 : K) : Fin 2 → K)))) = 1
        rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        refine Finset.prod_eq_one fun s _ => ?_
        dsimp only [ev0]; rw [PiTensorProduct.lift.tprod]
        change (∏ _i : { a : Fin d' // f a = s }, (Pi.single 0 (1 : K) : Fin 2 → K) 0) = 1
        exact Finset.prod_eq_one fun _ _ => Pi.single_eq_same (M := fun _ : Fin 2 => K) 0 (1 : K)
      have hterm1 : (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single 1 (1 : K) : Fin 2 → K))))) = 0 := by
        dsimp only [L]
        let v1 : ∀ i : Fin d', (MME.TensorObj.diagObj K d' 2).V i := fun _ => Pi.single 1 (1 : K)
        have hl1 : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
            (tprod K v1) = relabelMultilinear K f (MME.TensorObj.diagObj K d' 2) v1 :=
          PiTensorProduct.lift.tprod v1
        erw [hl1]
        change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (tprod K fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } =>
            (Pi.single 1 (1 : K) : Fin 2 → K)))) = 0
        rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        let a0 : Fin d' := ⟨0, by omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (f a0)) ?_
        dsimp only [ev0]; rw [PiTensorProduct.lift.tprod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨a0, rfl⟩ : { a : Fin d' // f a = f a0 }))
          (Pi.single_eq_of_ne (M := fun _ : Fin 2 => K) (by decide : (0 : Fin 2) ≠ 1) (1 : K))
      rw [hterm0, hterm1, add_zero]
    rw [hcalc] at hval0; exact one_ne_zero hval0
  have hle := pb_eval_mono (X.price hd x) (relabelObj_diagObj_restrict f 2) hrel_ne
  rw [← h1, pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at hle
  exact le_of_mul_le_mul_right hle (Real.log_pos (by norm_num))

private lemma scale_two_points {K : Type} [Field K] (X : SpectralSpace K) (u v : X.carrier) :
    (X.price (by omega : 1 < 2) ![u, v]).scale = dist u v := by
  have heq : (X.price (by omega : 1 < 2) ![u, v]).eval (MME.TensorObj.diagObj K 2 2) =
      (X.price (by omega : 1 < 2) ![u, v]).eval (edgeObj K 2 0 1 2) := by
    have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K 2 2) (edgeObj K 2 0 1 2) := by
      rw [diagObj_eq_coordTensor (by omega : 0 < 2) 2, edgeObj_eq_coordTensor (by decide : (0 : Fin 2) ≠ 1) 2]
      have hdims : ∀ s : Fin 2, (2 : ℕ) = (if s = 0 ∨ s = 1 then 2 else 1) := fun s => by fin_cases s <;> rfl
      refine coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => ?_
      refine if_congr ⟨fun h => ?_, fun h s => ?_⟩ rfl rfl
      · have h1 := h 1; exact (congrArg Fin.val h1).symm
      · fin_cases s
        · rfl
        · exact Fin.ext h.symm
    exact pb_eval_iso _ hiso (diagObj_ne_zero (by omega) (by omega))
      (edgeObj_ne_zero (by decide) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_edge _ 0 1 (by omega), X.price_edge] at heq
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) heq

private lemma price_scale_homog (ctx : StarCtx) {d : ℕ} (hd : 1 < d)
    (idx : Fin d → Fin 4) (r : Fin d → ℝ) (hr : ∀ s, 0 ≤ r s) {lam : ℝ} (hlam : 0 < lam) :
    (ctx.X.price hd (fun s => ctx.ray (idx s) (lam * r s))).scale =
      lam * (ctx.X.price hd (fun s => ctx.ray (idx s) (r s))).scale := by
  have h := ctx.hHomog hd idx r hr lam hlam (MME.TensorObj.diagObj ctx.F d 2)
    (diagObj_ne_zero (by omega) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at h
  have hlog : Real.log ((2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact mul_right_cancel₀ hlog (by linarith)

private lemma price_scale_symm (ctx : StarCtx) {d : ℕ} (hd : 1 < d)
    (σ : Equiv.Perm (Fin 4)) (idx : Fin d → Fin 4) (r : Fin d → ℝ) (hr : ∀ s, 0 ≤ r s) :
    (ctx.X.price hd (fun s => ctx.ray (σ (idx s)) (r s))).scale =
      (ctx.X.price hd (fun s => ctx.ray (idx s) (r s))).scale := by
  have h := ctx.hSymm hd σ idx r hr (MME.TensorObj.diagObj ctx.F d 2)
    (diagObj_ne_zero (by omega) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at h
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) h

private lemma scale_add_origin (ctx : StarCtx) {k : ℕ} (hk : 1 < k)
    (idx : Fin k → Fin 4) (r : Fin k → ℝ) (hr : ∀ s, 0 ≤ r s)
    (i₀ i₁ : Fin k) (hi : idx i₀ ≠ idx i₁) (hr₀ : 0 < r i₀) (hr₁ : 0 < r i₁) :
    (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun s => ctx.ray (idx s) (r s)) ctx.O)).scale =
      (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale := by
  let x : Fin (k + 1) → ctx.X.carrier := Fin.snoc (fun s => ctx.ray (idx s) (r s)) ctx.O
  refine le_antisymm ?_ ?_
  · let a_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then i₀.castSucc else s
    let b_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then i₁.castSucc else s
    let θ : ℝ := r i₀ / (r i₀ + r i₁)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    let t_map : Fin (k + 1) → ℝ := fun s => if s = Fin.last k then θ else 0
    let v0 : Fin (k + 1) → Bool := fun _ => false
    let v1 : Fin (k + 1) → Bool := fun s => decide (s = Fin.last k)
    have hv_ne : v0 ≠ v1 := fun h => by
      have := congrFun h (Fin.last k); simp [v0, v1] at this
    let μ : (Fin (k + 1) → Bool) → ℝ := fun v => if v = v0 then 1 - θ else if v = v1 then θ else 0
    have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
    have hμ_sum : ∑ v : Fin (k + 1) → Bool, μ v = 1 := by
      rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [μ, hv_ne.symm]
    have hμ_marg : ∀ s : Fin (k + 1),
        (∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Bool => v s = true), μ v) = t_map s := by
      intro s; dsimp only [t_map]
      by_cases hs : s = Fin.last k
      · rw [if_pos hs]
        rw [Finset.sum_eq_single v1]
        · simp [μ, hv_ne.symm]
        · intro v hv hne
          have hvs : v s = true := (Finset.mem_filter.mp hv).2
          have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
          simp [μ, hv0, hne]
        · intro h; exfalso; apply h; simp [v1, hs]
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvs : v s = true := (Finset.mem_filter.mp hv).2
        have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
        have hv1 : v ≠ v1 := fun h => by subst h; simp [v1, hs] at hvs
        simp [μ, hv0, hv1]
    have hdist : ∀ s : Fin (k + 1),
        dist (x (a_map s)) (x s) = t_map s * dist (x (a_map s)) (x (b_map s)) ∧
        dist (x s) (x (b_map s)) = (1 - t_map s) * dist (x (a_map s)) (x (b_map s)) := by
      intro s; dsimp only [a_map, b_map, t_map]
      by_cases hs : s = Fin.last k
      · subst hs; simp only [↓reduceIte, x, Fin.snoc_last, Fin.snoc_castSucc]
        rw [dist_comm (ctx.ray (idx i₀) (r i₀)) ctx.O, ctx.hdistO _ _ (hr i₀),
          ctx.hdistO _ _ (hr i₁), ctx.hdist_ne _ _ _ _ hi (hr i₀) (hr i₁)]
        have hden : r i₀ + r i₁ ≠ 0 := by linarith
        constructor
        · dsimp only [θ]; field_simp [hden]
        · dsimp only [θ]; field_simp [hden]; ring
      · simp [hs]
    have hC := ctx.hCoupled (by omega : 1 < k + 1) (by omega : 1 < k + 1) x a_map b_map id t_map
      (fun s => by
        dsimp only [t_map]
        by_cases hs : s = Fin.last k
        · rw [if_pos hs]; exact ⟨hθ0, hθ1⟩
        · rw [if_neg hs]; exact ⟨le_refl 0, zero_le_one⟩) hdist μ hμ_nn hμ_sum hμ_marg
      (MME.TensorObj.diagObj ctx.F (k + 1) 2) (diagObj_ne_zero (by omega) (by omega))
    have hLHS : (ctx.X.price (by omega : 1 < k + 1) x).eval
        (relabelObj ctx.F id (MME.TensorObj.diagObj ctx.F (k + 1) 2)) =
        (ctx.X.price (by omega : 1 < k + 1) x).scale * Real.log 2 := by
      have hiso := relabelObj_id_iso (MME.TensorObj.diagObj ctx.F (k + 1) 2)
      have hne : (relabelObj ctx.F id (MME.TensorObj.diagObj ctx.F (k + 1) 2)).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
        exact diagObj_ne_zero (by omega) (by omega) hf.symm
      rw [pb_eval_iso _ hiso hne (diagObj_ne_zero (by omega) (by omega)), pb_eval_diag _ (by omega)]
      simp only [Nat.cast_ofNat]
    have hbound_v : ∀ v : Fin (k + 1) → Bool, v = v0 ∨ v = v1 →
        (ctx.X.price (by omega : 1 < k + 1) x).eval
          (relabelObj ctx.F (fun s => if v s then b_map s else a_map s)
            (MME.TensorObj.diagObj ctx.F (k + 1) 2)) ≤
          (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
      intro v hv
      let g : Fin (k + 1) → Fin k := fun s =>
        if hs : s = Fin.last k then (if v s then i₁ else i₀) else s.castPred hs
      have hcomp : (fun s => if v s then b_map s else a_map s) = Fin.castSucc ∘ g := by
        funext s; dsimp only [g, Function.comp_apply, a_map, b_map]
        by_cases hs : s = Fin.last k
        · rw [dif_pos hs, if_pos hs, if_pos hs]; split_ifs <;> rfl
        · rw [dif_neg hs, if_neg hs, if_neg hs, Fin.castSucc_castPred]; split_ifs <;> rfl
      rw [hcomp, ← ctx.X.price_relabel (by omega : 1 < k + 1) (by omega : 1 < k + 1) (Fin.castSucc ∘ g) x _
          (diagObj_ne_zero (by omega) (by omega)), pb_eval_diag _ (by omega)]
      have hxcomp : x ∘ (Fin.castSucc ∘ g) = (fun s => ctx.ray (idx s) (r s)) ∘ g := by
        funext s; simp [x]
      rw [hxcomp]
      exact mul_le_mul_of_nonneg_right (price_scale_le_of_comp ctx.X hk (by omega) g _)
        (Real.log_pos (by norm_num)).le
    have hRHS : (∑ v : Fin (k + 1) → Bool, μ v *
        (ctx.X.price (by omega : 1 < k + 1) x).eval
          (relabelObj ctx.F (fun s => if v s then b_map s else a_map s)
            (MME.TensorObj.diagObj ctx.F (k + 1) 2))) ≤
        (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
      calc _ ≤ ∑ v : Fin (k + 1) → Bool, μ v *
              ((ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hv : v = v0 ∨ v = v1
            · exact mul_le_mul_of_nonneg_left (hbound_v v hv) (hμ_nn v)
            · push Not at hv; simp [μ, hv.1, hv.2]
        _ = (∑ v, μ v) * ((ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2) := by
            rw [← Finset.sum_mul]
        _ = (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
            rw [hμ_sum, one_mul]
    rw [hLHS] at hC
    exact le_of_mul_le_mul_right (hC.trans hRHS) (Real.log_pos (by norm_num))
  · have hx : (fun s => ctx.ray (idx s) (r s)) = x ∘ Fin.castSucc := by funext s; simp [x]
    change (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale ≤ (ctx.X.price (by omega : 1 < k + 1) x).scale
    rw [hx]
    exact price_scale_le_of_comp ctx.X (by omega) hk Fin.castSucc x

private lemma D4_homog (ctx : StarCtx) (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    D4 ctx (fun i => lam * a i) = lam * D4 ctx a :=
  price_scale_homog ctx (by omega) id a ha hlam

private lemma D3_homog (ctx : StarCtx) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    D3 ctx (fun i => lam * a i) = lam * D3 ctx a :=
  price_scale_homog ctx (by omega) Fin.castSucc a ha hlam

private lemma D4_perm (ctx : StarCtx) (σ : Equiv.Perm (Fin 4)) (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    D4 ctx (a ∘ σ) = D4 ctx a := by
  have h1 : (fun i : Fin 4 => ctx.ray i (a (σ i))) =
      (fun i : Fin 4 => ctx.ray (σ.symm (σ i)) (a (σ i))) := by
    funext i; simp
  have h2 : (fun i : Fin 4 => ctx.ray (σ.symm (σ i)) (a (σ i))) =
      (fun j : Fin 4 => ctx.ray (σ.symm j) (a j)) ∘ σ := rfl
  have hle : ∀ (τ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℝ), (∀ i, 0 ≤ b i) →
      D4 ctx (b ∘ τ) ≤ D4 ctx b := by
    intro τ b hb
    unfold D4 starPrice4
    have heq : (fun i : Fin 4 => ctx.ray i ((b ∘ τ) i)) =
        (fun j : Fin 4 => ctx.ray (τ.symm j) (b j)) ∘ τ := by funext i; simp
    rw [heq]
    calc (ctx.X.price (by omega : 1 < 4) ((fun j => ctx.ray (τ.symm j) (b j)) ∘ τ)).scale
        ≤ (ctx.X.price (by omega : 1 < 4) (fun j => ctx.ray (τ.symm j) (b j))).scale :=
          price_scale_le_of_comp ctx.X (by omega) (by omega) τ _
      _ = (ctx.X.price (by omega : 1 < 4) (fun j => ctx.ray j (b j))).scale :=
          price_scale_symm ctx (by omega) τ.symm id b hb
  refine le_antisymm (hle σ a ha) ?_
  have hback := hle σ.symm (a ∘ σ) (fun i => ha (σ i))
  simpa [Function.comp_def] using hback

private lemma D3_perm (ctx : StarCtx) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    D3 ctx (a ∘ σ) = D3 ctx a := by
  let extPerm (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
    { toFun := Fin.lastCases (Fin.last 3) (fun i => (τ i).castSucc)
      invFun := Fin.lastCases (Fin.last 3) (fun i => (τ.symm i).castSucc)
      left_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by simp)
      right_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by simp) }
  have hle : ∀ (τ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ), (∀ i, 0 ≤ b i) →
      D3 ctx (b ∘ τ) ≤ D3 ctx b := by
    intro τ b hb
    unfold D3 starPrice3
    have heq : (fun i : Fin 3 => ctx.ray i.castSucc ((b ∘ τ) i)) =
        (fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j)) ∘ τ := by
      funext i; simp [extPerm]
    rw [heq]
    calc (ctx.X.price (by omega : 1 < 3) ((fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j)) ∘ τ)).scale
        ≤ (ctx.X.price (by omega : 1 < 3) (fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j))).scale :=
          price_scale_le_of_comp ctx.X (by omega) (by omega) τ _
      _ = (ctx.X.price (by omega : 1 < 3) (fun j : Fin 3 => ctx.ray j.castSucc (b j))).scale :=
          price_scale_symm ctx (by omega) (extPerm τ).symm Fin.castSucc b hb
  refine le_antisymm (hle σ a ha) ?_
  have hback := hle σ.symm (a ∘ σ) (fun i => ha (σ i))
  simpa [Function.comp_def] using hback

private lemma D3_le_D4 (ctx : StarCtx) (a : Fin 4 → ℝ) :
    D3 ctx (fun i => a i.castSucc) ≤ D4 ctx a :=
  price_scale_le_of_comp ctx.X (by omega) (by omega) Fin.castSucc (fun i => ctx.ray i (a i))

private lemma ray_scale_convex (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) ((1 - lam) * a i + lam * b i))).scale ≤
      (1 - lam) * (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        lam * (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale := by
  let x : Fin (k + k + k) → ctx.X.carrier := fun s =>
    if h1s : s.1 < k then ctx.ray (idx ⟨s.1, h1s⟩) (a ⟨s.1, h1s⟩)
    else if h2s : s.1 < k + k then ctx.ray (idx ⟨s.1 - k, by omega⟩) (b ⟨s.1 - k, by omega⟩)
    else ctx.ray (idx ⟨s.1 - (k + k), by omega⟩) ((1 - lam) * a ⟨s.1 - (k + k), by omega⟩ + lam * b ⟨s.1 - (k + k), by omega⟩)
  let fa : Fin k → Fin (k + k + k) := fun i => ⟨i.1, by omega⟩
  let fb : Fin k → Fin (k + k + k) := fun i => ⟨k + i.1, by omega⟩
  let fz : Fin k → Fin (k + k + k) := fun i => ⟨k + k + i.1, by omega⟩
  have hxa : ∀ i, x (fa i) = ctx.ray (idx i) (a i) := fun i => by
    dsimp only [x, fa]; rw [dif_pos i.2]
  have hxb : ∀ i, x (fb i) = ctx.ray (idx i) (b i) := fun i => by
    dsimp only [x, fb]; rw [dif_neg (by omega), dif_pos (by omega)]
    have hsub : k + i.1 - k = i.1 := by omega
    simp only [hsub]
  have hxz : ∀ i, x (fz i) = ctx.ray (idx i) ((1 - lam) * a i + lam * b i) := fun i => by
    dsimp only [x, fz]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hsub : k + k + i.1 - (k + k) = i.1 := by omega
    simp only [hsub]
  let v0 : Fin k → Bool := fun _ => false
  let v1 : Fin k → Bool := fun _ => true
  have hv_ne : v0 ≠ v1 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [v0, v1] at this
  let μ : (Fin k → Bool) → ℝ := fun v => if v = v0 then 1 - lam else if v = v1 then lam else 0
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
  have hμ_sum : ∑ v : Fin k → Bool, μ v = 1 := by
    rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp [μ, hv_ne.symm]
  have hμ_marg : ∀ r : Fin k,
      (∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => v r = true), μ v) = lam := by
    intro r
    rw [Finset.sum_eq_single v1]
    · simp [μ, hv_ne.symm]
    · intro v hv hne
      have hvr : v r = true := (Finset.mem_filter.mp hv).2
      have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvr
      simp [μ, hv0, hne]
    · intro h; exfalso; apply h; simp [v1]
  have hdist : ∀ r : Fin k,
      dist (x (fa r)) (x (fz r)) = lam * dist (x (fa r)) (x (fb r)) ∧
      dist (x (fz r)) (x (fb r)) = (1 - lam) * dist (x (fa r)) (x (fb r)) := by
    intro r
    have hcomb_nn : 0 ≤ (1 - lam) * a r + lam * b r := by nlinarith [ha r, hb r]
    rw [hxa r, hxb r, hxz r]
    have hd1 := ctx.hdist_eq (idx r) (a r) ((1 - lam) * a r + lam * b r) (ha r) hcomb_nn
    have hd2 := ctx.hdist_eq (idx r) ((1 - lam) * a r + lam * b r) (b r) hcomb_nn (hb r)
    have hd3 := ctx.hdist_eq (idx r) (a r) (b r) (ha r) (hb r)
    rw [hd1, hd2, hd3]
    constructor
    · rw [show a r - ((1 - lam) * a r + lam * b r) = lam * (a r - b r) by ring, abs_mul, abs_of_nonneg h0]
    · rw [show (1 - lam) * a r + lam * b r - b r = (1 - lam) * (a r - b r) by ring, abs_mul,
        abs_of_nonneg (by linarith)]
  have hC := ctx.hCoupled (by omega : 1 < k + k + k) hk x fa fb fz (fun _ => lam)
    (fun _ => ⟨h0, h1⟩) hdist μ hμ_nn hμ_sum hμ_marg
    (MME.TensorObj.diagObj ctx.F k 2) (diagObj_ne_zero (by omega) (by omega))
  rw [← ctx.X.price_relabel hk (by omega) fz x _ (diagObj_ne_zero (by omega) (by omega)),
    pb_eval_diag _ (by omega)] at hC
  have hxz' : x ∘ fz = fun i => ctx.ray (idx i) ((1 - lam) * a i + lam * b i) := funext hxz
  rw [hxz'] at hC
  have hRHS : (∑ v : Fin k → Bool, μ v *
      (ctx.X.price (by omega : 1 < k + k + k) x).eval
        (relabelObj ctx.F (fun r => if v r then fb r else fa r) (MME.TensorObj.diagObj ctx.F k 2))) =
      ((1 - lam) * (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        lam * (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale) * Real.log ((2 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [μ, ↓reduceIte, hv_ne.symm, v0, v1, Bool.false_eq_true]
    rw [← ctx.X.price_relabel hk (by omega) fa x _ (diagObj_ne_zero (by omega) (by omega)),
      ← ctx.X.price_relabel hk (by omega) fb x _ (diagObj_ne_zero (by omega) (by omega)),
      pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)]
    have hxa' : x ∘ fa = fun i => ctx.ray (idx i) (a i) := funext hxa
    have hxb' : x ∘ fb = fun i => ctx.ray (idx i) (b i) := funext hxb
    rw [hxa', hxb']; ring
  rw [hRHS] at hC
  exact le_of_mul_le_mul_right hC (Real.log_pos (by norm_num))

private lemma D4_convex (ctx : StarCtx) (a b : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    D4 ctx (fun i => (1 - lam) * a i + lam * b i) ≤ (1 - lam) * D4 ctx a + lam * D4 ctx b :=
  ray_scale_convex ctx (by omega) id a b ha hb h0 h1

private lemma D3_convex (ctx : StarCtx) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    D3 ctx (fun i => (1 - lam) * a i + lam * b i) ≤ (1 - lam) * D3 ctx a + lam * D3 ctx b :=
  ray_scale_convex ctx (by omega) Fin.castSucc a b ha hb h0 h1

private lemma ray_scale_subadd (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (a i + b i))).scale ≤
      (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale := by
  have hc := ray_scale_convex ctx hk idx a b ha hb (lam := 1 / 2) (by norm_num) (by norm_num)
  have hh := price_scale_homog ctx hk idx (fun i => (1 - 1 / 2) * a i + (1 / 2) * b i)
    (fun i => by linarith [ha i, hb i]) (lam := 2) (by norm_num)
  have heq : ∀ s, (2 : ℝ) * ((1 - 1 / 2) * a s + (1 / 2) * b s) = a s + b s := fun s => by ring
  simp_rw [heq] at hh; linarith

private lemma ray_scale_single_le (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (i₀ : Fin k) {c : ℝ} (hc : 0 ≤ c) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (if i = i₀ then c else 0))).scale ≤ c := by
  let f : Fin k → Fin 2 := fun i => if i = i₀ then 1 else 0
  have hcomp : (fun i => ctx.ray (idx i) (if i = i₀ then c else 0)) =
      (![ctx.O, ctx.ray (idx i₀) c] : Fin 2 → ctx.X.carrier) ∘ f := by
    funext i; dsimp only [f, Function.comp_apply]
    split_ifs with h
    · subst h; simp
    · simp [ctx.hray0]
  rw [hcomp]
  calc (ctx.X.price hk (![ctx.O, ctx.ray (idx i₀) c] ∘ f)).scale
      ≤ (ctx.X.price (by omega : 1 < 2) ![ctx.O, ctx.ray (idx i₀) c]).scale :=
        price_scale_le_of_comp ctx.X (by omega) hk f _
    _ = dist ctx.O (ctx.ray (idx i₀) c) := scale_two_points ctx.X _ _
    _ = c := ctx.hdistO _ _ hc

private lemma ray_scale_lip_coord (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i₀ : Fin k) {c : ℝ} (hc : 0 ≤ c) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (a i + if i = i₀ then c else 0))).scale ≤
      (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale + c := by
  calc _ ≤ (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
          (ctx.X.price hk (fun i => ctx.ray (idx i) (if i = i₀ then c else 0))).scale :=
        ray_scale_subadd ctx hk idx a (fun i => if i = i₀ then c else 0) ha (fun i => by split_ifs <;> linarith)
    _ ≤ (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale + c := by
        linarith [ray_scale_single_le ctx hk idx i₀ hc]

private lemma ray_scale_mono_coord (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (i₀ : Fin k) {b₀ : ℝ} (hab : a i₀ ≤ b₀) :
    (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (Function.update a i₀ b₀ i))).scale := by
  have hb0_pos : 0 < b₀ := lt_of_lt_of_le (ha i₀) hab
  -- First show replacing `i₀` by `0` (`O`) is `≤` replacing `i₀` by `b₀`.
  have hzero_le : (ctx.X.price (by omega : 1 < k)
      (fun i => ctx.ray (idx i) (Function.update a i₀ 0 i))).scale ≤
      (ctx.X.price (by omega : 1 < k)
      (fun i => ctx.ray (idx i) (Function.update a i₀ b₀ i))).scale := by
    have hcard : 2 ≤ (Finset.univ.erase i₀).card := by simp; omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i₀).card)
    have hj₁_ne : j₁ ≠ i₀ := Finset.ne_of_mem_erase hj₁
    have hj₂_ne : j₂ ≠ i₀ := Finset.ne_of_mem_erase hj₂
    have haddO := scale_add_origin ctx (by omega : 1 < k) idx (Function.update a i₀ b₀)
      (fun i => by by_cases h : i = i₀; · subst h; simp [hb0_pos.le]
                   · rw [Function.update_of_ne h]; exact (ha i).le)
      j₁ j₂ (fun h => hjne (hidx h))
      (by simp [hj₁_ne, ha j₁]) (by simp [hj₂_ne, ha j₂])
    let f : Fin k → Fin (k + 1) := fun i => if i = i₀ then Fin.last k else i.castSucc
    have hcomp : (fun i => ctx.ray (idx i) (Function.update a i₀ 0 i)) =
        (Fin.snoc (fun s => ctx.ray (idx s) (Function.update a i₀ b₀ s)) ctx.O) ∘ f := by
      funext i; dsimp only [f, Function.comp_apply]
      by_cases h : i = i₀
      · subst h; simp [ctx.hray0]
      · simp [h]
    rw [hcomp, ← haddO]
    exact price_scale_le_of_comp ctx.X (by omega) (by omega) f _
  -- Now `a i₀ = (1 - t) * 0 + t * b₀` with `t = a i₀ / b₀ ∈ [0, 1]`.
  let t : ℝ := a i₀ / b₀
  have ht0 : 0 ≤ t := div_nonneg (ha i₀).le hb0_pos.le
  have ht1 : t ≤ 1 := (div_le_one hb0_pos).mpr hab
  have hconv := ray_scale_convex ctx (by omega : 1 < k) idx
    (Function.update a i₀ 0) (Function.update a i₀ b₀)
    (fun i => by by_cases h : i = i₀; · subst h; simp
                 · rw [Function.update_of_ne h]; exact (ha i).le)
    (fun i => by by_cases h : i = i₀; · subst h; simp [hb0_pos.le]
                 · rw [Function.update_of_ne h]; exact (ha i).le)
    ht0 ht1
  have hcomb : ∀ i, (1 - t) * Function.update a i₀ 0 i + t * Function.update a i₀ b₀ i = a i := by
    intro i
    by_cases h : i = i₀
    · subst h; simp [t, div_mul_cancel₀ _ hb0_pos.ne']
    · simp [h]; ring
  simp_rw [hcomb] at hconv
  nlinarith

private lemma ray_scale_mono (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale := by
  -- Induct on prefix `m : ℕ` (`m ≤ k`) replacing first `m` coords of `a` by `b`.
  suffices h : ∀ m : ℕ, m ≤ k →
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (if i.1 < m then b i else a i))).scale by
    have := h k (le_refl k)
    simpa [Fin.is_lt] using this
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    let u : Fin k → ℝ := fun i => if i.1 < m then b i else a i
    have hu : ∀ i, 0 < u i := fun i => by
      dsimp only [u]; split_ifs; exact lt_of_lt_of_le (ha i) (hab i); exact ha i
    let i₀ : Fin k := ⟨m, hm⟩
    have hstep := ray_scale_mono_coord ctx hk idx hidx u hu i₀ (b₀ := b i₀)
      (by dsimp only [u, i₀]; rw [if_neg (Nat.lt_irrefl m)]; exact hab ⟨m, hm⟩)
    have hupd : Function.update u i₀ (b i₀) = fun i => if i.1 < m + 1 then b i else a i := by
      funext i; dsimp only [u, i₀]
      by_cases h : i = ⟨m, hm⟩
      · subst h; simp
      · rw [Function.update_of_ne h]
        have hne : i.1 ≠ m := fun heq => h (Fin.ext heq)
        by_cases hlt : i.1 < m
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    rw [hupd] at hstep
    exact hprev.trans hstep

private lemma D4_mono (ctx : StarCtx) {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    D4 ctx a ≤ D4 ctx b :=
  ray_scale_mono ctx (by omega) id Function.injective_id ha hab

private lemma D3_mono (ctx : StarCtx) {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    D3 ctx a ≤ D3 ctx b :=
  ray_scale_mono ctx (by omega) Fin.castSucc (Fin.castSucc_injective 3) ha hab

private lemma ray_scale_sub_le (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    |(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale -
     (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale| ≤
      ∑ i : Fin k, |b i - a i| := by
  have h1 : ∀ (u v : Fin k → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (v i))).scale -
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (u i))).scale ≤
      ∑ i : Fin k, |v i - u i| := by
    intro u v hu hv
    have hv_le : ∀ i, v i ≤ u i + |v i - u i| := fun i => by linarith [le_abs_self (v i - u i)]
    have hm := ray_scale_mono ctx hk idx hidx hv hv_le
    have hsub := ray_scale_subadd ctx (by omega : 1 < k) idx u (fun i => |v i - u i|)
      (fun i => (hu i).le) (fun i => abs_nonneg _)
    -- Bound scale of `|v i - u i|` by sum of single coords
    have hsum_single : ∀ (w : Fin k → ℝ), (∀ i, 0 ≤ w i) →
        (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i))).scale ≤ ∑ i : Fin k, w i := by
      intro w hw
      suffices h : ∀ m : ℕ, m ≤ k →
          (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (if i.1 < m then w i else 0))).scale ≤
          ∑ i : Fin k, if i.1 < m then w i else 0 by
        simpa [Fin.is_lt] using h k (le_refl k)
      intro m hm'
      induction m with
      | zero =>
        have h0 : (fun i : Fin k => ctx.ray (idx i) (if i.1 < 0 then w i else 0)) =
            (fun i => ctx.ray (idx i) (if i = ⟨0, by omega⟩ then (0 : ℝ) else 0)) := by
          funext i; simp
        rw [h0]
        simpa using ray_scale_single_le ctx (by omega : 1 < k) idx ⟨0, by omega⟩ (le_refl 0)
      | succ m ih =>
        let i₀ : Fin k := ⟨m, hm'⟩
        have hadd : ∀ i : Fin k, (if i.1 < m + 1 then w i else 0) =
            (if i.1 < m then w i else 0) + (if i = i₀ then w i₀ else 0) := by
          intro i; dsimp only [i₀]
          by_cases h1' : i.1 < m
          · have hne : i ≠ ⟨m, hm'⟩ := fun h => by subst h; dsimp only [Fin.val_mk] at h1'; omega
            simp [h1', show i.1 < m + 1 by omega, hne]
          · by_cases h2' : i = ⟨m, hm'⟩
            · subst h2'; simp
            · have hnot : ¬ i.1 < m + 1 := by
                intro hlt; apply h2'; apply Fin.ext; change i.1 = m; omega
              simp [h1', h2', hnot]
        simp_rw [hadd]
        have hlip := ray_scale_lip_coord ctx (by omega : 1 < k) idx
          (fun i => if i.1 < m then w i else 0) (fun i => by split_ifs; exact hw i; exact le_refl 0)
          i₀ (hw i₀)
        have hsum_eq : (∑ i : Fin k, ((if i.1 < m then w i else 0) + if i = i₀ then w i₀ else 0)) =
            (∑ i : Fin k, if i.1 < m then w i else 0) + w i₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => w i₀),
            if_pos (Finset.mem_univ _)]
        rw [hsum_eq]; linarith [ih (by omega)]
    linarith [hsum_single (fun i => |v i - u i|) (fun i => abs_nonneg _)]
  rw [abs_le]
  constructor
  · have := h1 b a hb ha
    have hsym : (∑ i : Fin k, |a i - b i|) = ∑ i : Fin k, |b i - a i| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm (a i) (b i)
    linarith
  · exact h1 a b ha hb

private lemma D4_continuousOn (ctx : StarCtx) :
    ContinuousOn (D4 ctx) { a : Fin 4 → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / 4, by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := ray_scale_sub_le ctx (by omega) id Function.injective_id ha hb
  have hsum : ∑ i : Fin 4, |b i - a i| < ε := by
    calc ∑ i : Fin 4, |b i - a i|
        ≤ ∑ _i : Fin 4, dist b a := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist b a i
      _ = 4 * dist b a := by simp
      _ < ε := by linarith
  exact lt_of_le_of_lt hlip hsum

private lemma D3_continuousOn (ctx : StarCtx) :
    ContinuousOn (D3 ctx) { a : Fin 3 → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / 3, by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := ray_scale_sub_le ctx (by omega) Fin.castSucc (Fin.castSucc_injective 3) ha hb
  have hsum : ∑ i : Fin 3, |b i - a i| < ε := by
    calc ∑ i : Fin 3, |b i - a i|
        ≤ ∑ _i : Fin 3, dist b a := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist b a i
      _ = 3 * dist b a := by simp
      _ < ε := by linarith
  exact lt_of_le_of_lt hlip hsum

private lemma starPrice4_some (ctx : StarCtx) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ H : ScalePrice ctx.F 4 (by omega),
      starPrice4 ctx a = some H ∧ H.scale = D4 ctx a ∧
      ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j := by
  have hdist : ∀ i j : Fin 4, i ≠ j → (starPrice4 ctx a).dist i j = a i + a j := fun i j hij => by
    unfold starPrice4; rw [ctx.X.price_edge]
    exact ctx.hdist_ne i j (a i) (a j) hij (ha i).le (ha j).le
  have hpos : 0 < (starPrice4 ctx a).scale := by
    have h1 := pb_dist_le_scale (starPrice4 ctx a) 0 1
    rw [hdist 0 1 (by decide)] at h1; linarith [ha 0, ha 1]
  cases hP : starPrice4 ctx a with
  | none => rw [hP] at hpos; simp [Price.scale] at hpos
  | some H =>
    refine ⟨H, rfl, ?_, fun i j hij => by rw [← hP]; exact hdist i j hij⟩
    unfold D4; rw [hP]; rfl

private lemma starPrice3_some (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ H : ScalePrice ctx.F 3 (by omega),
      starPrice3 ctx a = some H ∧ H.scale = D3 ctx a ∧
      ∀ i j : Fin 3, i ≠ j → Price.dist (some H) i j = a i + a j := by
  have hdist : ∀ i j : Fin 3, i ≠ j → (starPrice3 ctx a).dist i j = a i + a j := fun i j hij => by
    unfold starPrice3; rw [ctx.X.price_edge]
    exact ctx.hdist_ne i.castSucc j.castSucc (a i) (a j)
      (fun h => hij (Fin.castSucc_injective 3 h)) (ha i).le (ha j).le
  have hpos : 0 < (starPrice3 ctx a).scale := by
    have h1 := pb_dist_le_scale (starPrice3 ctx a) 0 1
    rw [hdist 0 1 (by decide)] at h1; linarith [ha 0, ha 1]
  cases hP : starPrice3 ctx a with
  | none => rw [hP] at hpos; simp [Price.scale] at hpos
  | some H =>
    refine ⟨H, rfl, ?_, fun i j hij => by rw [← hP]; exact hdist i j hij⟩
    unfold D3; rw [hP]; rfl


private lemma log_linear_max {B c t : ℝ} (hB : 0 < B) (hc : 0 < c) (ht : 0 < t) :
    B * Real.log t - c * t ≤ B * Real.log (B / c) - B := by
  have h1 : Real.log (t / (B / c)) ≤ t / (B / c) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht (div_pos hB hc))
  have h2 : Real.log (t / (B / c)) = Real.log t - Real.log (B / c) :=
    Real.log_div ht.ne' (div_pos hB hc).ne'
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hB.le
  have h4 : B * (t / (B / c) - 1) = c * t - B := by field_simp [hB.ne', hc.ne']
  linarith

private lemma relabelObj_coordTensor_perm_iso {K : Type} [Field K] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic
      (relabelObj K σ (coordTensor K n c))
      (coordTensor K (n ∘ σ.symm) (fun idx => c (fun s => finCongr (by simp) (idx (σ s))))) := by
  let e (t : Fin d) :
      PiTensorProduct K (fun i : { a : Fin d // σ a = t } => Fin (n i.1) → K) ≃ₗ[K]
        (Fin (n (σ.symm t)) → K) :=
    have : Unique { a : Fin d // σ a = t } :=
      { default := ⟨σ.symm t, σ.apply_symm_apply t⟩
        uniq := fun ⟨a, ha⟩ => Subtype.ext (by dsimp only; rw [← σ.symm_apply_apply a, ha]) }
    PiTensorProduct.subsingletonEquiv (⟨σ.symm t, σ.apply_symm_apply t⟩ : { a : Fin d // σ a = t })
  refine iso_of_linearEquivs (X := relabelObj K σ (coordTensor K n c))
    (Y := coordTensor K (n ∘ σ.symm) (fun idx => c (fun s => finCongr (by simp) (idx (σ s))))) e ?_
  let L := PiTensorProduct.lift (relabelMultilinear K σ (coordTensor K n c))
  have hcomp : ∀ v : ∀ s : Fin d, (coordTensor K n c).V s,
      PiTensorProduct.map (fun t => (e t).toLinearMap) (L (tprod K v)) =
      tprod K (s := finSpace K (n ∘ σ.symm)) (fun t => v (σ.symm t)) := by
    intro v
    have hl : L (tprod K v) = relabelMultilinear K σ (coordTensor K n c) v := PiTensorProduct.lift.tprod v
    erw [hl]
    change PiTensorProduct.map (fun t => (e t).toLinearMap)
        (tprod K fun t : Fin d => tprod K (fun i : { a : Fin d // σ a = t } => v i.1)) = _
    rw [PiTensorProduct.map_tprod]
    congr 1; funext t
    let : Unique { a : Fin d // σ a = t } :=
      { default := ⟨σ.symm t, σ.apply_symm_apply t⟩
        uniq := fun ⟨a, ha⟩ => Subtype.ext (by dsimp only; rw [← σ.symm_apply_apply a, ha]) }
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  have hsumL : L (coordTensor K n c).t =
      ∑ j : ∀ s : Fin d, Fin (n s), c j • L (tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))) := by
    show L (∑ j : ∀ s : Fin d, Fin (n s), c j • tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul L _ _
  change PiTensorProduct.map (fun t => (e t).toLinearMap) (L (coordTensor K n c).t) =
    ∑ idx : ∀ t : Fin d, Fin (n (σ.symm t)),
      c (fun s => finCongr (by simp) (idx (σ s))) •
        tprod K (s := finSpace K (n ∘ σ.symm)) (fun t => Pi.single (idx t) (1 : K))
  erw [hsumL, map_sum]
  have hsum2 : (∑ j : ∀ s : Fin d, Fin (n s),
      PiTensorProduct.map (fun t => (e t).toLinearMap) (c j • L (tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))))) =
      ∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K (n ∘ σ.symm))
          (fun t => (Pi.single (j (σ.symm t)) (1 : K) : Fin (n (σ.symm t)) → K)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_smul]; congr 1; exact hcomp _
  rw [hsum2]
  let eqIdx : (∀ s : Fin d, Fin (n s)) ≃ (∀ t : Fin d, Fin (n (σ.symm t))) :=
    { toFun := fun j t => j (σ.symm t)
      invFun := fun idx s => finCongr (by simp) (idx (σ s))
      left_inv := fun j => funext fun s => Fin.ext (by
        dsimp only [finCongr_apply, Fin.val_cast]
        exact congrArg (fun u => (j u).1) (σ.symm_apply_apply s))
      right_inv := fun idx => funext fun t => Fin.ext (by
        dsimp only [finCongr_apply, Fin.val_cast]
        exact congrArg (fun u => (idx u).1) (σ.apply_symm_apply t)) }
  rw [← Equiv.sum_comp eqIdx.symm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only [eqIdx]
  congr 1
  congr 1; funext t
  congr 1
  exact Fin.ext (by
    change (idx (σ (σ.symm t))).1 = (idx t).1
    exact congrArg (fun u => (idx u).1) (σ.apply_symm_apply t))

private lemma relabelObj_polyMulKObj_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (σ : Equiv.Perm (Fin k)) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    MME.TensorObj.Isomorphic
      (relabelObj K σ (polyMulKObj K out L))
      (polyMulKObj K (σ out) (L ∘ σ.symm)) := by
  have hL' : ∀ j : Fin k, j ≠ σ out → 0 < (L ∘ σ.symm) j := fun j hj =>
    hL (σ.symm j) fun h => hj (by rw [← h, σ.apply_symm_apply])
  rw [polyMulKObj_eq_coordTensor hk out L hL, polyMulKObj_eq_coordTensor hk (σ out) (L ∘ σ.symm) hL']
  let d₁ : Fin k → ℕ := fun s => if s = out then ∑ j ∈ Finset.univ.erase out, L j else L s
  let d₂ : Fin k → ℕ := fun t => if t = σ out then ∑ j ∈ Finset.univ.erase (σ out), (L ∘ σ.symm) j else (L ∘ σ.symm) t
  refine (relabelObj_coordTensor_perm_iso σ d₁ _).trans ?_
  have hsum : ∑ j ∈ Finset.univ.erase out, L j = ∑ j ∈ Finset.univ.erase (σ out), (L ∘ σ.symm) j := by
    refine Finset.sum_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩) (fun j _ => by simp)
    · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, σ.apply_symm_apply]), Finset.mem_univ _⟩
  have hd_eq : ∀ t : Fin k, (d₁ ∘ σ.symm) t = d₂ t := by
    intro t; dsimp only [d₁, d₂, Function.comp_apply]
    by_cases ht : t = σ out
    · rw [if_pos ht, if_pos (by rw [ht, σ.symm_apply_apply]), hsum]; rfl
    · rw [if_neg ht, if_neg (fun h => ht (by rw [← h, σ.apply_symm_apply]))]
  refine coordTensor_iso_of_equiv (n₁ := d₁ ∘ σ.symm) (n₂ := d₂) (fun t => finCongr (hd_eq t)) _ _ fun idx => ?_
  have hsum_val : (∑ j ∈ Finset.univ.erase out, (finCongr (by simp : d₁ (σ.symm (σ j)) = d₁ j) (idx (σ j))).1) =
      ∑ j ∈ Finset.univ.erase (σ out), ((finCongr (hd_eq j)) (idx j)).1 := by
    refine Finset.sum_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩) (fun j _ => by simp)
    · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, σ.apply_symm_apply]), Finset.mem_univ _⟩
  refine if_congr ?_ rfl rfl
  rw [hsum_val]; simp

private lemma lemma_4_3_c23_sup (ctx : StarCtx) {b : ℝ} (hb : 0 < b)
    (H : ScalePrice ctx.F 4 (by omega))
    (hH_eq : starPrice4 ctx ![1, 1, b, b] = some H)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ) (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont2 : ContinuousOn (P_prof 2) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 2 → j ≠ 3 → t j = t' j) → c_asymp 2 3 t = c_asymp 2 3 t')
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 t + (H.scale - Price.dist (some H) 2 3) * Real.log lam)
    (hclim : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - Price.dist (some H) 2 3 * Real.log m)
        atTop (𝓝 (c_asymp 2 3 t)))
    (hsym01 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t) :
    let b₀₁ : ℝ := 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
    let B₀₁ : ℝ := H.scale - 2 * b
    let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
    (∀ t₀ t₁ : ℝ, 0 < t₀ → 0 < t₁ →
      c_asymp 2 3 ![t₀, t₁, 1, 1] - (t₀ + t₁) ≤
        c_asymp 2 3 u + B₀₁ * Real.log (1 + Δ₄ / b₀₁) - B₀₁) ∧
    (0 < B₀₁ / 2 ∧
      c_asymp 2 3 ![B₀₁ / 2, B₀₁ / 2, 1, 1] - (B₀₁ / 2 + B₀₁ / 2) =
        c_asymp 2 3 u + B₀₁ * Real.log (1 + Δ₄ / b₀₁) - B₀₁) := by
  intro b₀₁ Δ₄ B₀₁ u
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  obtain ⟨H', hH'_eq, hH'_scale, hH'_dist⟩ :=
    starPrice4_some ctx (a := ![1, 1, b⁻¹, b⁻¹]) (fun j => by fin_cases j <;> simp [hb_inv])
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hσ_symm : σ.symm = σ := by ext i; fin_cases i <;> decide
  have hσ_val : σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 := by decide
  have heval_rel : ∀ (T : MME.TensorObj ctx.F 4), T.t ≠ 0 →
      Price.eval (some H') T = b⁻¹ * Price.eval (some H) (relabelObj ctx.F σ T) := by
    intro T hT
    rw [← hH'_eq, ← hH_eq]; unfold starPrice4
    have hmul : ∀ i : Fin 4, (![1, 1, b⁻¹, b⁻¹] : Fin 4 → ℝ) i = b⁻¹ * (![b, b, 1, 1] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> simp [inv_mul_cancel₀ hb.ne']
    simp_rw [hmul]
    have hh := ctx.hHomog (by omega) id ![b, b, 1, 1] (fun i => by fin_cases i <;> simp [hb.le]) b⁻¹ hb_inv T hT
    dsimp only [id_eq] at hh
    rw [hh]
    have hs := ctx.hSymm (by omega) σ id ![b, b, 1, 1] (fun i => by fin_cases i <;> simp [hb.le]) T hT
    dsimp only [id_eq] at hs
    rw [← hs]
    have hcomp : (fun s : Fin 4 => ctx.ray (σ s) (![b, b, 1, 1] s)) =
        (fun j : Fin 4 => ctx.ray j (![1, 1, b, b] j)) ∘ σ := by
      funext s; fin_cases s <;> simp [hσ_val]
    rw [hcomp, ctx.X.price_relabel (by omega) (by omega) σ _ T hT]
  have hH_scale_eq : H.scale = D4 ctx ![1, 1, b, b] := by unfold D4; rw [hH_eq]; rfl
  have hH'_scale_rel : H'.scale = b⁻¹ * H.scale := by
    rw [hH'_scale, hH_scale_eq]
    have h1 : (![1, 1, b⁻¹, b⁻¹] : Fin 4 → ℝ) = fun i => b⁻¹ * (![b, b, 1, 1] : Fin 4 → ℝ) i := by
      funext i; fin_cases i <;> simp [inv_mul_cancel₀ hb.ne']
    have h2 : (![b, b, 1, 1] : Fin 4 → ℝ) = (![1, 1, b, b] : Fin 4 → ℝ) ∘ σ := by
      funext i; fin_cases i <;> simp [hσ_val]
    rw [h1, D4_homog ctx ![b, b, 1, 1] (fun i => by fin_cases i <;> simp [hb.le]) hb_inv,
      h2, D4_perm ctx σ ![1, 1, b, b] (fun i => by fin_cases i <;> simp [hb.le])]
  have hd23 : Price.dist (some H) 2 3 = 2 * b := by
    rw [← hH_eq]; unfold starPrice4; rw [ctx.X.price_edge]
    have := ctx.hdist_ne 2 3 b b (by decide) hb.le hb.le; simp; linarith
  have hd01' : Price.dist (some H') 0 1 = 2 := by
    have := hH'_dist 0 1 (by decide); simp at this; linarith
  let P_prof' (ℓ : Fin 4) (t : Fin 4 → ℝ) : ℝ := b⁻¹ * P_prof (σ ℓ) (t ∘ σ)
  let c_asymp' (i ℓ : Fin 4) (t : Fin 4 → ℝ) : ℝ := b⁻¹ * c_asymp (σ i) (σ ℓ) (t ∘ σ)
  have hPlim' : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H') (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H'.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof' ℓ t)) := by
    intro ℓ t ht
    have hbase := (hPlim (σ ℓ) (t ∘ σ) (fun j => ht (σ j))).const_mul b⁻¹
    refine hbase.congr fun N => ?_
    have hne1 : (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)).t ≠ 0 :=
      polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => by omega)
    have hne2 : (polyMulKObj ctx.F (σ ℓ) ((fun j => max 1 ⌊(N : ℝ) * t j⌋₊) ∘ σ.symm)).t ≠ 0 :=
      polyMulKObj_ne_zero (by omega) (σ ℓ) _ (fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hiso := relabelObj_polyMulKObj_iso (K := ctx.F) (by omega) σ ℓ
      (fun j => max 1 ⌊(N : ℝ) * t j⌋₊) (fun _ _ => by omega)
    have hne_rel : (relabelObj ctx.F σ (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊))).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf; exact hne2 hf.symm
    rw [heval_rel _ hne1, pb_eval_iso (some H) hiso hne_rel hne2, hσ_symm, hH'_scale_rel]
    have hfun : ((fun j => max 1 ⌊(N : ℝ) * t j⌋₊) ∘ σ) = (fun j => max 1 ⌊(N : ℝ) * (t ∘ σ) j⌋₊) := rfl
    rw [hfun]; ring
  have hPcont' : ContinuousOn (P_prof' 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } := by
    have hcomp_cont : Continuous (fun t : Fin 4 → ℝ => t ∘ σ) :=
      continuous_pi fun j => continuous_apply (σ j)
    refine continuousOn_const.mul (hPcont2.comp hcomp_cont.continuousOn fun t ht j => ht (σ j))
  have hc_indep' : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp' 0 1 t = c_asymp' 0 1 t' := by
    intro t t' ht ht' hagree
    dsimp only [c_asymp']; rw [hσ_val.1, hσ_val.2.1]; congr 1
    refine hc_indep (t ∘ σ) (t' ∘ σ) (fun j => ht (σ j)) (fun j => ht' (σ j)) fun j hj2 hj3 => ?_
    exact hagree (σ j) (fun h => hj2 (σ.injective (by rw [h, hσ_val.2.2.1])))
      (fun h => hj3 (σ.injective (by rw [h, hσ_val.2.2.2])))
  have hc_scale' : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp' 0 1 (fun j => lam * t j) = c_asymp' 0 1 t + (H'.scale - Price.dist (some H') 0 1) * Real.log lam := by
    intro t ht lam hlam
    dsimp only [c_asymp']; rw [hσ_val.1, hσ_val.2.1]
    have h := hc_scale (t ∘ σ) (fun j => ht (σ j)) lam hlam
    have hcomp : ((fun j => lam * t j) ∘ σ) = (fun j => lam * (t ∘ σ) j) := rfl
    rw [hcomp, h, hH'_scale_rel, hd01', hd23]
    field_simp [hb.ne']
  have hclim' : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof' 0 (Function.update t 1 m) - Price.dist (some H') 0 1 * Real.log m)
        atTop (𝓝 (c_asymp' 0 1 t)) := by
    intro t ht
    have hbase := (hclim (t ∘ σ) (fun j => ht (σ j))).const_mul b⁻¹
    refine hbase.congr fun m => ?_
    dsimp only [P_prof']; rw [hσ_val.1, hd01', hd23]
    have hupd : Function.update t 1 m ∘ σ = Function.update (t ∘ σ) 3 m := by
      funext j; fin_cases j <;> simp [hσ_val]
    rw [hupd]; field_simp [hb.ne']
  have hsym23' : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp' 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp' 0 1 t := by
    intro t ht
    dsimp only [c_asymp']; rw [hσ_val.1, hσ_val.2.1]; congr 1
    have hcomp : (t ∘ Equiv.swap (2 : Fin 4) 3) ∘ σ = (t ∘ σ) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext j; fin_cases j <;> simp [hσ_val, Equiv.swap_apply_def]
    rw [hcomp]; exact hsym01 (t ∘ σ) (fun j => ht (σ j))
  have hmain := ctx.hDiagConcav ctx.F H' b⁻¹ hb_inv hH'_dist P_prof' c_asymp'
    hPlim' hPcont' hc_indep' hc_scale' hclim' hsym23'
  dsimp only at hmain
  have h1pb : (1 : ℝ) + b ≠ 0 := by linarith
  have h1pbi : (1 : ℝ) + b⁻¹ ≠ 0 := by positivity
  have hB_rel : H'.scale - 2 = b⁻¹ * B₀₁ := by
    rw [hH'_scale_rel]; dsimp only [B₀₁]; field_simp [hb.ne']
  have hb23_rel : 2 * (b⁻¹) ^ 2 / (1 + b⁻¹) = b⁻¹ * b₀₁ := by
    dsimp only [b₀₁]; field_simp [hb.ne', h1pb, h1pbi]; ring
  have hΔ_rel : H'.scale - (2 + 2 * (b⁻¹) ^ 2 / (1 + b⁻¹)) = b⁻¹ * Δ₄ := by
    rw [hH'_scale_rel, hb23_rel]; dsimp only [Δ₄, b₀₁]; field_simp [hb.ne', h1pb]; ring
  have hrat_eq : (H'.scale - (2 + 2 * (b⁻¹) ^ 2 / (1 + b⁻¹))) / (2 * (b⁻¹) ^ 2 / (1 + b⁻¹)) = Δ₄ / b₀₁ := by
    rw [hΔ_rel, hb23_rel, mul_div_mul_left _ _ hb_inv.ne']
  have hu_rel : (![1 / (1 + b⁻¹), 1 / (1 + b⁻¹), b⁻¹ / (1 + b⁻¹), b⁻¹ / (1 + b⁻¹)] : Fin 4 → ℝ) ∘ σ = u := by
    funext j; fin_cases j <;> simp [hσ_val, u] <;> (field_simp [hb.ne', h1pb, h1pbi]; ring)
  have hopt_eq : (H'.scale - 2) / (2 * b⁻¹) = B₀₁ / 2 := by
    rw [hB_rel]; field_simp [hb.ne']
  constructor
  · intro t₀ t₁ ht₀ ht₁
    have h1 := mul_le_mul_of_nonneg_left (hmain.1 t₀ t₁ ht₀ ht₁) hb.le
    dsimp only [c_asymp'] at h1
    rw [hσ_val.1, hσ_val.2.1, hu_rel, hrat_eq, hB_rel] at h1
    have hcomp : (![1, 1, t₀, t₁] : Fin 4 → ℝ) ∘ σ = ![t₀, t₁, 1, 1] := by
      funext j; fin_cases j <;> simp [hσ_val]
    rw [hcomp] at h1
    have hlhs : b * (b⁻¹ * c_asymp 2 3 ![t₀, t₁, 1, 1] - b⁻¹ * (t₀ + t₁)) = c_asymp 2 3 ![t₀, t₁, 1, 1] - (t₀ + t₁) := by
      field_simp [hb.ne']
    have hrhs : b * (b⁻¹ * c_asymp 2 3 u + b⁻¹ * B₀₁ * Real.log (1 + Δ₄ / b₀₁) - b⁻¹ * B₀₁) =
        c_asymp 2 3 u + B₀₁ * Real.log (1 + Δ₄ / b₀₁) - B₀₁ := by
      field_simp [hb.ne']
    linarith
  · refine ⟨by rw [← hopt_eq]; exact hmain.2.1, ?_⟩
    have h2 := congrArg (b * ·) hmain.2.2
    dsimp only [c_asymp'] at h2
    rw [hσ_val.1, hσ_val.2.1, hu_rel, hrat_eq, hopt_eq, hB_rel] at h2
    have hcomp : (![1, 1, B₀₁ / 2, B₀₁ / 2] : Fin 4 → ℝ) ∘ σ = ![B₀₁ / 2, B₀₁ / 2, 1, 1] := by
      funext j; fin_cases j <;> simp [hσ_val]
    rw [hcomp] at h2
    have hlhs : b * (b⁻¹ * c_asymp 2 3 ![B₀₁ / 2, B₀₁ / 2, 1, 1] - b⁻¹ * (B₀₁ / 2 + B₀₁ / 2)) =
        c_asymp 2 3 ![B₀₁ / 2, B₀₁ / 2, 1, 1] - (B₀₁ / 2 + B₀₁ / 2) := by
      field_simp [hb.ne']
    have hrhs : b * (b⁻¹ * c_asymp 2 3 u + b⁻¹ * B₀₁ * Real.log (1 + Δ₄ / b₀₁) - b⁻¹ * B₀₁) =
        c_asymp 2 3 u + B₀₁ * Real.log (1 + Δ₄ / b₀₁) - B₀₁ := by
      field_simp [hb.ne']
    linarith


/-! ### `qProfile` (`Q_A(ℓ)`) and basic properties -/

private def qProfile {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) : ℝ :=
  P.scale + sSup { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
    y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc }

private lemma qProfile_set_nonempty {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) :
    { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc }.Nonempty :=
  ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩

private lemma qProfile_set_bddAbove {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    BddAbove { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc } := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓmin : 0 < ℓmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ
    dsimp only [ℓmin]; rw [hi₀]; exact hℓ i₀
  refine ⟨P.scale * Real.log (P.scale / ℓmin) - P.scale, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have hsum_er : ∑ j ∈ Finset.univ.erase (Fin.last n), t j = ∑ i : Fin n, t i.castSucc := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin n)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩,
        by apply Fin.ext; rfl⟩)
      (fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
        exact congrArg t (Fin.ext rfl))
  have hP := polyProfile_le_scale_log_sum P (Fin.last n) (fun j _ => ht j)
  rw [hsum_er] at hP
  set S : ℝ := ∑ i : Fin n, t i.castSucc
  have hS : 0 < S := Finset.sum_pos (fun i _ => ht i.castSucc) Finset.univ_nonempty
  have hlin : ℓmin * S ≤ ∑ i : Fin n, ℓ i * t i.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le ℓ (Finset.mem_univ i)) (ht i.castSucc).le
  linarith [log_linear_max hD hℓmin hS]

private lemma le_qProfile {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 < t j) :
    P.scale + polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc ≤ qProfile hn P ℓ := by
  unfold qProfile
  have hle := le_csSup (qProfile_set_bddAbove hn P hD hℓ) ⟨t, ht, rfl⟩
  linarith

private lemma qProfile_le {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) (C : ℝ)
    (hC : ∀ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) →
      P.scale + polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc ≤ C) :
    qProfile hn P ℓ ≤ C := by
  unfold qProfile
  have hle : sSup { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc } ≤ C - P.scale := by
    refine csSup_le (qProfile_set_nonempty hn P ℓ) ?_
    rintro y ⟨t, ht, rfl⟩; linarith [hC t ht]
  linarith

private lemma qProfile_anti {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ ℓ' : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (hle : ∀ i, ℓ i ≤ ℓ' i) :
    qProfile hn P ℓ' ≤ qProfile hn P ℓ := by
  refine qProfile_le hn P ℓ' _ fun t ht => ?_
  have hsum : ∑ i : Fin n, ℓ i * t i.castSucc ≤ ∑ i : Fin n, ℓ' i * t i.castSucc :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (ht i.castSucc).le
  linarith [le_qProfile hn P hD hℓ t ht]

private lemma qProfile_scale {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) {c : ℝ} (hc : 0 < c) :
    qProfile hn P (fun i => c * ℓ i) = qProfile hn P ℓ - P.scale * Real.log c := by
  refine le_antisymm ?_ ?_
  · refine qProfile_le hn P (fun i => c * ℓ i) _ fun t ht => ?_
    have hsc := polyProfile_scale P (Fin.last n) (fun j _ => ht j) hc
    have h2 := le_qProfile hn P hD hℓ (fun j => c * t j) (fun j => mul_pos hc (ht j))
    have hlin : ∑ i : Fin n, ℓ i * (c * t i.castSucc) = ∑ i : Fin n, (c * ℓ i) * t i.castSucc :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsc, hlin] at h2; linarith
  · have hle : qProfile hn P ℓ ≤ qProfile hn P (fun i => c * ℓ i) + P.scale * Real.log c := by
      refine qProfile_le hn P ℓ _ fun t ht => ?_
      have hsc := polyProfile_scale P (Fin.last n) (fun j _ => ht j) (inv_pos.mpr hc)
      have h2 := le_qProfile hn P hD (fun i => mul_pos hc (hℓ i))
        (fun j => c⁻¹ * t j) (fun j => mul_pos (inv_pos.mpr hc) (ht j))
      have hlin : ∑ i : Fin n, (c * ℓ i) * (c⁻¹ * t i.castSucc) = ∑ i : Fin n, ℓ i * t i.castSucc :=
        Finset.sum_congr rfl fun i _ => by field_simp [hc.ne']
      rw [hsc, hlin, Real.log_inv] at h2; linarith
    linarith

private lemma qProfile_continuousOn {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale) :
    ContinuousOn (qProfile hn P) { ℓ : Fin n → ℝ | ∀ i, 0 < ℓ i } := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Metric.continuousOn_iff]
  intro ℓ hℓ ε hε
  let lam : ℝ := Real.exp (ε / (2 * P.scale))
  have hlam1 : 1 < lam := Real.one_lt_exp_iff.mpr (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hlog_lam : P.scale * Real.log lam = ε / 2 := by
    dsimp only [lam]; rw [Real.log_exp]; field_simp [hD.ne']
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓmin : 0 < ℓmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ
    dsimp only [ℓmin]; rw [hi₀]; exact hℓ i₀
  let δ : ℝ := (1 - lam⁻¹) * ℓmin
  have hδ : 0 < δ := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam1)) hℓmin
  refine ⟨δ, hδ, fun ℓ' hℓ' hdist => ?_⟩
  have hbd : ∀ i, lam⁻¹ * ℓ i ≤ ℓ' i ∧ ℓ' i ≤ lam * ℓ i := by
    intro i
    have hdi : |ℓ' i - ℓ i| < δ := by
      have := dist_le_pi_dist ℓ' ℓ i; rw [Real.dist_eq] at this; linarith
    have hli : ℓmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
    have h1 : (1 - lam⁻¹) * ℓ i ≥ δ := mul_le_mul_of_nonneg_left hli (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hlam1).le)
    have h2 : (lam - 1) * ℓ i ≥ (1 - lam⁻¹) * ℓ i := by
      refine mul_le_mul_of_nonneg_right ?_ (hℓ i).le
      have : (lam - 1) ^ 2 ≥ 0 := sq_nonneg _
      have : 1 - lam⁻¹ = (lam - 1) / lam := by field_simp [hlam0.ne']
      rw [this]; exact div_le_self (by linarith) hlam1.le
    rw [abs_lt] at hdi
    constructor <;> nlinarith
  have hup := (qProfile_anti hn P hD (fun i => mul_pos (inv_pos.mpr hlam0) (hℓ i))
    (fun i => (hbd i).1)).trans_eq (qProfile_scale hn P hD hℓ (inv_pos.mpr hlam0))
  have hlo := (qProfile_scale hn P hD hℓ hlam0).symm.trans_le
    (qProfile_anti hn P hD hℓ' (fun i => (hbd i).2))
  rw [Real.log_inv] at hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith



private def QStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a ℓ : Fin k → ℝ) : ℝ :=
  qProfile (by omega : 0 < k)
    (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)) ℓ

private lemma QStar_hasDerivAt (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) :
    HasDerivAt (fun t : ℝ => QStar ctx hk idx a (fun i => ℓ i + t))
      (-(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / ℓ i))).scale) 0 :=
  ctx.hRadialDeriv k hk idx hidx a ℓ ha hℓ

/-! ## Section 4: Lemma 4.4(2) — `GStar`, ray integral, and boundary limits `Λ_S(a)` -/

private def Hk {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, (a i)⁻¹)⁻¹

private def DkStar {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk a

private def uStar {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  1 - ((k : ℝ) - 2) * Hk a / a i

private def ΔStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) : ℝ :=
  (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale - DkStar a

private def ΘStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (w : Fin k → ℝ) : ℝ :=
  ΔStar ctx hk idx (fun i => (w i)⁻¹)

private def GStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a s : Fin k → ℝ) : ℝ :=
  QStar ctx hk idx a (fun i => a i * s i) +
    (∑ i : Fin k, a i * Real.log (s i)) -
    ((k : ℝ) - 2) ^ 2 * Hk a * Real.log (∑ i : Fin k, s i)

private lemma Hk_pos {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    0 < Hk a := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact inv_pos.mpr (Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty)

private lemma Hk_inv_vec {k : ℕ} (w : Fin k → ℝ) :
    Hk (fun i => (w i)⁻¹) = (∑ i : Fin k, w i)⁻¹ := by
  unfold Hk; congr 1; exact Finset.sum_congr rfl fun i _ => inv_inv (w i)

private lemma Hk_scale {k : ℕ} (a : Fin k → ℝ) {c : ℝ} (_hc : 0 < c) :
    Hk (fun i => c * a i) = c * Hk a := by
  unfold Hk
  have hsum : ∑ i : Fin k, (c * a i)⁻¹ = c⁻¹ * ∑ i : Fin k, (a i)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_inv c (a i)
  rw [hsum, mul_inv, inv_inv]

private lemma DkStar_scale {k : ℕ} (a : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    DkStar (fun i => c * a i) = c * DkStar a := by
  unfold DkStar
  rw [← Finset.mul_sum, Hk_scale a hc]; ring

private lemma ΔStar_scale (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) :
    ΔStar ctx hk idx (fun i => c * a i) = c * ΔStar ctx hk idx a := by
  unfold ΔStar
  rw [price_scale_homog ctx (by omega) idx a (fun i => (ha i).le) hc, DkStar_scale a hc]; ring

private lemma ΘStar_scale (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    ΘStar ctx hk idx (fun i => c * w i) = c⁻¹ * ΘStar ctx hk idx w := by
  unfold ΘStar
  have h1 : (fun i : Fin k => (c * w i)⁻¹) = fun i => c⁻¹ * (w i)⁻¹ :=
    funext fun i => mul_inv c (w i)
  rw [h1]
  exact ΔStar_scale ctx hk idx (fun i => (w i)⁻¹) (fun i => inv_pos.mpr (hw i)) (inv_pos.mpr hc)

private lemma bS_eq_sum_au {k : ℕ} (hk : 2 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {p q : Fin k} (hpq : p ≠ q) :
    ∑ j ∈ (Finset.univ.erase p).erase q, a j * uStar a j = DkStar a - (a p + a q) := by
  let S := (Finset.univ.erase p).erase q
  have hcard : (S.card : ℝ) = (k : ℝ) - 2 := by
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have hc : S.card = k - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc, Nat.cast_sub (by omega)]; norm_num
  have hterm : ∀ j ∈ S, a j * uStar a j = a j - ((k : ℝ) - 2) * Hk a := fun j _ => by
    unfold uStar; field_simp [(ha j).ne']
  have hsum_a : ∑ j ∈ S, a j = (∑ i : Fin k, a i) - (a p + a q) := by
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase p) a hq_mem
    have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ p)
    dsimp only [S]; linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum_a]
  unfold DkStar; ring

private lemma uStar_three_pos {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (i : Fin 3) :
    0 < uStar a i := by
  unfold uStar Hk
  have hsum_pos : 0 < ∑ j : Fin 3, (a j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) Finset.univ_nonempty
  have hlt : (a i)⁻¹ < ∑ j : Fin 3, (a j)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (a j)⁻¹) (Finset.mem_univ i)]
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp)
    linarith [Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) hne]
  have hdiv : ((∑ j : Fin 3, (a j)⁻¹)⁻¹) / a i < 1 := by
    rw [div_lt_one (ha i)]
    calc (∑ j : Fin 3, (a j)⁻¹)⁻¹ < ((a i)⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr (ha i)) hlt
      _ = a i := inv_inv (a i)
  have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  rw [h3, one_mul]; linarith

private lemma Hk_four_symm {b : ℝ} (hb : 0 < b) :
    Hk (![1, 1, b, b] : Fin 4 → ℝ) = b / (2 * (1 + b)) := by
  unfold Hk
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  field_simp [hb.ne', h1b]; ring

private lemma DkStar_four_symm {b : ℝ} (hb : 0 < b) :
    DkStar (![1, 1, b, b] : Fin 4 → ℝ) = 2 + 2 * b ^ 2 / (1 + b) := by
  unfold DkStar
  rw [Hk_four_symm hb, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  field_simp [h1b]; ring

private lemma uStar_four_symm {b : ℝ} (hb : 0 < b) :
    uStar (![1, 1, b, b] : Fin 4 → ℝ) = ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)] := by
  funext j; unfold uStar; rw [Hk_four_symm hb]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  fin_cases j <;> simp <;> (field_simp [hb.ne', h1b]; ring)

private lemma Hk_three_symm {b : ℝ} (hb : 0 < b) :
    Hk (![1, 1, b] : Fin 3 → ℝ) = b / (1 + 2 * b) := by
  unfold Hk
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  field_simp [hb.ne', h12b]; ring

private lemma DkStar_three_symm {b : ℝ} (hb : 0 < b) :
    DkStar (![1, 1, b] : Fin 3 → ℝ) = 2 + 2 * b ^ 2 / (1 + 2 * b) := by
  unfold DkStar
  rw [Hk_three_symm hb, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  field_simp [h12b]; ring

private lemma uStar_three_symm {b : ℝ} (hb : 0 < b) :
    uStar (![1, 1, b] : Fin 3 → ℝ) = ![(1 + b) / (1 + 2 * b), (1 + b) / (1 + 2 * b), 2 * b / (1 + 2 * b)] := by
  funext j; unfold uStar; rw [Hk_three_symm hb]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  fin_cases j <;> simp <;> (field_simp [hb.ne', h12b]; ring)

private lemma GStar_scale (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a s : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i) {lam : ℝ} (hlam : 0 < lam) :
    GStar ctx hk idx a (fun i => lam * s i) = GStar ctx hk idx a s - ΔStar ctx hk idx a * Real.log lam := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  unfold GStar QStar ΔStar DkStar
  let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
  have hD_A : 0 < P_A.scale := by
    have h1 := pb_dist_le_scale P_A (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
    dsimp only [P_A] at h1; rw [ctx.X.price_edge] at h1; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    rw [dist_comm, ctx.hdistO _ _ (ha _).le] at h1; linarith [ha ⟨0, by omega⟩]
  have hscale_eq : P_A.scale = (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale :=
    scale_add_origin ctx (by omega : 1 < k) idx a (fun i => (ha i).le) ⟨0, by omega⟩ ⟨1, by omega⟩
      (fun h => by have := hidx h; simp at this) (ha _) (ha _)
  have hq : qProfile (by omega : 0 < k) P_A (fun i => a i * (lam * s i)) =
      qProfile (by omega : 0 < k) P_A (fun i => a i * s i) - P_A.scale * Real.log lam := by
    have heq : (fun i : Fin k => a i * (lam * s i)) = fun i => lam * (a i * s i) := funext fun i => by ring
    rw [heq]; exact qProfile_scale (by omega) P_A hD_A (fun i => mul_pos (ha i) (hs i)) hlam
  have hlog1 : ∑ i : Fin k, a i * Real.log (lam * s i) =
      (∑ i : Fin k, a i * Real.log (s i)) + (∑ i : Fin k, a i) * Real.log lam := by
    have hterm : ∀ i : Fin k, a i * Real.log (lam * s i) = a i * Real.log (s i) + a i * Real.log lam := fun i => by
      rw [Real.log_mul hlam.ne' (hs i).ne']; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_s : 0 < ∑ i : Fin k, s i := Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty
  have hlog2 : Real.log (∑ i : Fin k, lam * s i) = Real.log lam + Real.log (∑ i : Fin k, s i) := by
    rw [← Finset.mul_sum, Real.log_mul hlam.ne' hsum_s.ne']
  change qProfile (by omega : 0 < k) P_A (fun i => a i * (lam * s i)) + _ - _ =
      qProfile (by omega : 0 < k) P_A (fun i => a i * s i) + _ - _ - _
  rw [hq, hscale_eq, hlog1, hlog2]; ring

private lemma GStar_continuousOn (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    ContinuousOn (GStar ctx hk idx a) { s : Fin k → ℝ | ∀ i, 0 < s i } := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
  have hD_A : 0 < P_A.scale := by
    have h1 := pb_dist_le_scale P_A (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
    dsimp only [P_A] at h1; rw [ctx.X.price_edge] at h1; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    rw [dist_comm, ctx.hdistO _ _ (ha _).le] at h1; linarith [ha ⟨0, by omega⟩]
  have hq_cont : ContinuousOn (fun s : Fin k → ℝ => QStar ctx hk idx a (fun i => a i * s i))
      { s : Fin k → ℝ | ∀ i, 0 < s i } := by
    refine (qProfile_continuousOn (by omega) P_A hD_A).comp ?_ fun s hs i => mul_pos (ha i) (hs i)
    exact (continuous_pi fun i => continuous_const.mul (continuous_apply i)).continuousOn
  have hsum_log : ContinuousOn (fun s : Fin k → ℝ => ∑ i : Fin k, a i * Real.log (s i))
      { s : Fin k → ℝ | ∀ i, 0 < s i } := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact (continuous_apply i).continuousOn.log fun s hs => (hs i).ne'
  have htot_log : ContinuousOn (fun s : Fin k → ℝ => ((k : ℝ) - 2) ^ 2 * Hk a * Real.log (∑ i : Fin k, s i))
      { s : Fin k → ℝ | ∀ i, 0 < s i } := by
    refine continuousOn_const.mul ?_
    exact (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn.log fun s hs =>
      (Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty).ne'
  exact (hq_cont.add hsum_log).sub htot_log

private lemma ray_scale_continuousOn (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx) :
    ContinuousOn (fun a : Fin k → ℝ => (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale)
      { a : Fin k → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / ((k : ℝ) + 1), by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hsub := ray_scale_sub_le ctx hk idx hidx ha hb
  have hcoord : ∀ i : Fin k, |b i - a i| < ε / ((k : ℝ) + 1) := fun i => by
    have hi := dist_le_pi_dist b a i
    rw [Real.dist_eq] at hi; exact lt_of_le_of_lt hi hdist
  have hsum : ∑ i : Fin k, |b i - a i| < ε := by
    calc ∑ i : Fin k, |b i - a i|
        ≤ ∑ _i : Fin k, (ε / ((k : ℝ) + 1)) := Finset.sum_le_sum fun i _ => (hcoord i).le
      _ = (k : ℝ) * (ε / ((k : ℝ) + 1)) := by simp
      _ < ε := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have : (k : ℝ) * (ε / ((k : ℝ) + 1)) = ((k : ℝ) * ε) / ((k : ℝ) + 1) := by ring
          rw [this, div_lt_iff₀ hk1]; nlinarith
  exact lt_of_le_of_lt hsub hsum

private lemma ΘStar_continuousOn (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx) :
    ContinuousOn (ΘStar ctx hk idx) { w : Fin k → ℝ | ∀ i, 0 < w i } := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  unfold ΘStar ΔStar DkStar
  have hinv_cont : ContinuousOn (fun w : Fin k → ℝ => fun i => (w i)⁻¹) { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    continuousOn_pi.mpr fun i => (continuous_apply i).continuousOn.inv₀ fun w hw => (hw i).ne'
  have hD : ContinuousOn (fun w : Fin k → ℝ =>
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i)⁻¹)).scale)
      { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    (ray_scale_continuousOn ctx hk idx hidx).comp hinv_cont fun w hw i => inv_pos.mpr (hw i)
  have hsum : ContinuousOn (fun w : Fin k → ℝ => ∑ i : Fin k, (w i)⁻¹) { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn.inv₀ fun w hw => (hw i).ne'
  have hH : ContinuousOn (fun w : Fin k → ℝ => ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w i)⁻¹))
      { w : Fin k → ℝ | ∀ i, 0 < w i } := by
    have heq : (fun w : Fin k → ℝ => ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w i)⁻¹)) =
        fun w => ((k : ℝ) - 2) ^ 2 * (∑ i : Fin k, w i)⁻¹ := funext fun w => by rw [Hk_inv_vec]
    rw [heq]
    exact continuousOn_const.mul ((continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn.inv₀
      fun w hw => (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty).ne')
  exact hD.sub (hsum.sub hH)

private lemma GStar_hasDerivAt_ray (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a s : Fin k → ℝ) (ha : ∀ i, 0 < a i) {t₀ : ℝ} (hw₀ : ∀ i, 0 < s i + t₀ * (a i)⁻¹) :
    HasDerivAt (fun t : ℝ => GStar ctx hk idx a (fun i => s i + t * (a i)⁻¹))
      (-ΘStar ctx hk idx (fun i => s i + t₀ * (a i)⁻¹)) t₀ := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let w₀ : Fin k → ℝ := fun i => s i + t₀ * (a i)⁻¹
  have hd_Q : HasDerivAt (fun t : ℝ => QStar ctx hk idx a (fun i => a i * (s i + t * (a i)⁻¹)))
      (-(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w₀ i)⁻¹)).scale) t₀ := by
    have hq0 := QStar_hasDerivAt ctx hk idx hidx a (fun i => a i * w₀ i) ha (fun i => mul_pos (ha i) (hw₀ i))
    have hdiv : ∀ i : Fin k, a i / (a i * w₀ i) = (w₀ i)⁻¹ := fun i => by
      field_simp [(ha i).ne', (hw₀ i).ne']
    simp_rw [hdiv] at hq0
    let g : ℝ → ℝ := fun t => t - t₀
    have hq0' : HasDerivAt (fun t : ℝ => QStar ctx hk idx a (fun i => a i * w₀ i + t))
        (-(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w₀ i)⁻¹)).scale) (g t₀) := by
      dsimp only [g]; rwa [sub_self]
    have hg : HasDerivAt g 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have hcomp := hq0'.comp t₀ hg
    rw [mul_one] at hcomp
    have hfun : (fun t : ℝ => QStar ctx hk idx a (fun i => a i * (s i + t * (a i)⁻¹))) =
        (fun t : ℝ => QStar ctx hk idx a (fun i => a i * w₀ i + t)) ∘ g := by
      funext t; dsimp only [Function.comp_apply, g, w₀]; congr 1; funext i; field_simp [(ha i).ne']; ring
    rw [hfun]; exact hcomp
  have hd_log1 : HasDerivAt (fun t : ℝ => ∑ i : Fin k, a i * Real.log (s i + t * (a i)⁻¹))
      (∑ i : Fin k, (w₀ i)⁻¹) t₀ := by
    have hi : ∀ i : Fin k, HasDerivAt (fun t : ℝ => a i * Real.log (s i + t * (a i)⁻¹)) (w₀ i)⁻¹ t₀ := fun i => by
      have hlin : HasDerivAt (fun t : ℝ => s i + t * (a i)⁻¹) (a i)⁻¹ t₀ := by
        simpa using ((hasDerivAt_id t₀).mul_const (a i)⁻¹).const_add (s i)
      have hlog := (hlin.log (hw₀ i).ne').const_mul (a i)
      have heq : a i * ((a i)⁻¹ / (s i + t₀ * (a i)⁻¹)) = (w₀ i)⁻¹ := by
        dsimp only [w₀]; field_simp [(ha i).ne', (hw₀ i).ne']
      rwa [heq] at hlog
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
    exact hsum
  have hd_log2 : HasDerivAt (fun t : ℝ => ((k : ℝ) - 2) ^ 2 * Hk a * Real.log (∑ i : Fin k, (s i + t * (a i)⁻¹)))
      (((k : ℝ) - 2) ^ 2 * Hk (fun i => (w₀ i)⁻¹)) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ => ∑ i : Fin k, (s i + t * (a i)⁻¹)) (∑ i : Fin k, (a i)⁻¹) t₀ :=
      HasDerivAt.fun_sum fun i _ => by simpa using ((hasDerivAt_id t₀).mul_const (a i)⁻¹).const_add (s i)
    have hsum_pos : 0 < ∑ i : Fin k, w₀ i := Finset.sum_pos (fun i _ => hw₀ i) Finset.univ_nonempty
    have hlog := (hlin.log hsum_pos.ne').const_mul (((k : ℝ) - 2) ^ 2 * Hk a)
    have hsum_ai : 0 < ∑ i : Fin k, (a i)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
    have heq : ((k : ℝ) - 2) ^ 2 * Hk a * ((∑ i : Fin k, (a i)⁻¹) / (∑ i : Fin k, w₀ i)) =
        ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w₀ i)⁻¹) := by
      rw [Hk_inv_vec]; unfold Hk; field_simp [hsum_ai.ne', hsum_pos.ne']
    rwa [heq] at hlog
  have hcomb := (hd_Q.add hd_log1).sub hd_log2
  have hval : -(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w₀ i)⁻¹)).scale +
      (∑ i : Fin k, (w₀ i)⁻¹) - ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w₀ i)⁻¹) =
      -ΘStar ctx hk idx w₀ := by
    unfold ΘStar ΔStar DkStar; ring
  rwa [hval] at hcomb

private lemma GStar_ray_integral (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a s : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i) {T : ℝ} (hT : 0 ≤ T) :
    GStar ctx hk idx a (fun i => s i + T * (a i)⁻¹) - GStar ctx hk idx a s =
      - ∫ t in (0 : ℝ)..T, ΘStar ctx hk idx (fun i => s i + t * (a i)⁻¹) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => GStar ctx hk idx a (fun i => s i + x * (a i)⁻¹))
        (-ΘStar ctx hk idx (fun i => s i + t * (a i)⁻¹)) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact GStar_hasDerivAt_ray ctx hk idx hidx a s ha fun i => by
      have : 0 ≤ t * (a i)⁻¹ := mul_nonneg ht.1 (inv_pos.mpr (ha i)).le
      linarith [hs i]
  have hcont : ContinuousOn (fun t : ℝ => -ΘStar ctx hk idx (fun i => s i + t * (a i)⁻¹)) (Set.uIcc 0 T) := by
    refine ContinuousOn.neg ?_
    refine (ΘStar_continuousOn ctx hk idx hidx).comp
      (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn ?_
    intro t ht i
    rw [Set.uIcc_of_le hT] at ht
    have : 0 ≤ t * (a i)⁻¹ := mul_nonneg ht.1 (inv_pos.mpr (ha i)).le
    linarith [hs i]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  have h0 : (fun i : Fin k => s i + (0 : ℝ) * (a i)⁻¹) = s := funext fun i => by simp
  rw [h0] at hftc
  exact hftc.symm

/-! ### Exact restrictions for the boundary limits `Λ_S(a)` -/

private lemma relabelObj_polyMulKObj_ne_zero {K : Type} [Field K] {d d' : ℕ} (hd : 2 ≤ d)
    (f : Fin d → Fin d') (out : Fin d) (L : Fin d → ℕ) (hL : ∀ j : Fin d, j ≠ out → 0 < L j) :
    (relabelObj K f (polyMulKObj K out L)).t ≠ 0 := by
  let dims : Fin d → ℕ := fun s => if s = out then ∑ j ∈ Finset.univ.erase out, L j else L s
  have hdim_pos : ∀ s : Fin d, 0 < dims s := fun s => by
    dsimp only [dims]
    by_cases hs : s = out
    · rw [if_pos hs]
      exact Finset.sum_pos (fun j hj => hL j (Finset.ne_of_mem_erase hj)) (Finset.card_pos.mp (by simp; omega))
    · rw [if_neg hs]; exact hL s hs
  intro h0
  let ev (t : Fin d') :
      PiTensorProduct K (fun a : { s : Fin d // f s = t } => finSpace K dims a.1) →ₗ[K] K :=
    PiTensorProduct.lift
      { toFun := fun v => ∏ a : { s : Fin d // f s = t }, v a ⟨0, hdim_pos a.1⟩
        map_update_add' := fun v i₀ x y => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [Function.update_self, Pi.add_apply]
          have hrest : ∀ z : finSpace K dims i₀.1,
              (∏ a ∈ Finset.univ.erase i₀, Function.update v i₀ z a ⟨0, hdim_pos a.1⟩) =
              ∏ a ∈ Finset.univ.erase i₀, v a ⟨0, hdim_pos a.1⟩ := fun z =>
            Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
          rw [hrest (x + y), hrest x, hrest y, add_mul]
        map_update_smul' := fun v i₀ c x => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
          have hrest : ∀ z : finSpace K dims i₀.1,
              (∏ a ∈ Finset.univ.erase i₀, Function.update v i₀ z a ⟨0, hdim_pos a.1⟩) =
              ∏ a ∈ Finset.univ.erase i₀, v a ⟨0, hdim_pos a.1⟩ := fun z =>
            Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
          rw [hrest (c • x), hrest x, mul_assoc] }
  have hval0 : (constantBaseRingEquiv (Fin d') K)
      (PiTensorProduct.map ev (relabelObj K f (polyMulKObj K out L)).t) = 0 := by
    have h1 : (relabelObj K f (polyMulKObj K out L)).t =
        (0 : PiTensorProduct K (fun t : Fin d' =>
          PiTensorProduct K (fun a : { s : Fin d // f s = t } => finSpace K dims a.1))) := h0
    rw [h1, map_zero, map_zero]
  let Lrel := PiTensorProduct.lift (relabelMultilinear K f (polyMulKObj K out L))
  have hcalc : (constantBaseRingEquiv (Fin d') K)
      (PiTensorProduct.map ev (relabelObj K f (polyMulKObj K out L)).t) = 1 := by
    change (constantBaseRingEquiv (Fin d') K) (PiTensorProduct.map ev (Lrel (polyMulKObj K out L).t)) = 1
    let wOf (degs : (j : { j : Fin d // j ≠ out }) → Fin (L j.1)) : ∀ s : Fin d, finSpace K dims s :=
      fun s => if hs : s = out then
        if hlt : (∑ j : { j : Fin d // j ≠ out }, (degs j).1) < dims s then
          Pi.single ⟨∑ j : { j : Fin d // j ≠ out }, (degs j).1, hlt⟩ (1 : K)
        else 0
      else Pi.single ⟨(degs ⟨s, hs⟩).1, by dsimp only [dims]; rw [if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ (1 : K)
    have hsumL : Lrel (polyMulKObj K out L).t = ∑ degs, Lrel (tprod K (s := (polyMulKObj K out L).V) (wOf degs)) := by
      show Lrel (∑ degs, tprod K (s := (polyMulKObj K out L).V) (wOf degs)) = _
      exact map_sum Lrel _ _
    rw [hsumL]
    have hmap_sum : PiTensorProduct.map ev (∑ degs, Lrel (tprod K (s := (polyMulKObj K out L).V) (wOf degs))) =
        ∑ degs, PiTensorProduct.map ev (Lrel (tprod K (s := (polyMulKObj K out L).V) (wOf degs))) :=
      map_sum (PiTensorProduct.map ev) _ _
    erw [hmap_sum]; rw [map_sum]
    let degs0 : (j : { j : Fin d // j ≠ out }) → Fin (L j.1) := fun j => ⟨0, hL j.1 j.2⟩
    rw [Finset.sum_eq_single degs0]
    · have hlt0 : Lrel (tprod K (s := (polyMulKObj K out L).V) (wOf degs0)) =
          relabelMultilinear K f (polyMulKObj K out L) (wOf degs0) :=
        PiTensorProduct.lift.tprod (wOf degs0)
      erw [hlt0]
      change (constantBaseRingEquiv (Fin d') K) (PiTensorProduct.map ev
        (tprod K fun t => tprod K (s := fun a : { s : Fin d // f s = t } => finSpace K dims a.1) fun a => wOf degs0 a.1)) = 1
      rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      refine Finset.prod_eq_one fun t _ => ?_
      dsimp only [ev]; rw [PiTensorProduct.lift.tprod]
      change (∏ a : { s : Fin d // f s = t }, wOf degs0 a.1 ⟨0, hdim_pos a.1⟩) = 1
      refine Finset.prod_eq_one fun a _ => ?_
      dsimp only [wOf, degs0]
      by_cases ha : a.1 = out
      · rw [dif_pos ha, dif_pos (by simp [hdim_pos a.1])]
        simp
      · rw [dif_neg ha]; simp
    · intro degs _ hne
      have hex : ∃ j : { j : Fin d // j ≠ out }, (degs j).1 ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext fun j => Fin.ext (hall j))
      obtain ⟨j₀, hj₀⟩ := hex
      have hltw : Lrel (tprod K (s := (polyMulKObj K out L).V) (wOf degs)) =
          relabelMultilinear K f (polyMulKObj K out L) (wOf degs) :=
        PiTensorProduct.lift.tprod (wOf degs)
      erw [hltw]
      change (constantBaseRingEquiv (Fin d') K) (PiTensorProduct.map ev
        (tprod K fun t => tprod K (s := fun a : { s : Fin d // f s = t } => finSpace K dims a.1) fun a => wOf degs a.1)) = 0
      rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      refine Finset.prod_eq_zero (Finset.mem_univ (f j₀.1)) ?_
      dsimp only [ev]; rw [PiTensorProduct.lift.tprod]
      change (∏ a : { s : Fin d // f s = f j₀.1 }, wOf degs a.1 ⟨0, hdim_pos a.1⟩) = 0
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨j₀.1, rfl⟩ : { s : Fin d // f s = f j₀.1 })) ?_
      dsimp only [wOf]; rw [dif_neg j₀.2]
      rw [Pi.single_apply, if_neg (fun heq => hj₀ (congrArg Fin.val heq).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcalc] at hval0; exact one_ne_zero hval0

private lemma relabel_merge_origin_polyMul_restrict {K : Type} [Field K] {k : ℕ} (hk : 2 < k)
    (p : Fin k) (L : Fin k → ℕ) (_hL : ∀ i : Fin k, 0 < L i) :
    MME.TensorObj.Restrict
      (relabelObj K (Fin.lastCases p id) (polyMulKObj K (Fin.last k) (Fin.snoc (α := fun _ => ℕ) L 1)))
      (polyMulKObj K p L) := by
  let g : Fin (k + 1) → Fin k := Fin.lastCases p id
  let Lext : Fin (k + 1) → ℕ := Fin.snoc L 1
  let dims_p : Fin k → ℕ := fun s => if s = p then ∑ j ∈ Finset.univ.erase p, L j else L s
  let dims_ext : Fin (k + 1) → ℕ := fun s => if s = Fin.last k then ∑ j ∈ Finset.univ.erase (Fin.last k), Lext j else Lext s
  have hsum_ext : ∑ j ∈ Finset.univ.erase (Fin.last k), Lext j = ∑ j : Fin k, L j := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin k)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
        have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        have harg : ∀ j₁ j₂ : Fin (k + 1), j₁ = j₂ → Lext j₁ = Lext j₂ := by rintro _ _ rfl; rfl
        rw [harg j _ hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc])
  have hsum_split : (∑ j ∈ Finset.univ.erase p, L j) + L p = ∑ j : Fin k, L j := by
    rw [add_comm]; exact Finset.add_sum_erase Finset.univ L (Finset.mem_univ p)
  have hdim_ext_last : dims_ext (Fin.last k) = ∑ j : Fin k, L j := by simp [dims_ext, hsum_ext]
  have hdim_ext_cast : ∀ i : Fin k, dims_ext i.castSucc = L i := fun i => by
    simp [dims_ext, Fin.castSucc_ne_last, Lext]
  have hdim_p_other : ∀ t : Fin k, t ≠ p → dims_p t = L t := fun t ht => by simp [dims_p, ht]
  have hg_last : g (Fin.last k) = p := by simp [g]
  have hg_cast : ∀ i : Fin k, g i.castSucc = i := fun i => by simp [g]
  have hfib_p : ∀ a : { s : Fin (k + 1) // g s = p }, a.1 = Fin.last k ∨ a.1 = p.castSucc := fun ⟨s, hs⟩ =>
    Fin.lastCases (fun _ => Or.inl rfl) (fun i hs' => by rw [hg_cast] at hs'; exact Or.inr (congrArg Fin.castSucc hs')) s hs
  have hfib_other : ∀ (t : Fin k), t ≠ p → ∀ a : { s : Fin (k + 1) // g s = t }, a.1 = t.castSucc := by
    intro t ht ⟨s, hs⟩
    refine Fin.lastCases ?_ (fun i => ?_) s hs
    · intro h; rw [hg_last] at h; exact absurd h.symm ht
    · intro h; rw [hg_cast] at h; exact congrArg Fin.castSucc h
  let mkP (d : Fin (dims_p p)) (up : Fin (L p)) (a : { s : Fin (k + 1) // g s = p }) :
      finSpace K dims_ext a.1 :=
    if ha : a.1 = Fin.last k then
      Pi.single (⟨d.1 + up.1, by
        rw [ha, hdim_ext_last, ← hsum_split]
        have hd : d.1 < ∑ j ∈ Finset.univ.erase p, L j := by simpa [dims_p] using d.2
        omega⟩ : Fin (dims_ext a.1)) (1 : K)
    else
      Pi.single (⟨up.1, by
        have hap : a.1 = p.castSucc := (hfib_p a).resolve_left ha
        rw [hap, hdim_ext_cast]; exact up.2⟩ : Fin (dims_ext a.1)) (1 : K)
  let psi (t : Fin k) : finSpace K dims_p t →ₗ[K]
      PiTensorProduct K (fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1) :=
    if ht : t = p then
      { toFun := fun v => ∑ d : Fin (dims_p p), v (finCongr (by rw [ht]) d) •
          ∑ up : Fin (L p), tprod K (s := fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1)
            (fun a => mkP d up ⟨a.1, a.2.trans ht⟩)
        map_add' := fun v w => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by simp only [Pi.add_apply, add_smul]
        map_smul' := fun c v => by
          rw [Finset.smul_sum]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul] }
    else
      { toFun := fun v => tprod K (s := fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1)
          (fun a => v ∘ finCongr (by rw [hfib_other t ht a, hdim_ext_cast, hdim_p_other t ht]))
        map_add' := fun v w => by
          let a0 : { s : Fin (k + 1) // g s = t } := ⟨t.castSucc, hg_cast t⟩
          have hfn : ∀ u : finSpace K dims_p t,
              (fun a : { s : Fin (k + 1) // g s = t } => u ∘ finCongr (by rw [hfib_other t ht a, hdim_ext_cast, hdim_p_other t ht])) =
              Function.update (fun a : { s : Fin (k + 1) // g s = t } => (0 : finSpace K dims_ext a.1)) a0
                (u ∘ finCongr (by rw [hdim_ext_cast, hdim_p_other t ht])) := by
            intro u; funext a; have ha : a = a0 := Subtype.ext (hfib_other t ht a); subst ha; simp
          rw [hfn (v + w), hfn v, hfn w]
          exact MultilinearMap.map_update_add (tprod K) _ a0 _ _
        map_smul' := fun c v => by
          let a0 : { s : Fin (k + 1) // g s = t } := ⟨t.castSucc, hg_cast t⟩
          have hfn : ∀ u : finSpace K dims_p t,
              (fun a : { s : Fin (k + 1) // g s = t } => u ∘ finCongr (by rw [hfib_other t ht a, hdim_ext_cast, hdim_p_other t ht])) =
              Function.update (fun a : { s : Fin (k + 1) // g s = t } => (0 : finSpace K dims_ext a.1)) a0
                (u ∘ finCongr (by rw [hdim_ext_cast, hdim_p_other t ht])) := by
            intro u; funext a; have ha : a = a0 := Subtype.ext (hfib_other t ht a); subst ha; simp
          rw [hfn (c • v), hfn v, RingHom.id_apply]
          exact MultilinearMap.map_update_smul (tprod K) _ a0 c _ }
  refine ⟨psi, ?_⟩
  change PiTensorProduct.map psi (polyMulKObj K p L).t =
    PiTensorProduct.lift (relabelMultilinear K g (polyMulKObj K (Fin.last k) Lext)) (polyMulKObj K (Fin.last k) Lext).t
  have hsum_lt_ext : ∀ degs : (j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1),
      (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1) < dims_ext (Fin.last k) := by
    intro degs
    have hlt_s : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1 <
        ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, Lext j.1 := by
      have hne : (Finset.univ : Finset { j : Fin (k + 1) // j ≠ Fin.last k }).Nonempty :=
        ⟨⟨(⟨0, by omega⟩ : Fin k).castSucc, Fin.castSucc_ne_last _⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ => (degs j).2
    have hsum_eq : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, Lext j.1 = dims_ext (Fin.last k) := by
      dsimp only [dims_ext]; rw [if_pos rfl]
      exact (Finset.sum_subtype (Finset.univ.erase (Fin.last k)) (fun x => by simp) Lext).symm
    omega
  have hsum_lt_p : ∀ degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1),
      (∑ j : { j : Fin k // j ≠ p }, (degs j).1) < dims_p p := by
    intro degs
    have hlt_s : ∑ j : { j : Fin k // j ≠ p }, (degs j).1 < ∑ j : { j : Fin k // j ≠ p }, L j.1 := by
      have hne : (Finset.univ : Finset { j : Fin k // j ≠ p }).Nonempty := by
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase p).card by simp; omega)
        exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ => (degs j).2
    have hsum_eq : ∑ j : { j : Fin k // j ≠ p }, L j.1 = dims_p p := by
      dsimp only [dims_p]; rw [if_pos rfl]
      exact (Finset.sum_subtype (Finset.univ.erase p) (fun x => by simp) L).symm
    omega
  let Lrel := PiTensorProduct.lift (relabelMultilinear K g (polyMulKObj K (Fin.last k) Lext))
  have hRHS : Lrel (polyMulKObj K (Fin.last k) Lext).t =
      ∑ degs : (j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1),
        tprod K (fun t : Fin k =>
          tprod K (s := fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1) fun a =>
            if ha : a.1 = Fin.last k then
              Pi.single (⟨∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1,
                by rw [ha]; exact hsum_lt_ext degs⟩ : Fin (dims_ext a.1)) (1 : K)
            else
              Pi.single (⟨(degs ⟨a.1, ha⟩).1, by
                dsimp only [dims_ext]; rw [if_neg ha]; exact (degs ⟨a.1, ha⟩).2⟩ : Fin (dims_ext a.1)) (1 : K)) := by
    show Lrel (∑ degs, tprod K (s := (polyMulKObj K (Fin.last k) Lext).V) _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun degs _ => ?_
    let w : ∀ s : Fin (k + 1), finSpace K dims_ext s := fun s =>
      if hs : s = Fin.last k then
        if hlt : (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1) < dims_ext s then
          Pi.single (⟨∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1, hlt⟩ : Fin (dims_ext s)) (1 : K)
        else 0
      else Pi.single (⟨(degs ⟨s, hs⟩).1, by dsimp only [dims_ext]; rw [if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ : Fin (dims_ext s)) (1 : K)
    have hlt : Lrel (tprod K w) = relabelMultilinear K g (polyMulKObj K (Fin.last k) Lext) w :=
      PiTensorProduct.lift.tprod w
    erw [hlt]
    change tprod K (fun t : Fin k => tprod K (s := fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1) fun a => w a.1) = _
    congr 1; funext t; congr 1; funext a; dsimp only [w]
    by_cases ha : a.1 = Fin.last k
    · rw [dif_pos ha, dif_pos ha, dif_pos (by rw [ha]; exact hsum_lt_ext degs)]
    · rw [dif_neg ha, dif_neg ha]
  have hLHS : PiTensorProduct.map psi (polyMulKObj K p L).t =
      ∑ degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1),
        ∑ up : Fin (L p),
          tprod K (fun t : Fin k =>
            tprod K (s := fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1) fun a =>
              if ht : t = p then
                mkP ⟨∑ j : { j : Fin k // j ≠ p }, (degs j).1, hsum_lt_p degs⟩ up ⟨a.1, a.2.trans ht⟩
              else
                Pi.single (⟨(degs ⟨t, ht⟩).1, by
                  rw [hfib_other t ht a, hdim_ext_cast]; exact (degs ⟨t, ht⟩).2⟩ : Fin (dims_ext a.1)) (1 : K)) := by
    show PiTensorProduct.map psi (∑ degs, tprod K (s := finSpace K dims_p) _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun degs _ => ?_
    rw [PiTensorProduct.map_tprod]
    let d0 : Fin (dims_p p) := ⟨∑ j : { j : Fin k // j ≠ p }, (degs j).1, hsum_lt_p degs⟩
    let baseV : ∀ t : Fin k, PiTensorProduct K (fun a : { s : Fin (k + 1) // g s = t } => finSpace K dims_ext a.1) :=
      fun t => psi t (if hs : t = p then
        if hlt : (∑ j : { j : Fin k // j ≠ p }, (degs j).1) < dims_p t then
          Pi.single (⟨∑ j : { j : Fin k // j ≠ p }, (degs j).1, hlt⟩ : Fin (dims_p t)) (1 : K)
        else 0
      else Pi.single (⟨(degs ⟨t, hs⟩).1, by dsimp only [dims_p]; rw [if_neg hs]; exact (degs ⟨t, hs⟩).2⟩ : Fin (dims_p t)) (1 : K))
    have hupd : baseV = Function.update baseV p (baseV p) := (Function.update_eq_self p baseV).symm
    change tprod K baseV = _
    rw [hupd]
    have hbase_p : baseV p = ∑ up : Fin (L p),
        tprod K (s := fun a : { s : Fin (k + 1) // g s = p } => finSpace K dims_ext a.1) (fun a => mkP d0 up a) := by
      dsimp only [baseV, psi]
      rw [dif_pos rfl, dif_pos rfl, dif_pos (hsum_lt_p degs)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, finCongr_refl, Equiv.refl_apply]
      rw [Finset.sum_eq_single d0]
      · rw [Pi.single_eq_same, one_smul]
      · intro d _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hbase_p, MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun up _ => ?_
    congr 1; funext t
    by_cases ht : t = p
    · subst ht; rw [Function.update_self]; simp only [↓reduceDIte]; rfl
    · rw [Function.update_of_ne ht]; dsimp only [baseV, psi]
      rw [dif_neg ht, dif_neg ht]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_neg ht]
      congr 1; funext a; funext x
      simp only [Function.comp_apply, Pi.single_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
  rw [hLHS, hRHS]
  let eqDegs : (((j : { j : Fin k // j ≠ p }) → Fin (L j.1)) × Fin (L p)) ≃
      ((j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1)) :=
    { toFun := fun ⟨degs, up⟩ j =>
        let i : Fin k := ⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩
        have hji : j.1 = i.castSucc := Fin.ext rfl
        have hLi : Lext j.1 = L i := by rw [hji]; simp [Lext]
        if hip : i = p then finCongr (by rw [hLi, hip]) up
        else finCongr hLi.symm (degs ⟨i, hip⟩)
      invFun := fun degsExt =>
        (fun j => finCongr (by simp [Lext]) (degsExt ⟨j.1.castSucc, Fin.castSucc_ne_last j.1⟩),
         finCongr (by simp [Lext]) (degsExt ⟨p.castSucc, Fin.castSucc_ne_last p⟩))
      left_inv := fun ⟨degs, up⟩ => Prod.ext (funext fun j => Fin.ext (by
        have hne : (⟨j.1.castSucc.1, j.1.2⟩ : Fin k) ≠ p := fun h => j.2 (Fin.ext (by simpa using congrArg Fin.val h))
        dsimp only; rw [dif_neg hne]; simp))
        (Fin.ext (by
          have heq : (⟨p.castSucc.1, p.2⟩ : Fin k) = p := Fin.ext rfl
          dsimp only; rw [dif_pos heq]; simp))
      right_inv := fun degsExt => funext fun j => Fin.ext (by
        let i : Fin k := ⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩
        have hji : j.1 = i.castSucc := Fin.ext rfl
        have harg : ∀ x y : { j : Fin (k + 1) // j ≠ Fin.last k }, x = y → (degsExt x).1 = (degsExt y).1 := by
          rintro _ _ rfl; rfl
        dsimp only
        by_cases hip : i = p
        · rw [dif_pos hip]; simp only [finCongr_apply, Fin.val_cast]
          exact harg _ _ (Subtype.ext (hji.trans (congrArg Fin.castSucc hip)).symm)
        · rw [dif_neg hip]; simp only [finCongr_apply, Fin.val_cast]
          exact harg _ _ (Subtype.ext hji.symm)) }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqDegs]
  refine Finset.sum_congr rfl fun ⟨degs, up⟩ _ => ?_
  have harg_degs : ∀ x y : { j : Fin k // j ≠ p }, x = y → (degs x).1 = (degs y).1 := by rintro _ _ rfl; rfl
  congr 1; funext t; congr 1; funext a
  by_cases ht : t = p
  · subst t; rw [dif_pos rfl]; dsimp only [mkP]
    by_cases ha : a.1 = Fin.last k
    · rw [dif_pos ha, dif_pos ha]
      congr 1; apply Fin.ext; dsimp only [Fin.val_mk]
      have hsum_match : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (eqDegs (degs, up) j).1 =
          up.1 + ∑ j : { j : Fin k // j ≠ p }, (degs j).1 := by
        let jp : { j : Fin (k + 1) // j ≠ Fin.last k } := ⟨p.castSucc, Fin.castSucc_ne_last p⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jp)]
        congr 1
        · dsimp only [eqDegs, Equiv.coe_fn_mk, jp]
          have hp_eq : (⟨p.castSucc.1, p.2⟩ : Fin k) = p := Fin.ext rfl
          rw [dif_pos hp_eq]; rfl
        · refine Finset.sum_bij (fun j hj => ⟨⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2)
              (fun h => j.2 (Fin.ext h))⟩, fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext (by simpa [jp] using congrArg Fin.val h)))⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Subtype.ext (Fin.ext (congrArg (fun u : { j : Fin k // j ≠ p } => u.1.1) h)))
            (fun j _ => ⟨⟨j.1.castSucc, Fin.castSucc_ne_last j.1⟩,
              Finset.mem_erase.mpr ⟨fun h => j.2 (Fin.ext (by simpa [jp] using congrArg (fun u : { j : Fin (k + 1) // j ≠ Fin.last k } => u.1.1) h)), Finset.mem_univ _⟩,
              Subtype.ext (Fin.ext rfl)⟩)
            (fun j hj => by
              have hne : (⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩ : Fin k) ≠ p :=
                fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext (by simpa [jp] using congrArg Fin.val h)))
              dsimp only [eqDegs, Equiv.coe_fn_mk]; rw [dif_neg hne]; simp only [finCongr_apply, Fin.val_cast])
      rw [hsum_match, add_comm]
    · rw [dif_neg ha, dif_neg ha]
      congr 1; apply Fin.ext; dsimp only [Fin.val_mk, eqDegs, Equiv.coe_fn_mk]
      have hap : a.1 = p.castSucc := (hfib_p a).resolve_left ha
      have hp_eq : (⟨a.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ a.1.2) (fun h => ha (Fin.ext h))⟩ : Fin k) = p :=
        Fin.ext (by change a.1.1 = p.1; rw [hap]; rfl)
      rw [dif_pos hp_eq]; rfl
  · rw [dif_neg ht]
    have ha_cast : a.1 = t.castSucc := hfib_other t ht a
    have ha_ne : a.1 ≠ Fin.last k := by rw [ha_cast]; exact Fin.castSucc_ne_last t
    rw [dif_neg ha_ne]
    congr 1; apply Fin.ext; dsimp only [Fin.val_mk, eqDegs, Equiv.coe_fn_mk]
    have hi_eq : (⟨a.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ a.1.2) (fun h => ha_ne (Fin.ext h))⟩ : Fin k) = t :=
      Fin.ext (by change a.1.1 = t.1; rw [ha_cast]; rfl)
    have hne : (⟨a.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ a.1.2) (fun h => ha_ne (Fin.ext h))⟩ : Fin k) ≠ p := by
      intro h; exact ht (hi_eq.symm.trans h)
    rw [dif_neg hne]; simp only [finCongr_apply, Fin.val_cast]
    exact harg_degs _ _ (Subtype.ext hi_eq.symm)

private lemma eval_merge_origin_le (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (a : Fin k → ℝ) (r : Fin k) (L : Fin k → ℕ) (hL : ∀ i, 0 < L i) :
    let x : Fin (k + 1) → ctx.X.carrier := Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O
    let P_A := ctx.X.price (by omega : 1 < k + 1) x
    let P_k := ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))
    let rmap : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then r.castSucc else s
    let Lext : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) L 1
    P_A.eval (relabelObj ctx.F rmap (polyMulKObj ctx.F (Fin.last k) Lext)) ≤
      P_k.eval (polyMulKObj ctx.F r L) := by
  intro x P_A P_k rmap Lext
  have hLext_pos : ∀ j : Fin (k + 1), j ≠ Fin.last k → 0 < Lext j := fun j hj => by
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc]; exact hL _
  let T_ext := polyMulKObj ctx.F (Fin.last k) Lext
  have hT_ne : T_ext.t ≠ 0 := polyMulKObj_ne_zero (by omega) (Fin.last k) Lext hLext_pos
  have hx_eq : x ∘ rmap = (fun i => ctx.ray (idx i) (a i)) ∘ (Fin.lastCases r id) := by
    funext s; refine Fin.lastCases ?_ (fun i => ?_) s
    · simp only [Function.comp_apply, rmap, ↓reduceIte, x, Fin.snoc_castSucc, Fin.lastCases_last]
    · simp only [Function.comp_apply, rmap, Fin.castSucc_ne_last, ↓reduceIte, x, Fin.snoc_castSucc,
        Fin.lastCases_castSucc, id_eq]
  have heq1 : P_A.eval (relabelObj ctx.F rmap T_ext) =
      P_k.eval (relabelObj ctx.F (Fin.lastCases r id) T_ext) := by
    rw [← ctx.X.price_relabel (by omega) (by omega) rmap x T_ext hT_ne, hx_eq,
      ctx.X.price_relabel (by omega) (by omega) (Fin.lastCases r id) _ T_ext hT_ne]
  rw [heq1]
  have hrel_ne := relabelObj_polyMulKObj_ne_zero (K := ctx.F) (by omega : 2 ≤ k + 1)
    (Fin.lastCases r id) (Fin.last k) Lext hLext_pos
  have hres := relabel_merge_origin_polyMul_restrict (K := ctx.F) hk r L hL
  exact pb_eval_mono P_k hres hrel_ne

private lemma eval_origin_le_conv (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {p q : Fin k} (hpq : p ≠ q)
    (L : Fin k → ℕ) (hL : ∀ i, 0 < L i) :
    let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
    let P_k := ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))
    P_A.eval (polyMulKObj ctx.F (Fin.last k) (Fin.snoc (α := fun _ => ℕ) L 1)) ≤
      (a q / (a p + a q)) * P_k.eval (polyMulKObj ctx.F p L) +
      (a p / (a p + a q)) * P_k.eval (polyMulKObj ctx.F q L) := by
  intro P_A P_k
  let x : Fin (k + 1) → ctx.X.carrier := Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O
  let a_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then p.castSucc else s
  let b_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then q.castSucc else s
  let θ : ℝ := a p / (a p + a q)
  have hθ0 : 0 ≤ θ := div_nonneg (ha p).le (by linarith [ha p, ha q])
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith [ha p, ha q])]; linarith [ha q]
  have h1mθ : 1 - θ = a q / (a p + a q) := by
    dsimp only [θ]; field_simp [(by linarith [ha p, ha q] : a p + a q ≠ 0)]; ring
  let t_map : Fin (k + 1) → ℝ := fun s => if s = Fin.last k then θ else 0
  let v0 : Fin (k + 1) → Bool := fun _ => false
  let v1 : Fin (k + 1) → Bool := fun s => decide (s = Fin.last k)
  have hv_ne : v0 ≠ v1 := fun h => by have := congrFun h (Fin.last k); simp [v0, v1] at this
  let μ : (Fin (k + 1) → Bool) → ℝ := fun v => if v = v0 then 1 - θ else if v = v1 then θ else 0
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
  have hμ_sum : ∑ v : Fin (k + 1) → Bool, μ v = 1 := by
    rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by dsimp only [μ]; rw [if_neg h.1, if_neg h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    dsimp only [μ]; rw [if_pos rfl, if_neg hv_ne.symm, if_pos rfl]; ring
  have hμ_marg : ∀ s : Fin (k + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Bool => v s = true), μ v) = t_map s := by
    intro s; dsimp only [t_map]
    by_cases hs : s = Fin.last k
    · rw [if_pos hs, Finset.sum_eq_single v1]
      · dsimp only [μ]; rw [if_neg hv_ne.symm, if_pos rfl]
      · intro v hv hne
        have hvs : v s = true := (Finset.mem_filter.mp hv).2
        have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
        dsimp only [μ]; rw [if_neg hv0, if_neg hne]
      · intro h; exfalso; apply h; simp [v1, hs]
    · rw [if_neg hs]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvs : v s = true := (Finset.mem_filter.mp hv).2
      have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
      have hv1 : v ≠ v1 := fun h => by subst h; simp [v1, hs] at hvs
      dsimp only [μ]; rw [if_neg hv0, if_neg hv1]
  have hdist : ∀ s : Fin (k + 1),
      dist (x (a_map s)) (x s) = t_map s * dist (x (a_map s)) (x (b_map s)) ∧
      dist (x s) (x (b_map s)) = (1 - t_map s) * dist (x (a_map s)) (x (b_map s)) := by
    intro s; dsimp only [a_map, b_map, t_map]
    by_cases hs : s = Fin.last k
    · subst hs; simp only [↓reduceIte, x, Fin.snoc_last, Fin.snoc_castSucc]
      rw [dist_comm (ctx.ray (idx p) (a p)) ctx.O, ctx.hdistO _ _ (ha p).le,
        ctx.hdistO _ _ (ha q).le, ctx.hdist_ne _ _ _ _ (fun h => hpq (hidx h)) (ha p).le (ha q).le]
      have hden : a p + a q ≠ 0 := by linarith [ha p, ha q]
      constructor <;> (dsimp only [θ]; field_simp [hden]; try ring)
    · simp only [if_neg hs, dist_self, zero_mul, sub_zero, one_mul, and_self]
  let Lext : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) L 1
  let T_ext := polyMulKObj ctx.F (Fin.last k) Lext
  have hLext_pos : ∀ j : Fin (k + 1), j ≠ Fin.last k → 0 < Lext j := fun j hj => by
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc]; exact hL _
  have hT_ne : T_ext.t ≠ 0 := polyMulKObj_ne_zero (by omega) (Fin.last k) Lext hLext_pos
  have hC := ctx.hCoupled (by omega : 1 < k + 1) (by omega : 1 < k + 1) x a_map b_map id t_map
    (fun s => by dsimp only [t_map]; split_ifs; exact ⟨hθ0, hθ1⟩; exact ⟨le_refl 0, zero_le_one⟩)
    hdist μ hμ_nn hμ_sum hμ_marg T_ext hT_ne
  have hrel_id : P_A.eval (relabelObj ctx.F id T_ext) = P_A.eval T_ext := by
    have hiso := relabelObj_id_iso T_ext
    have hne : (relabelObj ctx.F id T_ext).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf; exact hT_ne hf.symm
    exact pb_eval_iso P_A hiso hne hT_ne
  have hsum_v : (∑ v : Fin (k + 1) → Bool, μ v * P_A.eval (relabelObj ctx.F (fun s => if v s then b_map s else a_map s) T_ext)) =
      (1 - θ) * P_A.eval (relabelObj ctx.F a_map T_ext) + θ * P_A.eval (relabelObj ctx.F b_map T_ext) := by
    rw [Finset.sum_eq_add v0 v1 hv_ne
      (fun v _ h => by dsimp only [μ]; rw [if_neg h.1, if_neg h.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    have h0 : (fun s => if v0 s then b_map s else a_map s) = a_map := funext fun _ => rfl
    have h1 : (fun s => if v1 s then b_map s else a_map s) = b_map := funext fun s => by
      dsimp only [v1, a_map, b_map]; by_cases hs : s = Fin.last k <;> simp [hs]
    dsimp only [μ]; rw [if_pos rfl, if_neg hv_ne.symm, if_pos rfl, h0, h1]
  rw [hrel_id, hsum_v] at hC
  have hp := eval_merge_origin_le ctx hk idx a p L hL
  have hq := eval_merge_origin_le ctx hk idx a q L hL
  rw [← h1mθ]
  exact hC.trans (add_le_add (mul_le_mul_of_nonneg_left hp (by linarith)) (mul_le_mul_of_nonneg_left hq hθ0))

private lemma polyProfile_origin_le_conv (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {p q : Fin k} (hpq : p ≠ q)
    (t : Fin (k + 1) → ℝ) (ht : ∀ j, 0 < t j) :
    let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
    let P_k := ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))
    polyProfile P_A (Fin.last k) t ≤
      (a q / (a p + a q)) * polyProfile P_k p (fun i => t i.castSucc) +
      (a p / (a p + a q)) * polyProfile P_k q (fun i => t i.castSucc) := by
  intro P_A P_k
  have hscale_eq : P_A.scale = P_k.scale :=
    scale_add_origin ctx (by omega : 1 < k) idx a (fun i => (ha i).le) p q (fun h => hpq (hidx h)) (ha p) (ha q)
  have hsum_w : a q / (a p + a q) + a p / (a p + a q) = 1 := by
    field_simp [(by linarith [ha p, ha q] : a p + a q ≠ 0)]; ring
  have hlimA := polyProfile_tendsto P_A (Fin.last k) (fun j _ => ht j)
  have hlimP := polyProfile_tendsto P_k p (fun j _ => ht j.castSucc)
  have hlimQ := polyProfile_tendsto P_k q (fun j _ => ht j.castSucc)
  have hlimRHS := (hlimP.const_mul (a q / (a p + a q))).add (hlimQ.const_mul (a p / (a p + a q)))
  refine le_of_tendsto_of_tendsto hlimA hlimRHS ?_
  filter_upwards [eventually_ge_atTop 1] with N _hN
  let L : Fin k → ℕ := fun i => max 1 ⌊(N : ℝ) * t i.castSucc⌋₊
  have hL : ∀ i, 0 < L i := fun i => by dsimp only [L]; omega
  let Lext : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) L 1
  have hLext_pos : ∀ j : Fin (k + 1), j ≠ Fin.last k → 0 < Lext j := fun j hj => by
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc]; exact hL _
  have hcongr_T : P_A.eval (polyMulKObj ctx.F (Fin.last k) (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) =
      P_A.eval (polyMulKObj ctx.F (Fin.last k) Lext) := by
    refine pb_eval_iso P_A (polyMulKObj_congr_iso (by omega) (Fin.last k) (fun _ _ => by omega) fun j hj => ?_)
      (polyMulKObj_ne_zero (by omega) (Fin.last k) _ fun _ _ => by omega)
      (polyMulKObj_ne_zero (by omega) (Fin.last k) Lext hLext_pos)
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc]
  have hconv := eval_origin_le_conv ctx hk idx hidx a ha hpq L hL
  dsimp only at hconv
  rw [hcongr_T, hscale_eq]
  have hsc_comb : (a q / (a p + a q)) * (P_k.scale * Real.log (N : ℝ)) +
      (a p / (a p + a q)) * (P_k.scale * Real.log (N : ℝ)) = P_k.scale * Real.log (N : ℝ) := by
    rw [← add_mul, hsum_w, one_mul]
  linarith

private lemma polyMul_rev_restrict_origin {K : Type} [Field K] {k : ℕ} (hk : 2 < k)
    (p : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ p → 0 < L j) :
    let Lp := ∑ j ∈ Finset.univ.erase p, L j
    MME.TensorObj.Restrict
      (relabelObj K Fin.castSucc (polyMulKObj K p L))
      (polyMulKObj K (Fin.last k) (Fin.snoc (Function.update L p Lp) 1)) := by
  intro Lp
  let L' : Fin k → ℕ := Function.update L p Lp
  let Lext : Fin (k + 1) → ℕ := Fin.snoc L' 1
  let dims_p : Fin k → ℕ := fun s => if s = p then Lp else L s
  let dims_ext : Fin (k + 1) → ℕ := fun s => if s = Fin.last k then ∑ j ∈ Finset.univ.erase (Fin.last k), Lext j else Lext s
  have hLp_pos : 0 < Lp := Finset.sum_pos (fun j hj => hL j (Finset.ne_of_mem_erase hj))
    (Finset.card_pos.mp (by simp; omega))
  have hsum_ext : ∑ j ∈ Finset.univ.erase (Fin.last k), Lext j = 2 * Lp := by
    have h1 : ∑ j ∈ Finset.univ.erase (Fin.last k), Lext j = ∑ j : Fin k, L' j := by
      refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
        (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin k)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun j hj => by
          have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
          have hj_eq : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
          have harg : ∀ j₁ j₂ : Fin (k + 1), j₁ = j₂ → Lext j₁ = Lext j₂ := by rintro _ _ rfl; rfl
          rw [harg j _ hj_eq]; dsimp only [Lext]; rw [Fin.snoc_castSucc])
    rw [h1, ← Finset.add_sum_erase Finset.univ L' (Finset.mem_univ p)]
    have hp_val : L' p = Lp := Function.update_self p Lp L
    have hrest : ∑ j ∈ Finset.univ.erase p, L' j = Lp :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) Lp L
    rw [hp_val, hrest]; omega
  have hdim_ext_last : dims_ext (Fin.last k) = 2 * Lp := by simp [dims_ext, hsum_ext]
  have hdim_ext_cast : ∀ i : Fin k, dims_ext i.castSucc = dims_p i := fun i => by
    dsimp only [dims_ext, dims_p, Lext, L']
    rw [if_neg (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi]
  have hsum_lt_p : ∀ degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1),
      (∑ j : { j : Fin k // j ≠ p }, (degs j).1) < Lp := by
    intro degs
    have hlt_s : ∑ j : { j : Fin k // j ≠ p }, (degs j).1 < ∑ j : { j : Fin k // j ≠ p }, L j.1 := by
      have hne : (Finset.univ : Finset { j : Fin k // j ≠ p }).Nonempty := by
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase p).card by simp; omega)
        exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ => (degs j).2
    have hsum_eq : ∑ j : { j : Fin k // j ≠ p }, L j.1 = Lp :=
      (Finset.sum_subtype (Finset.univ.erase p) (fun x => by simp) L).symm
    omega
  have hsum_lt_ext : ∀ degs : (j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1),
      (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1) < dims_ext (Fin.last k) := by
    intro degs
    have hlt_s : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degs j).1 <
        ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, Lext j.1 := by
      have hne : (Finset.univ : Finset { j : Fin (k + 1) // j ≠ Fin.last k }).Nonempty :=
        ⟨⟨(⟨0, by omega⟩ : Fin k).castSucc, Fin.castSucc_ne_last _⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ => (degs j).2
    have hsum_eq : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, Lext j.1 = dims_ext (Fin.last k) := by
      dsimp only [dims_ext]; rw [if_pos rfl]
      exact (Finset.sum_subtype (Finset.univ.erase (Fin.last k)) (fun x => by simp) Lext).symm
    omega
  let target : Fin (dims_ext (Fin.last k)) := ⟨Lp - 1, by rw [hdim_ext_last]; omega⟩
  let psi (s : Fin (k + 1)) : finSpace K dims_ext s →ₗ[K]
      PiTensorProduct K (fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1) :=
    if hs : s = Fin.last k then
      { toFun := fun w => w (finCongr (by rw [hs]) target) •
          tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1)
            (fun a => False.elim (Fin.castSucc_ne_last a.1 (a.2.trans hs)))
        map_add' := fun v w => by simp only [Pi.add_apply, add_smul]
        map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul] }
    else
      let i0 : Fin k := ⟨s.1, lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))⟩
      have hi0 : i0.castSucc = s := Fin.ext rfl
      have huniq : ∀ a : { j : Fin k // j.castSucc = s }, a.1 = i0 := fun a =>
        Fin.castSucc_injective k (a.2.trans hi0.symm)
      if hip : i0 = p then
        { toFun := fun w => ∑ v : Fin (dims_ext s), w v •
            tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1)
              (fun a => Pi.single (⟨Lp - 1 - v.1, by
                have ha : a.1 = p := (huniq a).trans hip
                rw [ha]; simp only [dims_p, ↓reduceIte]; omega⟩ : Fin (dims_p a.1)) (1 : K))
          map_add' := fun v w => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun d _ => by simp only [Pi.add_apply, add_smul]
          map_smul' := fun c v => by
            rw [Finset.smul_sum]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul] }
      else
        { toFun := fun w => tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1)
            (fun a => w ∘ finCongr (by rw [huniq a, ← hi0, hdim_ext_cast]))
          map_add' := fun v w => by
            let a0 : { j : Fin k // j.castSucc = s } := ⟨i0, hi0⟩
            have hfn : ∀ u : finSpace K dims_ext s,
                (fun a : { j : Fin k // j.castSucc = s } => u ∘ finCongr (by rw [huniq a, ← hi0, hdim_ext_cast])) =
                Function.update (fun a : { j : Fin k // j.castSucc = s } => (0 : finSpace K dims_p a.1)) a0
                  (u ∘ finCongr (by change dims_p i0 = dims_ext s; rw [← hi0, hdim_ext_cast])) := by
              intro u; funext a; have ha : a = a0 := Subtype.ext (huniq a); subst ha; simp
            rw [hfn (v + w), hfn v, hfn w]
            exact MultilinearMap.map_update_add (tprod K) _ a0 _ _
          map_smul' := fun c v => by
            let a0 : { j : Fin k // j.castSucc = s } := ⟨i0, hi0⟩
            have hfn : ∀ u : finSpace K dims_ext s,
                (fun a : { j : Fin k // j.castSucc = s } => u ∘ finCongr (by rw [huniq a, ← hi0, hdim_ext_cast])) =
                Function.update (fun a : { j : Fin k // j.castSucc = s } => (0 : finSpace K dims_p a.1)) a0
                  (u ∘ finCongr (by change dims_p i0 = dims_ext s; rw [← hi0, hdim_ext_cast])) := by
              intro u; funext a; have ha : a = a0 := Subtype.ext (huniq a); subst ha; simp
            rw [hfn (c • v), hfn v, RingHom.id_apply]
            exact MultilinearMap.map_update_smul (tprod K) _ a0 c _ }
  refine ⟨psi, ?_⟩
  change PiTensorProduct.map psi (polyMulKObj K (Fin.last k) Lext).t =
    PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (polyMulKObj K p L)) (polyMulKObj K p L).t
  have hLHS : PiTensorProduct.map psi (polyMulKObj K (Fin.last k) Lext).t =
      ∑ degsExt : (j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1),
        (if (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degsExt j).1) = Lp - 1 then (1 : K) else 0) •
          tprod K (fun s : Fin (k + 1) =>
            tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1) fun a =>
              if ha : a.1 = p then
                Pi.single (⟨Lp - 1 - (degsExt ⟨p.castSucc, Fin.castSucc_ne_last p⟩).1,
                  by rw [ha]; simp only [dims_p, ↓reduceIte]; omega⟩ : Fin (dims_p a.1)) (1 : K)
              else
                Pi.single (⟨(degsExt ⟨a.1.castSucc, Fin.castSucc_ne_last a.1⟩).1, by
                  have hlt := (degsExt ⟨a.1.castSucc, Fin.castSucc_ne_last a.1⟩).2
                  simpa [dims_p, Lext, L', ha] using hlt⟩ : Fin (dims_p a.1)) (1 : K)) := by
    show PiTensorProduct.map psi (∑ degsExt, tprod K (s := finSpace K dims_ext) _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun degsExt _ => ?_
    have harg_ext : ∀ x y : { j : Fin (k + 1) // j ≠ Fin.last k }, x = y → (degsExt x).1 = (degsExt y).1 := by
      rintro _ _ rfl; rfl
    rw [PiTensorProduct.map_tprod]
    let c : K := if (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degsExt j).1) = Lp - 1 then 1 else 0
    let baseV : ∀ s : Fin (k + 1), PiTensorProduct K (fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1) :=
      fun s => psi s (if hs : s = Fin.last k then
        if hlt : (∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degsExt j).1) < dims_ext s then
          Pi.single (⟨∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degsExt j).1, hlt⟩ : Fin (dims_ext s)) (1 : K)
        else 0
      else Pi.single (⟨(degsExt ⟨s, hs⟩).1, by dsimp only [dims_ext]; rw [if_neg hs]; exact (degsExt ⟨s, hs⟩).2⟩ : Fin (dims_ext s)) (1 : K))
    let wlast : PiTensorProduct K (fun a : { j : Fin k // j.castSucc = Fin.last k } => finSpace K dims_p a.1) :=
      tprod K (fun a => False.elim (Fin.castSucc_ne_last a.1 a.2))
    have hlast_eq : baseV (Fin.last k) = c • wlast := by
      dsimp only [baseV, psi, c, wlast]
      rw [dif_pos rfl, dif_pos rfl, dif_pos (hsum_lt_ext degsExt)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, finCongr_refl, Equiv.refl_apply, Pi.single_apply, Fin.ext_iff, target]
      congr 1; exact if_congr eq_comm rfl rfl
    have hupd : baseV = Function.update baseV (Fin.last k) (c • wlast) := by
      rw [← hlast_eq, Function.update_eq_self]
    change tprod K baseV = _
    rw [hupd, MultilinearMap.map_update_smul]
    congr 1; congr 1; funext s
    by_cases hs : s = Fin.last k
    · subst hs; rw [Function.update_self]; dsimp only [wlast]
      congr 1; funext a; exact False.elim (Fin.castSucc_ne_last a.1 a.2)
    · rw [Function.update_of_ne hs]; dsimp only [baseV, psi]
      rw [dif_neg hs, dif_neg hs]
      let i0 : Fin k := ⟨s.1, lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))⟩
      have hi0 : i0.castSucc = s := Fin.ext rfl
      by_cases hip : i0 = p
      · rw [dif_pos hip]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        let v0 : Fin (dims_ext s) := ⟨(degsExt ⟨s, hs⟩).1, by dsimp only [dims_ext]; rw [if_neg hs]; exact (degsExt ⟨s, hs⟩).2⟩
        rw [Finset.sum_eq_single v0]
        · rw [Pi.single_eq_same, one_smul]
          congr 1; funext a
          have hap : a.1 = p := (Fin.castSucc_injective k (a.2.trans hi0.symm)).trans hip
          have hs_p : s = p.castSucc := hi0.symm.trans (congrArg Fin.castSucc hip)
          rw [dif_pos hap]; congr 1; apply Fin.ext; dsimp only [v0, Fin.val_mk]
          rw [harg_ext ⟨s, hs⟩ ⟨p.castSucc, Fin.castSucc_ne_last p⟩ (Subtype.ext hs_p)]
        · intro v _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hip]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; funext a
        have ha_i0 : a.1 = i0 := Fin.castSucc_injective k (a.2.trans hi0.symm)
        have hne_p : a.1 ≠ p := by rw [ha_i0]; exact hip
        rw [dif_neg hne_p]
        funext x; simp only [Function.comp_apply, Pi.single_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
        rw [harg_ext ⟨s, hs⟩ ⟨a.1.castSucc, Fin.castSucc_ne_last a.1⟩ (Subtype.ext a.2.symm)]
  let Lrel := PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (polyMulKObj K p L))
  have hRHS : Lrel (polyMulKObj K p L).t =
      ∑ degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1),
        tprod K (fun s : Fin (k + 1) =>
          tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1) fun a =>
            if ha : a.1 = p then
              Pi.single (⟨∑ j : { j : Fin k // j ≠ p }, (degs j).1,
                by rw [ha]; simp only [dims_p, ↓reduceIte]; exact hsum_lt_p degs⟩ : Fin (dims_p a.1)) (1 : K)
            else
              Pi.single (⟨(degs ⟨a.1, ha⟩).1, by dsimp only [dims_p]; rw [if_neg ha]; exact (degs ⟨a.1, ha⟩).2⟩ : Fin (dims_p a.1)) (1 : K)) := by
    show Lrel (∑ degs, tprod K (s := (polyMulKObj K p L).V) _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun degs _ => ?_
    let w : ∀ j : Fin k, finSpace K dims_p j := fun j =>
      if hj : j = p then
        if hlt : (∑ u : { u : Fin k // u ≠ p }, (degs u).1) < dims_p j then
          Pi.single ⟨∑ u : { u : Fin k // u ≠ p }, (degs u).1, hlt⟩ (1 : K)
        else 0
      else Pi.single ⟨(degs ⟨j, hj⟩).1, by dsimp only [dims_p]; rw [if_neg hj]; exact (degs ⟨j, hj⟩).2⟩ (1 : K)
    have hlt : Lrel (tprod K w) = relabelMultilinear K Fin.castSucc (polyMulKObj K p L) w :=
      PiTensorProduct.lift.tprod w
    erw [hlt]
    change tprod K (fun s : Fin (k + 1) => tprod K (s := fun a : { j : Fin k // j.castSucc = s } => finSpace K dims_p a.1) fun a => w a.1) = _
    congr 1; funext s; congr 1; funext a; dsimp only [w]
    by_cases ha : a.1 = p
    · rw [dif_pos ha, dif_pos ha, dif_pos (by rw [ha]; simp only [dims_p, ↓reduceIte]; exact hsum_lt_p degs)]
    · rw [dif_neg ha, dif_neg ha]
  rw [hLHS, hRHS]
  symm
  let toExt (degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1)) :
      (j : { j : Fin (k + 1) // j ≠ Fin.last k }) → Fin (Lext j.1) := fun j =>
    let i : Fin k := ⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩
    have hji : j.1 = i.castSucc := Fin.ext rfl
    if hip : i = p then
      ⟨Lp - 1 - ∑ u : { u : Fin k // u ≠ p }, (degs u).1, by
        rw [hji, hip]; simp only [Lext, Fin.snoc_castSucc, L', Function.update_self]; omega⟩
    else
      ⟨(degs ⟨i, hip⟩).1, by
        rw [hji]; simp only [Lext, Fin.snoc_castSucc, L', Function.update_of_ne hip]; exact (degs ⟨i, hip⟩).2⟩
  have hsum_toExt : ∀ degs, ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (toExt degs j).1 = Lp - 1 := by
    intro degs
    let jp : { j : Fin (k + 1) // j ≠ Fin.last k } := ⟨p.castSucc, Fin.castSucc_ne_last p⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jp)]
    have hp_term : (toExt degs jp).1 = Lp - 1 - ∑ u : { u : Fin k // u ≠ p }, (degs u).1 := by
      dsimp only [toExt, jp]
      have hp_eq : (⟨p.castSucc.1, p.2⟩ : Fin k) = p := Fin.ext rfl
      rw [dif_pos hp_eq]
    have hrest : ∑ j ∈ Finset.univ.erase jp, (toExt degs j).1 = ∑ u : { u : Fin k // u ≠ p }, (degs u).1 := by
      refine Finset.sum_bij (fun j hj => ⟨⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩,
          fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext (by simpa [jp] using congrArg Fin.val h)))⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (Fin.ext (congrArg (fun u : { u : Fin k // u ≠ p } => u.1.1) h)))
        (fun u _ => ⟨⟨u.1.castSucc, Fin.castSucc_ne_last u.1⟩,
          Finset.mem_erase.mpr ⟨fun h => u.2 (Fin.ext (by simpa [jp] using congrArg (fun x : { j : Fin (k + 1) // j ≠ Fin.last k } => x.1.1) h)), Finset.mem_univ _⟩,
          Subtype.ext (Fin.ext rfl)⟩)
        (fun j hj => by
          have hne : (⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩ : Fin k) ≠ p :=
            fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext (by simpa [jp] using congrArg Fin.val h)))
          dsimp only [toExt]; rw [dif_neg hne])
    rw [hp_term, hrest]
    have hlt := hsum_lt_p degs; omega
  refine Finset.sum_bij_ne_zero (fun degs _ _ => toExt degs) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro d₁ _ _ d₂ _ _ heq
    funext u; apply Fin.ext
    have h := congrArg (fun f => (f ⟨u.1.castSucc, Fin.castSucc_ne_last u.1⟩).1) heq
    dsimp only [toExt] at h
    have hne : (⟨u.1.castSucc.1, u.1.2⟩ : Fin k) ≠ p := fun h' => u.2 (Fin.ext (by simpa using congrArg Fin.val h'))
    rw [dif_neg hne, dif_neg hne] at h
    have harg_d : ∀ (d : (j : { j : Fin k // j ≠ p }) → Fin (L j.1)) (x y : { j : Fin k // j ≠ p }),
        x = y → (d x).1 = (d y).1 := by rintro d _ _ rfl; rfl
    have hsub : (⟨⟨u.1.castSucc.1, u.1.2⟩, hne⟩ : { j : Fin k // j ≠ p }) = u := Subtype.ext (Fin.ext rfl)
    rw [harg_d d₁ _ _ hsub, harg_d d₂ _ _ hsub] at h; exact h
  · intro degsExt _ hnz
    have harg_ext : ∀ x y : { j : Fin (k + 1) // j ≠ Fin.last k }, x = y → (degsExt x).1 = (degsExt y).1 := by
      rintro _ _ rfl; rfl
    have hcond : ∑ j : { j : Fin (k + 1) // j ≠ Fin.last k }, (degsExt j).1 = Lp - 1 := by
      by_contra h; exact hnz (by rw [if_neg h, zero_smul])
    let degs : (j : { j : Fin k // j ≠ p }) → Fin (L j.1) := fun j =>
      ⟨(degsExt ⟨j.1.castSucc, Fin.castSucc_ne_last j.1⟩).1, by
        have hlt := (degsExt ⟨j.1.castSucc, Fin.castSucc_ne_last j.1⟩).2
        simpa [Lext, L', j.2] using hlt⟩
    have hto : toExt degs = degsExt := by
      funext j; apply Fin.ext
      let i : Fin k := ⟨j.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.1.2) (fun h => j.2 (Fin.ext h))⟩
      have hji : j.1 = i.castSucc := Fin.ext rfl
      dsimp only [toExt]
      by_cases hip : i = p
      · rw [dif_pos hip]
        let jp : { j : Fin (k + 1) // j ≠ Fin.last k } := ⟨p.castSucc, Fin.castSucc_ne_last p⟩
        have hj_eq : j = jp := Subtype.ext (hji.trans (congrArg Fin.castSucc hip))
        rw [harg_ext j jp hj_eq]
        have hsum_er : ∑ u : { u : Fin k // u ≠ p }, (degs u).1 = ∑ x ∈ Finset.univ.erase jp, (degsExt x).1 := by
          refine Finset.sum_bij (fun u _ => ⟨u.1.castSucc, Fin.castSucc_ne_last u.1⟩)
            (fun u _ => Finset.mem_erase.mpr ⟨fun h => u.2 (Fin.ext (by simpa [jp] using congrArg (fun x : { j : Fin (k + 1) // j ≠ Fin.last k } => x.1.1) h)), Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext (Fin.ext (by simpa using congrArg (fun x : { j : Fin (k + 1) // j ≠ Fin.last k } => x.1.1) h)))
            (fun x hx => ⟨⟨⟨x.1.1, lt_of_le_of_ne (Nat.le_of_lt_succ x.1.2) (fun h => x.2 (Fin.ext h))⟩,
                fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext (Fin.ext (by simpa [jp] using congrArg Fin.val h)))⟩,
              Finset.mem_univ _, Subtype.ext (Fin.ext rfl)⟩)
            (fun u _ => rfl)
        have htot := Finset.add_sum_erase Finset.univ (fun x => (degsExt x).1) (Finset.mem_univ jp)
        rw [hcond] at htot; dsimp only [Fin.val_mk]; rw [hsum_er]; omega
      · rw [dif_neg hip]; dsimp only [degs]
        exact harg_ext ⟨i.castSucc, Fin.castSucc_ne_last i⟩ j (Subtype.ext hji.symm)
    refine ⟨degs, Finset.mem_univ _, ?_, hto⟩
    intro h0; apply hnz
    rw [if_pos hcond, one_smul, ← hto]
    rw [← h0]; congr 1; funext s; congr 1; funext a
    have harg_degs : ∀ x y : { j : Fin k // j ≠ p }, x = y → (degs x).1 = (degs y).1 := by rintro _ _ rfl; rfl
    by_cases ha : a.1 = p
    · rw [dif_pos ha, dif_pos ha]
      congr 1; apply Fin.ext; dsimp only [toExt, Fin.val_mk]
      have hp_eq : (⟨p.castSucc.1, p.2⟩ : Fin k) = p := Fin.ext rfl
      rw [dif_pos hp_eq]; dsimp only [Fin.val_mk]
      have hlt := hsum_lt_p degs; omega
    · rw [dif_neg ha, dif_neg ha]
      congr 1; apply Fin.ext; dsimp only [toExt, Fin.val_mk]
      have hne : (⟨a.1.castSucc.1, a.1.2⟩ : Fin k) ≠ p := fun h => ha (Fin.ext (by simpa using congrArg Fin.val h))
      rw [dif_neg hne]
      exact harg_degs _ _ (Subtype.ext (Fin.ext rfl))
  · intro degs _ _
    rw [if_pos (hsum_toExt degs), one_smul]
    congr 1; funext s; congr 1; funext a
    have harg_degs : ∀ x y : { j : Fin k // j ≠ p }, x = y → (degs x).1 = (degs y).1 := by rintro _ _ rfl; rfl
    by_cases ha : a.1 = p
    · rw [dif_pos ha, dif_pos ha]
      congr 1; apply Fin.ext; dsimp only [toExt, Fin.val_mk]
      have hp_eq : (⟨p.castSucc.1, p.2⟩ : Fin k) = p := Fin.ext rfl
      rw [dif_pos hp_eq]; dsimp only [Fin.val_mk]
      have hlt := hsum_lt_p degs; omega
    · rw [dif_neg ha, dif_neg ha]
      congr 1; apply Fin.ext; dsimp only [toExt, Fin.val_mk]
      have hne : (⟨a.1.castSucc.1, a.1.2⟩ : Fin k) ≠ p := fun h => ha (Fin.ext (by simpa using congrArg Fin.val h))
      rw [dif_neg hne]
      exact harg_degs _ _ (Subtype.ext (Fin.ext rfl))

private lemma P_prof_le_polyProfile_origin (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (p : Fin k)
    (t : Fin k → ℝ) (ht : ∀ j, 0 < t j) :
    let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
    let P_k := ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))
    let t_ext : Fin (k + 1) → ℝ := Fin.snoc (Function.update t p (∑ j ∈ Finset.univ.erase p, t j)) 1
    polyProfile P_k p t ≤ polyProfile P_A (Fin.last k) t_ext := by
  intro P_A P_k t_ext
  have hsum_t_pos : 0 < ∑ j ∈ Finset.univ.erase p, t j :=
    Finset.sum_pos (fun j _ => ht j) (Finset.card_pos.mp (by simp; omega))
  have ht_ext : ∀ s : Fin (k + 1), 0 < t_ext s := fun s =>
    Fin.lastCases (by simp only [t_ext, Fin.snoc_last]; exact zero_lt_one) (fun i => by
      simp only [t_ext, Fin.snoc_castSucc]
      by_cases hi : i = p
      · subst hi; rw [Function.update_self]; exact hsum_t_pos
      · rw [Function.update_of_ne hi]; exact ht i) s
  have hscale_eq : P_A.scale = P_k.scale :=
    scale_add_origin ctx (by omega : 1 < k) idx a (fun i => (ha i).le) ⟨0, by omega⟩ ⟨1, by omega⟩
      (fun h => by have := hidx h; simp at this) (ha _) (ha _)
  have hlim_k := polyProfile_tendsto P_k p (fun j _ => ht j)
  have hlim_A := polyProfile_tendsto P_A (Fin.last k) (fun s _ => ht_ext s)
  -- Pick `M` so that for all `N ≥ M` and `j ≠ p`, `1 ≤ ⌊N * t j⌋₊`.
  let M : ℕ := max 1 ((Finset.univ.erase p).sup fun j => ⌈(t j)⁻¹⌉₊)
  refine le_of_tendsto_of_tendsto hlim_k hlim_A ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  have hNfloor : ∀ j : Fin k, j ≠ p → 1 ≤ ⌊(N : ℝ) * t j⌋₊ := fun j hj => by
    have hjM : ⌈(t j)⁻¹⌉₊ ≤ M := le_trans (Finset.le_sup (f := fun j => ⌈(t j)⁻¹⌉₊)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) (le_max_right 1 _)
    have h1 : (t j)⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hjM.trans hN)
    have h2 : (1 : ℝ) ≤ (N : ℝ) * t j := by
      have := mul_le_mul_of_nonneg_right h1 (ht j).le
      rwa [inv_mul_cancel₀ (ht j).ne'] at this
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.floor_pos.mpr h2))
  let L : Fin k → ℕ := fun j => max 1 ⌊(N : ℝ) * t j⌋₊
  have hL_eq : ∀ j : Fin k, j ≠ p → L j = ⌊(N : ℝ) * t j⌋₊ := fun j hj => max_eq_right (hNfloor j hj)
  have hL_pos : ∀ j : Fin k, j ≠ p → 0 < L j := fun j _ => by dsimp only [L]; omega
  let Lp := ∑ j ∈ Finset.univ.erase p, L j
  have hLp_le : Lp ≤ max 1 ⌊(N : ℝ) * ∑ j ∈ Finset.univ.erase p, t j⌋₊ := by
    refine le_trans ?_ (le_max_right 1 _)
    refine Nat.le_floor ?_
    dsimp only [Lp]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hL_eq j (Finset.ne_of_mem_erase hj)]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (ht j).le)
  have hrel_eval : P_k.eval (polyMulKObj ctx.F p L) =
      P_A.eval (relabelObj ctx.F Fin.castSucc (polyMulKObj ctx.F p L)) := by
    have hx_comp : (fun i => ctx.ray (idx i) (a i)) =
        (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O) ∘ Fin.castSucc := by funext i; simp
    change (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).eval _ = _
    rw [hx_comp]
    exact ctx.X.price_relabel (by omega) (by omega) Fin.castSucc _ _ (polyMulKObj_ne_zero (by omega) p L hL_pos)
  have hrel_ne : (relabelObj ctx.F Fin.castSucc (polyMulKObj ctx.F p L)).t ≠ 0 :=
    relabelObj_polyMulKObj_ne_zero (by omega) Fin.castSucc p L hL_pos
  have hmono_L : ∀ s : Fin (k + 1), s ≠ Fin.last k →
      Fin.snoc (α := fun _ => ℕ) (Function.update L p Lp) 1 s ≤ max 1 ⌊(N : ℝ) * t_ext s⌋₊ := fun s hs => by
    have hlt : s.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))
    have hs_eq : s = (⟨s.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hs_eq, Fin.snoc_castSucc]; dsimp only [t_ext]; rw [Fin.snoc_castSucc]
    by_cases hp : (⟨s.1, hlt⟩ : Fin k) = p
    · rw [hp, Function.update_self, Function.update_self]; exact hLp_le
    · rw [Function.update_of_ne hp, Function.update_of_ne hp]
  have h1 := pb_eval_mono P_A (polyMul_rev_restrict_origin (K := ctx.F) hk p L hL_pos) hrel_ne
  have hLext_pos : ∀ s : Fin (k + 1), s ≠ Fin.last k → 0 < Fin.snoc (α := fun _ => ℕ) (Function.update L p Lp) 1 s := fun s hs => by
    have hlt : s.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))
    have hs_eq : s = (⟨s.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hs_eq, Fin.snoc_castSucc]
    by_cases hp : (⟨s.1, hlt⟩ : Fin k) = p
    · rw [hp, Function.update_self]
      exact Finset.sum_pos (fun j hj => hL_pos j (Finset.ne_of_mem_erase hj)) (Finset.card_pos.mp (by simp; omega))
    · rw [Function.update_of_ne hp]; exact hL_pos _ hp
  have h2 := pb_eval_mono P_A (polyMulKObj_mono (by omega) (Fin.last k) hLext_pos hmono_L)
    (polyMulKObj_ne_zero (by omega) (Fin.last k) _ hLext_pos)
  rw [hscale_eq, hrel_eval]
  linarith

/-! ### Upper and lower bounds for `GStar a (s^{(S)})` and exact limit `Λ_S(a)` -/

private lemma GStar_upper_bound_pair (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {p q : Fin k} (hpq : p ≠ q)
    (H : ScalePrice ctx.F k (by omega))
    (hH_eq : ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i)) = some H)
    (P_prof : Fin k → (Fin k → ℝ) → ℝ)
    (c_asymp β : Fin k → Fin k → (Fin k → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hc_sym : ∀ t : Fin k → ℝ, (∀ j, 0 < t j) → c_asymp p q t = c_asymp q p t)
    (hU_p : ∀ t : Fin k → ℝ, (∀ j, 0 < t j) →
      0 ≤ β q p t ∧ β q p t + β p q t ≤ 1 ∧
      P_prof p t ≤ c_asymp q p t + Price.dist (some H) q p *
        Real.log (t q + β q p t * ∑ j ∈ (Finset.univ.erase q).erase p, t j))
    (hU_q : ∀ t : Fin k → ℝ, (∀ j, 0 < t j) →
      0 ≤ β p q t ∧ β p q t + β q p t ≤ 1 ∧
      P_prof q t ≤ c_asymp p q t + Price.dist (some H) p q *
        Real.log (t p + β p q t * ∑ j ∈ (Finset.univ.erase p).erase q, t j))
    {ε' : ℝ} (hε' : 0 < ε') (C : ℝ)
    (hC : ∀ t : Fin k → ℝ, (∀ j, 0 < t j) →
      c_asymp p q t - ∑ j ∈ (Finset.univ.erase p).erase q, (a j - (a p + a q) * ε') * t j ≤ C) :
    let sS : Fin k → ℝ := fun j => if j = p ∨ j = q then ε' else 1
    GStar ctx hk idx a sS ≤ (H.scale - (a p + a q)) - ((k : ℝ) - 2) ^ 2 * Hk a * Real.log (((k : ℝ) - 2) + 2 * ε') + C := by
  intro sS
  let S := (Finset.univ.erase p).erase q
  let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
  have hP_prof_eq : ∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
      polyProfile (some H) ℓ t = P_prof ℓ t := fun ℓ t ht =>
    tendsto_nhds_unique (polyProfile_tendsto (some H) ℓ fun j _ => ht j) (hPlim ℓ t ht)
  have hd_pq : Price.dist (some H) p q = a p + a q := by
    rw [← hH_eq, ctx.X.price_edge]
    exact ctx.hdist_ne _ _ _ _ (fun h => hpq (hidx h)) (ha p).le (ha q).le
  have hd_qp : Price.dist (some H) q p = a p + a q := by
    rw [← hH_eq, ctx.X.price_edge]
    rw [ctx.hdist_ne _ _ _ _ (fun h => hpq.symm (hidx h)) (ha q).le (ha p).le]; ring
  have hscale_eq : P_A.scale = H.scale := by
    have h := scale_add_origin ctx (by omega : 1 < k) idx a (fun i => (ha i).le) p q
      (fun h => hpq (hidx h)) (ha p) (ha q)
    change P_A.scale = _ at h; rw [h, hH_eq]; rfl
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have hS_card : (S.card : ℝ) = (k : ℝ) - 2 := by
    have hc : S.card = k - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc, Nat.cast_sub (by omega)]; norm_num
  have hsum_sS : ∑ i : Fin k, sS i = ((k : ℝ) - 2) + 2 * ε' := by
    rw [← Finset.add_sum_erase Finset.univ sS (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) sS hq_mem]
    have hpv : sS p = ε' := by simp [sS]
    have hqv : sS q = ε' := by simp [sS]
    have hrest : ∑ j ∈ S, sS j = (S.card : ℝ) := by
      have h1 : ∑ j ∈ S, sS j = ∑ _j ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
          have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [sS, hne1, hne2]
      rw [h1]; simp
    rw [hpv, hqv]; change ε' + (ε' + ∑ j ∈ S, sS j) = _; rw [hrest, hS_card]; ring
  have hsum_alog : ∑ i : Fin k, a i * Real.log (sS i) = (a p + a q) * Real.log ε' := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => a i * Real.log (sS i)) (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun i => a i * Real.log (sS i)) hq_mem]
    have hpv : sS p = ε' := by simp [sS]
    have hqv : sS q = ε' := by simp [sS]
    have hrest : ∑ j ∈ S, a j * Real.log (sS j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
      have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [sS, hne1, hne2]
    rw [hpv, hqv]; change a p * Real.log ε' + (a q * Real.log ε' + ∑ j ∈ S, a j * Real.log (sS j)) = _
    rw [hrest]; ring
  have hQ_le : QStar ctx hk idx a (fun i => a i * sS i) ≤ (H.scale - (a p + a q)) - (a p + a q) * Real.log ε' + C := by
    unfold QStar
    refine qProfile_le (by omega) P_A (fun i => a i * sS i) _ fun tExt htExt => ?_
    let t : Fin k → ℝ := fun i => tExt i.castSucc
    have ht : ∀ i, 0 < t i := fun i => htExt i.castSucc
    have hconv := polyProfile_origin_le_conv ctx hk idx hidx a ha hpq tExt htExt
    dsimp only at hconv
    rw [hH_eq, hP_prof_eq p t ht, hP_prof_eq q t ht] at hconv
    have ⟨hβqp0, hβsum, hUp⟩ := hU_p t ht
    have ⟨hβpq0, _, hUq⟩ := hU_q t ht
    have hβqp1 : β q p t ≤ 1 := by linarith
    have hβpq1 : β p q t ≤ 1 := by linarith
    have hS_comm : (Finset.univ.erase q).erase p = S := Finset.erase_right_comm
    rw [hS_comm, hd_qp, ← hc_sym t ht] at hUp
    rw [hd_pq] at hUq
    let T_S : ℝ := ∑ j ∈ S, t j
    have hTS_nn : 0 ≤ T_S := Finset.sum_nonneg fun j _ => (ht j).le
    have hlog_q : Real.log (t q + β q p t * T_S) ≤ Real.log (ε' * t q + ε' * T_S) - Real.log ε' := by
      have h1 : t q + β q p t * T_S ≤ t q + T_S := by nlinarith
      have h2 : Real.log (t q + β q p t * T_S) ≤ Real.log (t q + T_S) :=
        Real.log_le_log (by nlinarith [ht q]) h1
      have h3 : Real.log (ε' * t q + ε' * T_S) = Real.log ε' + Real.log (t q + T_S) := by
        rw [← mul_add, Real.log_mul hε'.ne' (by linarith [ht q])]
      linarith
    have hlog_p : Real.log (t p + β p q t * T_S) ≤ Real.log (ε' * t p + ε' * T_S) - Real.log ε' := by
      have h1 : t p + β p q t * T_S ≤ t p + T_S := by nlinarith
      have h2 : Real.log (t p + β p q t * T_S) ≤ Real.log (t p + T_S) :=
        Real.log_le_log (by nlinarith [ht p]) h1
      have h3 : Real.log (ε' * t p + ε' * T_S) = Real.log ε' + Real.log (t p + T_S) := by
        rw [← mul_add, Real.log_mul hε'.ne' (by linarith [ht p])]
      linarith
    have hlog_lin_p : Real.log (ε' * t p + ε' * T_S) - ε' * t p ≤ -1 + ε' * T_S := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < ε' * t p + ε' * T_S by nlinarith [ht p])]
    have hlog_lin_q : Real.log (ε' * t q + ε' * T_S) - ε' * t q ≤ -1 + ε' * T_S := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < ε' * t q + ε' * T_S by nlinarith [ht q])]
    have hden : (0 : ℝ) < a p + a q := by linarith [ha p, ha q]
    have hcomb1 : (a q / (a p + a q)) * P_prof p t + (a p / (a p + a q)) * P_prof q t ≤
        c_asymp p q t + a q * (Real.log (ε' * t q + ε' * T_S) - Real.log ε') +
        a p * (Real.log (ε' * t p + ε' * T_S) - Real.log ε') := by
      have h1 := mul_le_mul_of_nonneg_left hUp (div_pos (ha q) hden).le
      have h2 := mul_le_mul_of_nonneg_left hUq (div_pos (ha p) hden).le
      have h3 : (a q / (a p + a q)) * (a p + a q) = a q := div_mul_cancel₀ _ hden.ne'
      have h4 : (a p / (a p + a q)) * (a p + a q) = a p := div_mul_cancel₀ _ hden.ne'
      have h5 : (a q / (a p + a q)) * c_asymp p q t + (a p / (a p + a q)) * c_asymp p q t = c_asymp p q t := by
        field_simp [hden.ne']; ring
      have h6 := mul_le_mul_of_nonneg_left hlog_q (ha q).le
      have h7 := mul_le_mul_of_nonneg_left hlog_p (ha p).le
      dsimp only [T_S] at h6 h7
      have hS_def : (Finset.univ.erase p).erase q = S := rfl
      rw [hS_def] at h2
      rw [mul_add, ← mul_assoc, h3] at h1
      rw [mul_add, ← mul_assoc, h4] at h2
      linarith
    have hlin_split : ∑ i : Fin k, (a i * sS i) * t i =
        a p * (ε' * t p) + a q * (ε' * t q) + ∑ j ∈ S, a j * t j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => (a i * sS i) * t i) (Finset.mem_univ p),
        ← Finset.add_sum_erase (Finset.univ.erase p) (fun i => (a i * sS i) * t i) hq_mem]
      have hpv : sS p = ε' := by simp [sS]
      have hqv : sS q = ε' := by simp [sS]
      have hrest : ∑ j ∈ S, (a j * sS j) * t j = ∑ j ∈ S, a j * t j :=
        Finset.sum_congr rfl fun j hj => by
          have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
          have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [sS, hne1, hne2]
      rw [hpv, hqv]; change (a p * ε') * t p + ((a q * ε') * t q + ∑ j ∈ S, (a j * sS j) * t j) = _
      rw [hrest]; ring
    have hC_t := hC t ht
    have hS_rew : ∑ j ∈ S, (a j - (a p + a q) * ε') * t j = (∑ j ∈ S, a j * t j) - (a p + a q) * (ε' * T_S) := by
      dsimp only [T_S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hS_rew] at hC_t
    have hmp := mul_le_mul_of_nonneg_left hlog_lin_p (ha p).le
    have hmq := mul_le_mul_of_nonneg_left hlog_lin_q (ha q).le
    change P_A.scale + polyProfile P_A (Fin.last k) tExt - ∑ i : Fin k, (a i * sS i) * t i ≤ _
    rw [hscale_eq, hlin_split]
    linarith
  unfold GStar
  rw [hsum_sS, hsum_alog]
  linarith

private lemma GStar_lower_bound_pair (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {p q : Fin k} (hpq : p ≠ q)
    (H : ScalePrice ctx.F k (by omega))
    (hH_eq : ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i)) = some H)
    (P_prof : Fin k → (Fin k → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (tstar : Fin k → ℝ) (htstar : ∀ i, 0 < tstar i) {ε' : ℝ} (hε' : 0 < ε') :
    let S := (Finset.univ.erase p).erase q
    let sS : Fin k → ℝ := fun j => if j = p ∨ j = q then ε' else 1
    (P_prof p (Function.update tstar q (1 / ε')) - Price.dist (some H) q p * Real.log (1 / ε')) +
      (H.scale - (a p + a q)) - (∑ j ∈ S, a j * tstar j) - a p * ε' * (∑ j ∈ S, tstar j) -
      ((k : ℝ) - 2) ^ 2 * Hk a * Real.log (((k : ℝ) - 2) + 2 * ε') ≤
      GStar ctx hk idx a sS := by
  intro S sS
  let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
  have hP_prof_eq : ∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
      polyProfile (some H) ℓ t = P_prof ℓ t := fun ℓ t ht =>
    tendsto_nhds_unique (polyProfile_tendsto (some H) ℓ fun j _ => ht j) (hPlim ℓ t ht)
  have hscale_eq : P_A.scale = H.scale := by
    have h := scale_add_origin ctx (by omega : 1 < k) idx a (fun i => (ha i).le) p q
      (fun h => hpq (hidx h)) (ha p) (ha q)
    change P_A.scale = _ at h; rw [h, hH_eq]; rfl
  have hD_A : 0 < P_A.scale := by rw [hscale_eq]; exact H.scale_pos
  have hd_qp : Price.dist (some H) q p = a p + a q := by
    rw [← hH_eq, ctx.X.price_edge]
    rw [ctx.hdist_ne _ _ _ _ (fun h => hpq.symm (hidx h)) (ha q).le (ha p).le]; ring
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have hS_card : (S.card : ℝ) = (k : ℝ) - 2 := by
    have hc : S.card = k - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc, Nat.cast_sub (by omega)]; norm_num
  have hsum_sS : ∑ i : Fin k, sS i = ((k : ℝ) - 2) + 2 * ε' := by
    rw [← Finset.add_sum_erase Finset.univ sS (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) sS hq_mem]
    have hpv : sS p = ε' := by simp [sS]
    have hqv : sS q = ε' := by simp [sS]
    have hrest : ∑ j ∈ S, sS j = (S.card : ℝ) := by
      have h1 : ∑ j ∈ S, sS j = ∑ _j ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
          have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [sS, hne1, hne2]
      rw [h1]; simp
    rw [hpv, hqv]; change ε' + (ε' + ∑ j ∈ S, sS j) = _; rw [hrest, hS_card]; ring
  have hsum_alog : ∑ i : Fin k, a i * Real.log (sS i) = -(Price.dist (some H) q p * Real.log (1 / ε')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => a i * Real.log (sS i)) (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun i => a i * Real.log (sS i)) hq_mem]
    have hpv : sS p = ε' := by simp [sS]
    have hqv : sS q = ε' := by simp [sS]
    have hrest : ∑ j ∈ S, a j * Real.log (sS j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
      have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [sS, hne1, hne2]
    rw [hpv, hqv]; change a p * Real.log ε' + (a q * Real.log ε' + ∑ j ∈ S, a j * Real.log (sS j)) = _
    rw [hrest, hd_qp, one_div, Real.log_inv]; ring
  let t : Fin k → ℝ := Function.update tstar q (1 / ε')
  have ht : ∀ i, 0 < t i := fun i => by
    dsimp only [t]; by_cases hi : i = q
    · subst hi; simp [hε']
    · rw [Function.update_of_ne hi]; exact htstar i
  let t_ext : Fin (k + 1) → ℝ := Fin.snoc (Function.update t p (∑ j ∈ Finset.univ.erase p, t j)) 1
  have hsum_t_pos : 0 < ∑ j ∈ Finset.univ.erase p, t j :=
    Finset.sum_pos (fun j _ => ht j) (Finset.card_pos.mp (by simp; omega))
  have ht_ext : ∀ s : Fin (k + 1), 0 < t_ext s := fun s =>
    Fin.lastCases (by simp only [t_ext, Fin.snoc_last]; exact zero_lt_one) (fun i => by
      simp only [t_ext, Fin.snoc_castSucc]
      by_cases hi : i = p
      · subst hi; rw [Function.update_self]; exact hsum_t_pos
      · rw [Function.update_of_ne hi]; exact ht i) s
  have hprof_le := P_prof_le_polyProfile_origin ctx hk idx hidx a ha p t ht
  dsimp only at hprof_le
  rw [hH_eq, hP_prof_eq p t ht] at hprof_le
  have hQ_ge := le_qProfile (by omega : 0 < k) P_A hD_A (ℓ := fun i => a i * sS i)
    (fun i => mul_pos (ha i) (by dsimp only [sS]; split_ifs <;> positivity)) t_ext ht_ext
  have hsum_er_t : ∑ j ∈ Finset.univ.erase p, t j = 1 / ε' + ∑ j ∈ S, tstar j := by
    rw [← Finset.add_sum_erase (Finset.univ.erase p) t hq_mem]
    have hqt : t q = 1 / ε' := Function.update_self q (1 / ε') tstar
    have hrest : ∑ j ∈ S, t j = ∑ j ∈ S, tstar j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 (1 / ε') tstar
    rw [hqt]; exact congrArg (1 / ε' + ·) hrest
  have hlin : ∑ i : Fin k, (a i * sS i) * t_ext i.castSucc =
      (a p + a q) + a p * ε' * (∑ j ∈ S, tstar j) + ∑ j ∈ S, a j * tstar j := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (a i * sS i) * t_ext i.castSucc) (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun i => (a i * sS i) * t_ext i.castSucc) hq_mem]
    have hp_val : (a p * sS p) * t_ext p.castSucc = a p + a p * ε' * (∑ j ∈ S, tstar j) := by
      simp only [sS, true_or, ↓reduceIte, t_ext, Fin.snoc_castSucc, Function.update_self]
      rw [hsum_er_t]; field_simp [hε'.ne']
    have hq_val : (a q * sS q) * t_ext q.castSucc = a q := by
      simp only [sS, or_true, ↓reduceIte, t_ext, Fin.snoc_castSucc, Function.update_of_ne hpq.symm, t, Function.update_self]
      field_simp [hε'.ne']
    have hrest : ∑ j ∈ S, (a j * sS j) * t_ext j.castSucc = ∑ j ∈ S, a j * tstar j :=
      Finset.sum_congr rfl fun j hj => by
        have hne1 : j ≠ q := (Finset.mem_erase.mp hj).1
        have hne2 : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [sS, t_ext, t, hne1, hne2]
    rw [hp_val, hq_val]
    change (a p + a p * ε' * ∑ j ∈ S, tstar j) + (a q + ∑ j ∈ S, (a j * sS j) * t_ext j.castSucc) = _
    rw [hrest]; ring
  unfold GStar QStar
  rw [hsum_sS, hsum_alog]
  change _ ≤ qProfile (by omega : 0 < k) P_A (fun i => a i * sS i) + _ - _
  rw [hscale_eq, hlin] at hQ_ge
  linarith

private lemma GStar_tendsto_Lambda_three (ctx : StarCtx) (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (H : ScalePrice ctx.F 3 (by omega))
    (hH_eq : starPrice3 ctx a = some H)
    (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ) (c_asymp β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hc_indep : ∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ p → j ≠ q → t j = t' j) → c_asymp p q t = c_asymp p q t')
    (hc_sym : ∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) → c_asymp p q t = c_asymp q p t)
    (hc_scale : ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp p q (fun j => lam * t j) = c_asymp p q t + (H.scale - Price.dist (some H) p q) * Real.log lam)
    (hclim_qp : ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof p (Function.update t q m) - Price.dist (some H) q p * Real.log m)
        atTop (𝓝 (c_asymp q p t)))
    (hU_p : ∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β q p t ∧ β q p t + β p q t ≤ 1 ∧
      P_prof p t ≤ c_asymp q p t + Price.dist (some H) q p *
        Real.log (t q + β q p t * ∑ j ∈ (Finset.univ.erase q).erase p, t j))
    (hU_q : ∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β p q t ∧ β p q t + β q p t ≤ 1 ∧
      P_prof q t ≤ c_asymp p q t + Price.dist (some H) p q *
        Real.log (t p + β p q t * ∑ j ∈ (Finset.univ.erase p).erase q, t j)) :
    let b_S : ℝ := a r * uStar a r
    let B_S : ℝ := H.scale - (a p + a q)
    let Δ_3 : ℝ := H.scale - DkStar a
    Tendsto (fun ε' : ℝ => GStar ctx (by omega : 2 < 3) Fin.castSucc a (fun j => if j = p ∨ j = q then ε' else 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q (uStar a) + B_S * Real.log (1 + Δ_3 / b_S))) := by
  intro b_S B_S Δ_3
  have hS_sing : (Finset.univ.erase p).erase q = {r} := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · intro ⟨hjq, hjp⟩
      apply Fin.ext
      have hp := p.2; have hq := q.2; have hr := r.2; have hj := j.2
      have h1 : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
      have h2 : p.1 ≠ r.1 := fun h => hpr (Fin.ext h)
      have h3 : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
      have h4 : j.1 ≠ q.1 := fun h => hjq (Fin.ext h)
      have h5 : j.1 ≠ p.1 := fun h => hjp (Fin.ext h)
      omega
    · rintro rfl; exact ⟨hqr.symm, hpr.symm⟩
  have hu_pos : ∀ i : Fin 3, 0 < uStar a i := uStar_three_pos ha
  have hb_S_pos : 0 < b_S := mul_pos (ha r) (hu_pos r)
  have hdist_H : ∀ i j : Fin 3, i ≠ j → Price.dist (some H) i j = a i + a j := fun i j hij => by
    rw [← hH_eq]; unfold starPrice3; rw [ctx.X.price_edge]
    exact ctx.hdist_ne _ _ _ _ (fun h => hij (Fin.castSucc_injective 3 h)) (ha i).le (ha j).le
  have hΔ_nn : 0 ≤ Δ_3 := by
    have hlow := SimpleOmega94.kstar_upper_and_rigidity.2.1.1 ctx.F (by omega : 2 < 3) H a ha hdist_H hu_pos
    exact sub_nonneg.mpr hlow
  have hbS_id : b_S = DkStar a - (a p + a q) := by
    have h := bS_eq_sum_au (by omega : 2 < 3) ha hpq
    rw [hS_sing, Finset.sum_singleton] at h; exact h
  have hB_eq : B_S = b_S + Δ_3 := by dsimp only [B_S, Δ_3]; linarith
  have hB_pos : 0 < B_S := by linarith
  have hd_pq : Price.dist (some H) p q = a p + a q := hdist_H p q hpq
  have hrat_eq : B_S / b_S = 1 + Δ_3 / b_S := by rw [hB_eq]; field_simp [hb_S_pos.ne']
  have hc_eval : ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
      c_asymp p q t = c_asymp p q (uStar a) + B_S * Real.log (t r / uStar a r) := fun t ht => by
    have hlam : 0 < t r / uStar a r := div_pos (ht r) (hu_pos r)
    have h1 := hc_scale (uStar a) hu_pos (t r / uStar a r) hlam
    have h2 : c_asymp p q (fun j => (t r / uStar a r) * uStar a j) = c_asymp p q t := by
      refine hc_indep _ t (fun j => mul_pos hlam (hu_pos j)) ht fun j hjp hjq => ?_
      have hjr : j = r := by
        have hmem : j ∈ (Finset.univ.erase p).erase q := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩⟩
        rw [hS_sing, Finset.mem_singleton] at hmem; exact hmem
      rw [hjr, div_mul_cancel₀ _ (hu_pos r).ne']
    rw [h2, hd_pq] at h1; exact h1
  let ε0 : ℝ := a r / (2 * (a p + a q))
  have hε0 : 0 < ε0 := by positivity [ha r, ha p, ha q]
  let U (ε' : ℝ) : ℝ :=
    c_asymp p q (uStar a) - Hk a * Real.log (1 + 2 * ε') +
      B_S * Real.log ((1 + Δ_3 / b_S) * (a r / (a r - (a p + a q) * ε')))
  let tstar : Fin 3 → ℝ := fun _ => B_S / a r
  have htstar : ∀ i, 0 < tstar i := fun _ => div_pos hB_pos (ha r)
  let L (ε' : ℝ) : ℝ :=
    (P_prof p (Function.update tstar q (1 / ε')) - Price.dist (some H) q p * Real.log (1 / ε')) +
      B_S - a r * (B_S / a r) - a p * ε' * (B_S / a r) - Hk a * Real.log (1 + 2 * ε')
  have hid0 : Tendsto (fun ε' : ℝ => ε') (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q (uStar a) + B_S * Real.log (1 + Δ_3 / b_S))) := by
    have h1 : Tendsto (fun ε' : ℝ => 1 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hid0.const_mul 2)
    have hlog1 : Tendsto (fun ε' : ℝ => Hk a * Real.log (1 + 2 * ε')) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (Hk a)
      simpa using this
    have h2 : Tendsto (fun ε' : ℝ => a r - (a p + a q) * ε') (𝓝[>] (0 : ℝ)) (𝓝 (a r)) := by
      simpa using (tendsto_const_nhds (x := a r)).sub (hid0.const_mul (a p + a q))
    have h3 : Tendsto (fun ε' : ℝ => (1 + Δ_3 / b_S) * (a r / (a r - (a p + a q) * ε')))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + Δ_3 / b_S)) := by
      have hdiv := (tendsto_const_nhds (x := a r)).div h2 (ha r).ne'
      rw [div_self (ha r).ne'] at hdiv
      simpa using hdiv.const_mul (1 + Δ_3 / b_S)
    have hpos_rat : 0 < 1 + Δ_3 / b_S := by rw [← hrat_eq]; exact div_pos hB_pos hb_S_pos
    have hlog2 := ((Real.continuousAt_log hpos_rat.ne').tendsto.comp h3).const_mul B_S
    simpa [U] using (tendsto_const_nhds.sub hlog1).add hlog2
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q (uStar a) + B_S * Real.log (1 + Δ_3 / b_S))) := by
    have hinv_top : Tendsto (fun ε' : ℝ => 1 / ε') (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hc_tend := (hclim_qp tstar htstar).comp hinv_top
    rw [← hc_sym tstar htstar] at hc_tend
    have hc_val : c_asymp p q tstar = c_asymp p q (uStar a) + B_S * Real.log (1 + Δ_3 / b_S) := by
      rw [hc_eval tstar htstar]; dsimp only [tstar]
      have : B_S / a r / uStar a r = 1 + Δ_3 / b_S := by
        rw [← hrat_eq]; dsimp only [b_S]; field_simp [(ha r).ne', (hu_pos r).ne']
      rw [this]
    rw [hc_val] at hc_tend
    have herr1 : Tendsto (fun ε' : ℝ => a p * ε' * (B_S / a r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid0.const_mul (a p)).mul_const (B_S / a r)
    have herr2 : Tendsto (fun ε' : ℝ => Hk a * Real.log (1 + 2 * ε')) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun ε' : ℝ => 1 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hid0.const_mul 2)
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (Hk a)
    have hcancel : B_S - a r * (B_S / a r) = 0 := by field_simp [(ha r).ne']; ring
    have hlim := (((hc_tend.add_const (B_S - a r * (B_S / a r))).sub herr1).sub herr2)
    rw [hcancel, add_zero, sub_zero, sub_zero] at hlim
    refine hlim.congr fun ε' => ?_
    dsimp only [L, Function.comp_apply]
    have hc2 : B_S - a r * (B_S / a r) = 0 := hcancel
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε' (hε' : 0 < ε')
    have hlb := GStar_lower_bound_pair ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3)
      a ha hpq H hH_eq P_prof hPlim tstar htstar hε'
    dsimp only at hlb
    rw [hS_sing, Finset.sum_singleton, Finset.sum_singleton] at hlb
    have h3 : (((3 : ℕ) : ℝ) - 2) = 1 := by norm_num
    rw [h3, one_pow, one_mul] at hlb
    exact hlb
  · have hmem : Set.Ioo (0 : ℝ) ε0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε0
    filter_upwards [hmem] with ε' ⟨hε'_pos, hε'_lt⟩
    have ha'_pos : 0 < a r - (a p + a q) * ε' := by
      have : (a p + a q) * ε' < a r / 2 := by
        have := mul_lt_mul_of_pos_left hε'_lt (by linarith [ha p, ha q] : 0 < a p + a q)
        have hcalc : (a p + a q) * ε0 = a r / 2 := by dsimp only [ε0]; field_simp [(by linarith [ha p, ha q] : a p + a q ≠ 0)]
        linarith
      linarith [ha r]
    let C := c_asymp p q (uStar a) + B_S * Real.log ((1 + Δ_3 / b_S) * (a r / (a r - (a p + a q) * ε'))) - B_S
    have hC : ∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
        c_asymp p q t - ∑ j ∈ (Finset.univ.erase p).erase q, (a j - (a p + a q) * ε') * t j ≤ C := by
      intro t ht
      rw [hS_sing, Finset.sum_singleton, hc_eval t ht]
      have hopt := log_linear_max hB_pos ha'_pos (ht r)
      have hlog_div : Real.log (t r / uStar a r) = Real.log (t r) - Real.log (uStar a r) :=
        Real.log_div (ht r).ne' (hu_pos r).ne'
      have hlog_comb : Real.log (B_S / (a r - (a p + a q) * ε')) - Real.log (uStar a r) =
          Real.log ((1 + Δ_3 / b_S) * (a r / (a r - (a p + a q) * ε'))) := by
        rw [← Real.log_div (div_pos hB_pos ha'_pos).ne' (hu_pos r).ne']
        congr 1; rw [← hrat_eq]; dsimp only [b_S]; field_simp [ha'_pos.ne', (hu_pos r).ne', (ha r).ne']
      rw [hlog_div]
      dsimp only [C]; rw [← hlog_comb]; linarith
    have hub := GStar_upper_bound_pair ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3)
      a ha hpq H hH_eq P_prof c_asymp β hPlim hc_sym hU_p hU_q hε'_pos C hC
    dsimp only at hub
    have h3 : (((3 : ℕ) : ℝ) - 2) = 1 := by norm_num
    rw [h3, one_pow, one_mul] at hub
    dsimp only [U, C, B_S] at hub ⊢
    linarith

private lemma GStar_tendsto_Lambda_four_23 (ctx : StarCtx) {b : ℝ} (hb : 0 < b)
    (H : ScalePrice ctx.F 4 (by omega))
    (hH_eq : starPrice4 ctx ![1, 1, b, b] = some H)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ) (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont0 : ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t')
    (hc_sym : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 0 1 t = c_asymp 1 0 t)
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam)
    (hclim_10 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 1 0 * Real.log m)
        atTop (𝓝 (c_asymp 1 0 t)))
    (hU_0 : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β 1 0 t ∧ β 1 0 t + β 0 1 t ≤ 1 ∧
      P_prof 0 t ≤ c_asymp 1 0 t + Price.dist (some H) 1 0 *
        Real.log (t 1 + β 1 0 t * ∑ j ∈ (Finset.univ.erase 1).erase 0, t j))
    (hU_1 : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β 0 1 t ∧ β 0 1 t + β 1 0 t ≤ 1 ∧
      P_prof 1 t ≤ c_asymp 0 1 t + Price.dist (some H) 0 1 *
        Real.log (t 0 + β 0 1 t * ∑ j ∈ (Finset.univ.erase 0).erase 1, t j))
    (hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) :
    let a : Fin 4 → ℝ := ![1, 1, b, b]
    let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + b₂₃)
    let B₂₃ : ℝ := H.scale - 2
    Tendsto (fun ε' : ℝ => GStar ctx (by omega : 2 < 4) id a ![ε', ε', 1, 1])
      (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃))) := by
  intro a b₂₃ Δ₄ B₂₃
  have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, hb]
  have hdist_H : ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j := fun i j hij => by
    rw [← hH_eq]; unfold starPrice4; rw [ctx.X.price_edge]
    exact ctx.hdist_ne _ _ _ _ hij (ha i).le (ha j).le
  have hd01 : Price.dist (some H) 0 1 = 2 := by have := hdist_H 0 1 (by decide); simp [a] at this; linarith
  have hd10 : Price.dist (some H) 1 0 = 2 := by have := hdist_H 1 0 (by decide); simp [a] at this; linarith
  have hclim01 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t)) := fun t ht => by
    rw [hd01, hc_sym t ht]; rw [hd10] at hclim_10; exact hclim_10 t ht
  have h43 := ctx.hDiagConcav ctx.F H b hb hdist_H P_prof c_asymp hPlim hPcont0 hc_indep hc_scale hclim01 hsym23
  dsimp only at h43
  rw [← uStar_four_symm hb] at h43
  have hS_eq : (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} := by decide
  have hsS_eq : ∀ ε' : ℝ, (fun j : Fin 4 => if j = 0 ∨ j = 1 then ε' else 1) = ![ε', ε', 1, 1] := fun ε' => by
    funext j; fin_cases j <;> simp
  have hB₂₃_pos : 0 < B₂₃ := by
    have h1 := mul_pos h43.2.1 (by positivity : (0 : ℝ) < 2 * b)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    exact h1
  let tstar : Fin 4 → ℝ := ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)]
  have htstar : ∀ i : Fin 4, 0 < tstar i := fun i => by
    fin_cases i <;> dsimp only [tstar]
    · exact zero_lt_one
    · exact zero_lt_one
    · exact div_pos hB₂₃_pos (by positivity)
    · exact div_pos hB₂₃_pos (by positivity)
  let U (ε' : ℝ) : ℝ :=
    c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log (2 + 2 * ε') +
      B₂₃ * Real.log (1 + Δ₄ / b₂₃) + B₂₃ * Real.log (b / (b - 2 * ε'))
  let L (ε' : ℝ) : ℝ :=
    (P_prof 0 (Function.update tstar 1 (1 / ε')) - Price.dist (some H) 1 0 * Real.log (1 / ε')) +
      B₂₃ - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) - ε' * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) -
      4 * Hk a * Real.log (2 + 2 * ε')
  have hid0 : Tendsto (fun ε' : ℝ => ε') (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃))) := by
    have h1 : Tendsto (fun ε' : ℝ => 2 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hid0.const_mul 2)
    have hlog1 := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1).const_mul (4 * Hk a)
    have h2 : Tendsto (fun ε' : ℝ => b - 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).sub (hid0.const_mul 2)
    have h3 : Tendsto (fun ε' : ℝ => b / (b - 2 * ε')) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (tendsto_const_nhds (x := b)).div h2 hb.ne'
      rw [div_self hb.ne'] at this; exact this
    have hlog2 : Tendsto (fun ε' : ℝ => B₂₃ * Real.log (b / (b - 2 * ε'))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h3).const_mul B₂₃
    simpa [U] using ((tendsto_const_nhds.sub hlog1).add tendsto_const_nhds).add hlog2
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃))) := by
    have hinv_top : Tendsto (fun ε' : ℝ => 1 / ε') (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hc_tend := (hclim_10 tstar htstar).comp hinv_top
    rw [← hc_sym tstar htstar] at hc_tend
    have herr1 : Tendsto (fun ε' : ℝ => ε' * (B₂₃ / (2 * b) + B₂₃ / (2 * b))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid0.mul_const (B₂₃ / (2 * b) + B₂₃ / (2 * b))
    have h1 : Tendsto (fun ε' : ℝ => 2 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hid0.const_mul 2)
    have hlog1 := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1).const_mul (4 * Hk a)
    have hlim := ((hc_tend.add_const (B₂₃ - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)))).sub herr1).sub hlog1
    have htarget : c_asymp 0 1 tstar + (B₂₃ - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b))) - 0 - 4 * Hk a * Real.log 2 =
        c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃) := by
      have hval := h43.2.2; dsimp only [tstar, a, B₂₃, Δ₄, b₂₃]; linarith
    rw [htarget] at hlim
    refine hlim.congr fun ε' => ?_
    dsimp only [L, Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε' (hε' : 0 < ε')
    have hlb := GStar_lower_bound_pair ctx (by omega : 2 < 4) id Function.injective_id
      a ha (by decide : (0 : Fin 4) ≠ 1) H hH_eq P_prof hPlim tstar htstar hε'
    dsimp only at hlb
    rw [hsS_eq, hS_eq, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at hlb
    have h4 : (((4 : ℕ) : ℝ) - 2) = 2 := by norm_num
    rw [h4] at hlb
    have hval1 : a 0 + a 1 = 2 := by simp [a]; norm_num
    have hval2 : a 0 = 1 := by simp [a]
    have hval3 : a 2 * tstar 2 + a 3 * tstar 3 = b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) := by simp [a, tstar]; ring
    have hval4 : tstar 2 + tstar 3 = B₂₃ / (2 * b) + B₂₃ / (2 * b) := by simp [tstar]
    rw [hval1, hval2, hval3, hval4] at hlb
    dsimp only [L, B₂₃]; linarith
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < b / 4)] with ε' ⟨hε'_pos, hε'_lt⟩
    have hb'_pos : 0 < b - 2 * ε' := by linarith
    let C := c_asymp 0 1 (uStar a) + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃ + B₂₃ * Real.log (b / (b - 2 * ε'))
    have hC : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
        c_asymp 0 1 t - ∑ j ∈ (Finset.univ.erase (0 : Fin 4)).erase 1, (a j - (a 0 + a 1) * ε') * t j ≤ C := by
      intro t ht
      rw [hS_eq, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      have ha_s : a 0 + a 1 = 2 := by simp [a]; norm_num
      have ha2 : a 2 = b := by simp [a]
      have ha3 : a 3 = b := by simp [a]
      rw [ha_s, ha2, ha3]
      let lam : ℝ := (b - 2 * ε') / b
      have hlam : 0 < lam := div_pos hb'_pos hb
      have hsc := hc_scale t ht lam hlam
      have hct : c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 ![1, 1, lam * t 2, lam * t 3] := by
        refine hc_indep _ _ (fun j => mul_pos hlam (ht j)) (fun j => by fin_cases j <;> simp [mul_pos hlam (ht _)]) fun j h0 h1 => ?_
        fin_cases j
        · exact absurd rfl h0
        · exact absurd rfl h1
        · rfl
        · rfl
      rw [hct, hd01] at hsc
      have hopt := h43.1 (lam * t 2) (lam * t 3) (mul_pos hlam (ht 2)) (mul_pos hlam (ht 3))
      have hlin : b * (lam * t 2 + lam * t 3) = (b - 2 * ε') * t 2 + (b - 2 * ε') * t 3 := by
        dsimp only [lam]; field_simp [hb.ne']
      have hlog_inv : -Real.log lam = Real.log (b / (b - 2 * ε')) := by
        rw [← Real.log_inv]; dsimp only [lam]; rw [inv_div]
      have hml : -((H.scale - 2) * Real.log lam) = (H.scale - 2) * Real.log (b / (b - 2 * ε')) := by
        rw [← hlog_inv]; ring
      dsimp only [C, a, B₂₃, Δ₄, b₂₃]; linarith
    have hub := GStar_upper_bound_pair ctx (by omega : 2 < 4) id Function.injective_id
      a ha (by decide : (0 : Fin 4) ≠ 1) H hH_eq P_prof c_asymp β hPlim hc_sym hU_0 hU_1 hε'_pos C hC
    dsimp only at hub
    rw [hsS_eq] at hub
    have h4 : (((4 : ℕ) : ℝ) - 2) = 2 := by norm_num
    have ha_s : a 0 + a 1 = 2 := by simp [a]; norm_num
    rw [h4, ha_s] at hub
    dsimp only [U, C, B₂₃] at hub ⊢
    linarith

private lemma GStar_tendsto_Lambda_four_01 (ctx : StarCtx) {b : ℝ} (hb : 0 < b)
    (H : ScalePrice ctx.F 4 (by omega))
    (hH_eq : starPrice4 ctx ![1, 1, b, b] = some H)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ) (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont2 : ContinuousOn (P_prof 2) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 2 → j ≠ 3 → t j = t' j) → c_asymp 2 3 t = c_asymp 2 3 t')
    (hc_sym : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 2 3 t = c_asymp 3 2 t)
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 t + (H.scale - Price.dist (some H) 2 3) * Real.log lam)
    (hclim_32 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - Price.dist (some H) 3 2 * Real.log m)
        atTop (𝓝 (c_asymp 3 2 t)))
    (hU_2 : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β 3 2 t ∧ β 3 2 t + β 2 3 t ≤ 1 ∧
      P_prof 2 t ≤ c_asymp 3 2 t + Price.dist (some H) 3 2 *
        Real.log (t 3 + β 3 2 t * ∑ j ∈ (Finset.univ.erase 3).erase 2, t j))
    (hU_3 : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
      0 ≤ β 2 3 t ∧ β 2 3 t + β 3 2 t ≤ 1 ∧
      P_prof 3 t ≤ c_asymp 2 3 t + Price.dist (some H) 2 3 *
        Real.log (t 2 + β 2 3 t * ∑ j ∈ (Finset.univ.erase 2).erase 3, t j))
    (hsym01 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t) :
    let a : Fin 4 → ℝ := ![1, 1, b, b]
    let b₀₁ : ℝ := 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
    let B₀₁ : ℝ := H.scale - 2 * b
    Tendsto (fun ε' : ℝ => GStar ctx (by omega : 2 < 4) id a ![1, 1, ε', ε'])
      (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁))) := by
  intro a b₀₁ Δ₄ B₀₁
  have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, hb]
  have hdist_H : ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j := fun i j hij => by
    rw [← hH_eq]; unfold starPrice4; rw [ctx.X.price_edge]
    exact ctx.hdist_ne _ _ _ _ hij (ha i).le (ha j).le
  have hd23 : Price.dist (some H) 2 3 = 2 * b := by have := hdist_H 2 3 (by decide); simp [a] at this; linarith
  have hd32 : Price.dist (some H) 3 2 = 2 * b := by have := hdist_H 3 2 (by decide); simp [a] at this; linarith
  have hclim23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - Price.dist (some H) 2 3 * Real.log m)
        atTop (𝓝 (c_asymp 2 3 t)) := fun t ht => by
    rw [hd23, hc_sym t ht]; rw [hd32] at hclim_32; exact hclim_32 t ht
  have h43 := lemma_4_3_c23_sup ctx hb H hH_eq P_prof c_asymp hPlim hPcont2 hc_indep hc_scale hclim23 hsym01
  dsimp only at h43
  rw [← uStar_four_symm hb] at h43
  have hS_eq : (Finset.univ.erase (2 : Fin 4)).erase 3 = {0, 1} := by decide
  have hsS_eq : ∀ ε' : ℝ, (fun j : Fin 4 => if j = 2 ∨ j = 3 then ε' else 1) = ![1, 1, ε', ε'] := fun ε' => by
    funext j; fin_cases j <;> simp
  have hB₀₁_pos : 0 < B₀₁ := by linarith [h43.2.1]
  let tstar : Fin 4 → ℝ := ![B₀₁ / 2, B₀₁ / 2, 1, 1]
  have htstar : ∀ i : Fin 4, 0 < tstar i := fun i => by
    fin_cases i <;> dsimp only [tstar]
    · exact div_pos hB₀₁_pos two_pos
    · exact div_pos hB₀₁_pos two_pos
    · exact zero_lt_one
    · exact zero_lt_one
  let U (ε' : ℝ) : ℝ :=
    c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log (2 + 2 * ε') +
      B₀₁ * Real.log (1 + Δ₄ / b₀₁) + B₀₁ * Real.log (1 / (1 - 2 * b * ε'))
  let L (ε' : ℝ) : ℝ :=
    (P_prof 2 (Function.update tstar 3 (1 / ε')) - Price.dist (some H) 3 2 * Real.log (1 / ε')) +
      B₀₁ - (B₀₁ / 2 + B₀₁ / 2) - b * ε' * (B₀₁ / 2 + B₀₁ / 2) -
      4 * Hk a * Real.log (2 + 2 * ε')
  have hid0 : Tendsto (fun ε' : ℝ => ε') (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁))) := by
    have h1 : Tendsto (fun ε' : ℝ => 2 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hid0.const_mul 2)
    have hlog1 := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1).const_mul (4 * Hk a)
    have h2 : Tendsto (fun ε' : ℝ => 1 - 2 * b * ε') (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hid0.const_mul (2 * b))
    have h3 : Tendsto (fun ε' : ℝ => 1 / (1 - 2 * b * ε')) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).div h2 one_ne_zero
      rw [div_one] at this; exact this
    have hlog2 : Tendsto (fun ε' : ℝ => B₀₁ * Real.log (1 / (1 - 2 * b * ε'))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h3).const_mul B₀₁
    simpa [U] using ((tendsto_const_nhds.sub hlog1).add tendsto_const_nhds).add hlog2
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ))
      (𝓝 (c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁))) := by
    have hinv_top : Tendsto (fun ε' : ℝ => 1 / ε') (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hc_tend := (hclim_32 tstar htstar).comp hinv_top
    rw [← hc_sym tstar htstar] at hc_tend
    have herr1 : Tendsto (fun ε' : ℝ => b * ε' * (B₀₁ / 2 + B₀₁ / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid0.const_mul b).mul_const (B₀₁ / 2 + B₀₁ / 2)
    have h1 : Tendsto (fun ε' : ℝ => 2 + 2 * ε') (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hid0.const_mul 2)
    have hlog1 := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1).const_mul (4 * Hk a)
    have hlim := ((hc_tend.add_const (B₀₁ - (B₀₁ / 2 + B₀₁ / 2))).sub herr1).sub hlog1
    have htarget : c_asymp 2 3 tstar + (B₀₁ - (B₀₁ / 2 + B₀₁ / 2)) - 0 - 4 * Hk a * Real.log 2 =
        c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁) := by
      have hval := h43.2.2; dsimp only [tstar, a, B₀₁, Δ₄, b₀₁]; linarith
    rw [htarget] at hlim
    refine hlim.congr fun ε' => ?_
    dsimp only [L, Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε' (hε' : 0 < ε')
    have hlb := GStar_lower_bound_pair ctx (by omega : 2 < 4) id Function.injective_id
      a ha (by decide : (2 : Fin 4) ≠ 3) H hH_eq P_prof hPlim tstar htstar hε'
    dsimp only at hlb
    rw [hsS_eq, hS_eq, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] at hlb
    have h4 : (((4 : ℕ) : ℝ) - 2) = 2 := by norm_num
    rw [h4] at hlb
    have hval1 : a 2 + a 3 = 2 * b := by simp [a]; ring
    have hval2 : a 2 = b := by simp [a]
    have hval3 : a 0 * tstar 0 + a 1 * tstar 1 = B₀₁ / 2 + B₀₁ / 2 := by simp [a, tstar]
    have hval4 : tstar 0 + tstar 1 = B₀₁ / 2 + B₀₁ / 2 := by simp [tstar]
    rw [hval1, hval2, hval3, hval4] at hlb
    dsimp only [L, B₀₁]; linarith
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (4 * b))] with ε' ⟨hε'_pos, hε'_lt⟩
    have hc'_pos : 0 < 1 - 2 * b * ε' := by
      have := mul_lt_mul_of_pos_left hε'_lt (by positivity : (0 : ℝ) < 2 * b)
      have : 2 * b * (1 / (4 * b)) = 1 / 2 := by field_simp [hb.ne']; ring
      linarith
    let C := c_asymp 2 3 (uStar a) + B₀₁ * Real.log (1 + Δ₄ / b₀₁) - B₀₁ + B₀₁ * Real.log (1 / (1 - 2 * b * ε'))
    have hC : ∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
        c_asymp 2 3 t - ∑ j ∈ (Finset.univ.erase (2 : Fin 4)).erase 3, (a j - (a 2 + a 3) * ε') * t j ≤ C := by
      intro t ht
      rw [hS_eq, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      have ha_s : a 2 + a 3 = 2 * b := by simp [a]; ring
      have ha0 : a 0 = 1 := by simp [a]
      have ha1 : a 1 = 1 := by simp [a]
      rw [ha_s, ha0, ha1]
      let lam : ℝ := 1 - 2 * b * ε'
      have hsc := hc_scale t ht lam hc'_pos
      have hct : c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 ![lam * t 0, lam * t 1, 1, 1] := by
        refine hc_indep _ _ (fun j => mul_pos hc'_pos (ht j)) (fun j => by
          fin_cases j
          · exact mul_pos hc'_pos (ht 0)
          · exact mul_pos hc'_pos (ht 1)
          · exact zero_lt_one
          · exact zero_lt_one) fun j h2 h3 => ?_
        fin_cases j
        · rfl
        · rfl
        · exact absurd rfl h2
        · exact absurd rfl h3
      rw [hct, hd23] at hsc
      have hopt := h43.1 (lam * t 0) (lam * t 1) (mul_pos hc'_pos (ht 0)) (mul_pos hc'_pos (ht 1))
      have hlin : lam * t 0 + lam * t 1 = (1 - 2 * b * ε') * t 0 + (1 - 2 * b * ε') * t 1 := rfl
      have hlog_inv : -Real.log lam = Real.log (1 / (1 - 2 * b * ε')) := by
        rw [← Real.log_inv, one_div]
      have hml : -((H.scale - 2 * b) * Real.log lam) = (H.scale - 2 * b) * Real.log (1 / (1 - 2 * b * ε')) := by
        rw [← hlog_inv]; ring
      dsimp only [C, a, B₀₁, Δ₄, b₀₁]; linarith
    have hub := GStar_upper_bound_pair ctx (by omega : 2 < 4) id Function.injective_id
      a ha (by decide : (2 : Fin 4) ≠ 3) H hH_eq P_prof c_asymp β hPlim hc_sym hU_2 hU_3 hε'_pos C hC
    dsimp only at hub
    rw [hsS_eq] at hub
    have h4 : (((4 : ℕ) : ℝ) - 2) = 2 := by norm_num
    have ha_s : a 2 + a 3 = 2 * b := by simp [a]; ring
    rw [h4, ha_s] at hub
    dsimp only [U, C, B₀₁] at hub ⊢
    linarith


private lemma ΘStar_eq_inv_sum (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (w : Fin k → ℝ) :
    ΘStar ctx hk idx w =
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i)⁻¹)).scale -
        ((∑ i : Fin k, (w i)⁻¹) - ((k : ℝ) - 2) ^ 2 * (∑ i : Fin k, w i)⁻¹) := by
  unfold ΘStar ΔStar DkStar
  rw [Hk_inv_vec]

end SimpleOmega94.FourStarSingularIntegral

theorem solution
    (F : Type) [Field F] [Infinite F]
    (X : SimpleOmega94.SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (_hm : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X.price hd x).eval (SimpleOmega94.relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (SimpleOmega94.relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier)
    (hray0 : ∀ i : Fin 4, ray i 0 = O)
    (hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r)
    (hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b)
    (hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|)
    (hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hDiagConcav : ∀ (K : Type) [Field K] [Infinite K]
      (H : SimpleOmega94.ScalePrice K 4 (by omega)) (b : ℝ), 0 < b →
      (∀ i j : Fin 4, i ≠ j →
        SimpleOmega94.Price.dist (some H) i j =
          (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j) →
      ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
        (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
      (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        Tendsto (fun N : ℕ =>
          SimpleOmega94.Price.eval (some H) (SimpleOmega94.polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
          H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
      ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
      (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
        (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
        c_asymp 0 1 (fun j => lam * t j) =
          c_asymp 0 1 t + (H.scale - SimpleOmega94.Price.dist (some H) 0 1) * Real.log lam) →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - SimpleOmega94.Price.dist (some H) 0 1 * Real.log m)
          atTop (𝓝 (c_asymp 0 1 t))) →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
      let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
      let Δ₄ : ℝ := H.scale - (2 + b₂₃)
      let B₂₃ : ℝ := H.scale - 2
      let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
      (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
        c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
          c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
      (0 < B₂₃ / (2 * b) ∧
        c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
          c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃))
    (hRadialDeriv : ∀ (k : ℕ) (hk : 2 < k) (idx : Fin k → Fin 4), Function.Injective idx →
      ∀ (a ℓ : Fin k → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < ℓ i) →
      let P_A : SimpleOmega94.Price F (k + 1) (by omega) :=
        X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ray (idx i) (a i)) O)
      let polyProf : (Fin (k + 1) → ℝ) → ℝ := fun t =>
        sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin (k + 1), j ≠ Fin.last k → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
          r = P_A.eval (SimpleOmega94.polyMulKObj F (Fin.last k) (fun j => ⌊(N : ℝ) * t j⌋₊)) - P_A.scale * Real.log (N : ℝ) }
      let Q_A : (Fin k → ℝ) → ℝ := fun ℓ' =>
        P_A.scale + sSup { y : ℝ | ∃ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) ∧
          y = polyProf t - ∑ i : Fin k, ℓ' i * t i.castSucc }
      HasDerivAt (fun t : ℝ => Q_A (fun i => ℓ i + t))
        (-(X.price (by omega : 1 < k) (fun i => ray (idx i) (a i / ℓ i))).scale) 0) :
    (∀ (b : ℝ), 0 < b →
      let a : Fin 4 → ℝ := ![1, 1, b, b]
      let Hk : ℝ := (∑ i : Fin 4, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin 4, a i) - ((4 : ℝ) - 2) ^ 2 * Hk
      let Δ : ℝ := (X.price (by omega : 1 < 4) (fun i => ray i (a i))).scale - DkStar
      let u : Fin 4 → ℝ := fun i => 1 - ((4 : ℝ) - 2) * Hk / a i
      let Θ : (Fin 4 → ℝ) → ℝ := fun w =>
        (X.price (by omega : 1 < 4) (fun i => ray i (w i)⁻¹)).scale -
          ((∑ i : Fin 4, (w i)⁻¹) - ((4 : ℝ) - 2) ^ 2 * (∑ i : Fin 4, w i)⁻¹)
      ∃ G : (Fin 4 → ℝ) → ℝ,
        (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
          G (fun i => lam * s i) = G s - Δ * Real.log lam) ∧
        ContinuousOn G { s : Fin 4 → ℝ | ∀ i, 0 < s i } ∧
        (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
          G (fun i => s i + T * (a i)⁻¹) - G s =
            -(∫ t in (0 : ℝ)..T, Θ (fun i => s i + t * (a i)⁻¹))) ∧
        (∀ (H : SimpleOmega94.ScalePrice F 4 (by omega)),
          X.price (by omega : 1 < 4) (fun i => ray i (a i)) = some H →
          ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
            (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
          (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              SimpleOmega94.Price.eval (some H) (SimpleOmega94.polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
          (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 0 1 t = c_asymp 1 0 t) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 t + (H.scale - SimpleOmega94.Price.dist (some H) 0 1) * Real.log lam) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - SimpleOmega94.Price.dist (some H) 1 0 * Real.log m)
              atTop (𝓝 (c_asymp 1 0 t))) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 1 0 t ∧ β 1 0 t + β 0 1 t ≤ 1 ∧
            P_prof 0 t ≤ c_asymp 1 0 t + SimpleOmega94.Price.dist (some H) 1 0 *
              Real.log (t 1 + β 1 0 t * ∑ j ∈ (Finset.univ.erase 1).erase 0, t j)) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 0 1 t ∧ β 0 1 t + β 1 0 t ≤ 1 ∧
            P_prof 1 t ≤ c_asymp 0 1 t + SimpleOmega94.Price.dist (some H) 0 1 *
              Real.log (t 0 + β 0 1 t * ∑ j ∈ (Finset.univ.erase 0).erase 1, t j)) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
          let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
          let Δ₄ : ℝ := H.scale - (2 + b₂₃)
          let B₂₃ : ℝ := H.scale - 2
          Tendsto (fun ε' : ℝ => G ![ε', ε', 1, 1]) (𝓝[>] (0 : ℝ))
            (𝓝 (c_asymp 0 1 u - 4 * Hk * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃)))) ∧
        (∀ (H : SimpleOmega94.ScalePrice F 4 (by omega)),
          X.price (by omega : 1 < 4) (fun i => ray i (a i)) = some H →
          ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
            (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
          (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              SimpleOmega94.Price.eval (some H) (SimpleOmega94.polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          ContinuousOn (P_prof 2) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
          (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ 2 → j ≠ 3 → t j = t' j) → c_asymp 2 3 t = c_asymp 2 3 t') →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 2 3 t = c_asymp 3 2 t) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 t + (H.scale - SimpleOmega94.Price.dist (some H) 2 3) * Real.log lam) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - SimpleOmega94.Price.dist (some H) 3 2 * Real.log m)
              atTop (𝓝 (c_asymp 3 2 t))) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 3 2 t ∧ β 3 2 t + β 2 3 t ≤ 1 ∧
            P_prof 2 t ≤ c_asymp 3 2 t + SimpleOmega94.Price.dist (some H) 3 2 *
              Real.log (t 3 + β 3 2 t * ∑ j ∈ (Finset.univ.erase 3).erase 2, t j)) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 2 3 t ∧ β 2 3 t + β 3 2 t ≤ 1 ∧
            P_prof 3 t ≤ c_asymp 2 3 t + SimpleOmega94.Price.dist (some H) 2 3 *
              Real.log (t 2 + β 2 3 t * ∑ j ∈ (Finset.univ.erase 2).erase 3, t j)) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t) →
          let b₀₁ : ℝ := 2 / (1 + b)
          let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
          let B₀₁ : ℝ := H.scale - 2 * b
          Tendsto (fun ε' : ℝ => G ![1, 1, ε', ε']) (𝓝[>] (0 : ℝ))
            (𝓝 (c_asymp 2 3 u - 4 * Hk * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁))))) ∧
    (∀ (a : Fin 3 → ℝ), (∀ i, 0 < a i) →
      let Hk : ℝ := (∑ i : Fin 3, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin 3, a i) - ((3 : ℝ) - 2) ^ 2 * Hk
      let Δ : ℝ := (X.price (by omega : 1 < 3) (fun i => ray i.castSucc (a i))).scale - DkStar
      let u : Fin 3 → ℝ := fun i => 1 - ((3 : ℝ) - 2) * Hk / a i
      let Θ : (Fin 3 → ℝ) → ℝ := fun w =>
        (X.price (by omega : 1 < 3) (fun i => ray i.castSucc (w i)⁻¹)).scale -
          ((∑ i : Fin 3, (w i)⁻¹) - ((3 : ℝ) - 2) ^ 2 * (∑ i : Fin 3, w i)⁻¹)
      ∃ G : (Fin 3 → ℝ) → ℝ,
        (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
          G (fun i => lam * s i) = G s - Δ * Real.log lam) ∧
        ContinuousOn G { s : Fin 3 → ℝ | ∀ i, 0 < s i } ∧
        (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
          G (fun i => s i + T * (a i)⁻¹) - G s =
            -(∫ t in (0 : ℝ)..T, Θ (fun i => s i + t * (a i)⁻¹))) ∧
        (∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r →
          ∀ (H : SimpleOmega94.ScalePrice F 3 (by omega)),
          X.price (by omega : 1 < 3) (fun i => ray i.castSucc (a i)) = some H →
          ∀ (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ)
            (c_asymp β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
          (∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              SimpleOmega94.Price.eval (some H) (SimpleOmega94.polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          (∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ p → j ≠ q → t j = t' j) → c_asymp p q t = c_asymp p q t') →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) → c_asymp p q t = c_asymp q p t) →
          (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp p q (fun j => lam * t j) = c_asymp p q t + (H.scale - SimpleOmega94.Price.dist (some H) p q) * Real.log lam) →
          (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof p (Function.update t q m) - SimpleOmega94.Price.dist (some H) q p * Real.log m)
              atTop (𝓝 (c_asymp q p t))) →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β q p t ∧ β q p t + β p q t ≤ 1 ∧
            P_prof p t ≤ c_asymp q p t + SimpleOmega94.Price.dist (some H) q p *
              Real.log (t q + β q p t * ∑ j ∈ (Finset.univ.erase q).erase p, t j)) →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β p q t ∧ β p q t + β q p t ≤ 1 ∧
            P_prof q t ≤ c_asymp p q t + SimpleOmega94.Price.dist (some H) p q *
              Real.log (t p + β p q t * ∑ j ∈ (Finset.univ.erase p).erase q, t j)) →
          let b_S : ℝ := a r * u r
          let B_S : ℝ := H.scale - (a p + a q)
          let Δ_3 : ℝ := H.scale - DkStar
          Tendsto (fun ε' : ℝ => G (fun j => if j = p ∨ j = q then ε' else 1))
            (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q u + B_S * Real.log (1 + Δ_3 / b_S))))) := by
  let ctx : SimpleOmega94.FourStarSingularIntegral.StarCtx :=
    { F := F
      X := X
      hCoupled := hCoupled
      O := O
      ray := ray
      hray0 := hray0
      hdistO := hdistO
      hdist_ne := hdist_ne
      hdist_eq := hdist_eq
      hHomog := hHomog
      hSymm := hSymm
      hDiagConcav := hDiagConcav
      hRadialDeriv := hRadialDeriv }
  constructor
  · intro b hb
    let a : Fin 4 → ℝ := ![1, 1, b, b]
    have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, hb]
    refine ⟨SimpleOmega94.FourStarSingularIntegral.GStar ctx (by omega : 2 < 4) id a, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs lam hlam
      exact SimpleOmega94.FourStarSingularIntegral.GStar_scale ctx (by omega : 2 < 4) id Function.injective_id a s ha hs hlam
    · exact SimpleOmega94.FourStarSingularIntegral.GStar_continuousOn ctx (by omega : 2 < 4) id a ha
    · intro s hs T hT
      have h := SimpleOmega94.FourStarSingularIntegral.GStar_ray_integral ctx (by omega : 2 < 4) id Function.injective_id a s ha hs hT
      simpa only [SimpleOmega94.FourStarSingularIntegral.ΘStar_eq_inv_sum, Nat.cast_ofNat, id_eq] using h
    · intro H hH P_prof c_asymp β hPlim hPcont0 hc_indep hc_sym hc_scale hclim_10 hU_0 hU_1 hsym23
      exact SimpleOmega94.FourStarSingularIntegral.GStar_tendsto_Lambda_four_23 ctx hb H hH
        P_prof c_asymp β hPlim hPcont0 hc_indep hc_sym hc_scale hclim_10 hU_0 hU_1 hsym23
    · intro H hH P_prof c_asymp β hPlim hPcont2 hc_indep hc_sym hc_scale hclim_32 hU_2 hU_3 hsym01
      exact SimpleOmega94.FourStarSingularIntegral.GStar_tendsto_Lambda_four_01 ctx hb H hH
        P_prof c_asymp β hPlim hPcont2 hc_indep hc_sym hc_scale hclim_32 hU_2 hU_3 hsym01
  · intro a ha
    refine ⟨SimpleOmega94.FourStarSingularIntegral.GStar ctx (by omega : 2 < 3) Fin.castSucc a, ?_, ?_, ?_, ?_⟩
    · intro s hs lam hlam
      exact SimpleOmega94.FourStarSingularIntegral.GStar_scale ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3) a s ha hs hlam
    · exact SimpleOmega94.FourStarSingularIntegral.GStar_continuousOn ctx (by omega : 2 < 3) Fin.castSucc a ha
    · intro s hs T hT
      have h := SimpleOmega94.FourStarSingularIntegral.GStar_ray_integral ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3) a s ha hs hT
      simpa only [SimpleOmega94.FourStarSingularIntegral.ΘStar_eq_inv_sum, Nat.cast_ofNat] using h
    · intro p q r hpq hpr hqr H hH P_prof c_asymp β hPlim hc_indep hc_sym hc_scale hclim_qp hU_p hU_q
      exact SimpleOmega94.FourStarSingularIntegral.GStar_tendsto_Lambda_three ctx a ha hpq hpr hqr
        H hH P_prof c_asymp β hPlim hc_indep hc_sym hc_scale hclim_qp hU_p hU_q
