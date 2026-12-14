-- Prove2me | solution 1 for SimpleOmega94.frozen_pinning_sites
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:59:20.340111+00:00
-- url     : https://prove2.me/submissions/416d195d-3e8c-4e9a-9ddc-9982aaed1145

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_03.hex_d2.Thm_SimpleOmega94_price_extension_amalgamation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenPinningSites


/-! ## Section 1: Tensor / coordinate bridges -/

private lemma toQ_eq_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X = 0 ↔ X.t = 0 := by
  constructor
  · intro h
    have hiso : MME.TensorObj.Isomorphic X MME.TensorObj.zeroObj := Quotient.exact h
    obtain ⟨f, hf⟩ := hiso.1
    rw [show (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 from rfl, map_zero] at hf
    exact hf.symm
  · intro hX
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, (MME.TensorQ.tensorStrassen K d hd).zero_le (MME.TensorQ.toQ X)⟩
    show PiTensorProduct.map _ (0 : PiTensorProduct K (fun _ : Fin d => PUnit)) = X.t
    rw [map_zero, hX]

private lemma toQ_ne_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X ≠ 0 ↔ X.t ≠ 0 :=
  not_congr (toQ_eq_zero_iff hd X)

private lemma oneObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd]
  intro h
  have h10 : (MME.TensorQ.tensorStrassen K d hd).le 1 0 := by
    rw [show (1 : MME.TensorQ K d) = MME.TensorQ.toQ MME.TensorObj.oneObj from rfl, h]
    exact (MME.TensorQ.tensorStrassen K d hd).le_refl 0
  exact MME.StrassenPreorder.not_le_one_zero (MME.TensorQ.tensorStrassen K d hd) h10


private lemma kronPow_toQ {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) (n : ℕ) :
    MME.TensorQ.toQ (kronPow X n) = (MME.TensorQ.toQ X) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [kronPow, ← MME.TensorQ.toQ_mul, ih, pow_succ]

private lemma kronPow_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) (n : ℕ) :
    (kronPow X n).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, kronPow_toQ]
  exact MME.StrassenPreorder.pow_ne_zero (MME.TensorQ.tensorStrassen K d hd) n
    ((toQ_ne_zero_iff hd X).mpr hX)

private lemma add_t_ne_zero_left {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) : (MME.TensorObj.add X Y).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, ← MME.TensorQ.toQ_add]
  intro h0
  let SP := MME.TensorQ.tensorStrassen K d hd
  have h1X : SP.le 1 (MME.TensorQ.toQ X) :=
    (SP.lower_archimedean _).resolve_left ((toQ_ne_zero_iff hd X).mpr hX)
  have hXle : SP.le (MME.TensorQ.toQ X) (MME.TensorQ.toQ X + MME.TensorQ.toQ Y) := by
    have h := SP.add_right 0 (MME.TensorQ.toQ Y) (SP.zero_le _) (MME.TensorQ.toQ X)
    rw [zero_add, add_comm (MME.TensorQ.toQ Y)] at h
    exact h
  exact SP.not_le_one_zero (h0 ▸ SP.le_trans _ _ _ h1X hXle)

private lemma iso_of_maps {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (fwd : ∀ i : Fin d, X.V i →ₗ[K] Y.V i)
    (bwd : ∀ i : Fin d, Y.V i →ₗ[K] X.V i)
    (hinv : ∀ i : Fin d, bwd i ∘ₗ fwd i = LinearMap.id)
    (ht : PiTensorProduct.map fwd X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  refine ⟨⟨bwd, ?_⟩, ⟨fwd, ht⟩⟩
  rw [← ht, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun i => bwd i ∘ₗ fwd i) = fun _ => LinearMap.id from funext hinv,
    PiTensorProduct.map_id]
  rfl

private lemma iso_of_equivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ i : Fin d, X.V i ≃ₗ[K] Y.V i)
    (ht : PiTensorProduct.map (fun i => (e i).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y :=
  iso_of_maps (fun i => (e i).toLinearMap) (fun i => (e i).symm.toLinearMap)
    (fun i => by ext x; simp) ht

private lemma price_eval_congr_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) : P.eval X = P.eval Y := by
  have hQ : MME.TensorQ.toQ X = MME.TensorQ.toQ Y := Quotient.sound h
  cases P with
  | none => rfl
  | some H => simp only [Price.eval, hQ]

private lemma coordTensor_ne_zero_iff {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  let t : PiTensorProduct K (finSpace K n) := (coordTensor K n c).t
  have ht : t = ∑ idx, c idx • B idx := by
    show (∑ idx, c idx • tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))) = _
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [B, Basis.piTensorProduct_apply, b, Pi.basisFun_apply]
  have hrepr : ∀ idx, B.repr t idx = c idx := fun idx => by
    rw [ht, map_sum, Finset.sum_apply']
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  change t ≠ 0 ↔ _
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [ht]
    exact Finset.sum_eq_zero fun idx _ => by simp [hall idx]
  · rintro ⟨idx, hidx⟩ h0
    apply hidx
    rw [← hrepr idx, h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Every `TensorObj K d` is isomorphic to a `coordTensor K n c` (via `Module.finBasis`). -/
private lemma exists_coordTensor_iso {K : Type} [Field K] {d : ℕ}
    (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      (∀ s : Fin d, n s = Module.finrank K (X.V s)) ∧
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let := X.acg
  let := X.mod
  let := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let B := Basis.piTensorProduct b
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx => B.repr X.t idx
  refine ⟨n, c, fun _ => rfl, ?_⟩
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  refine iso_of_equivs e ?_
  have hXt : X.t = ∑ idx, c idx • B idx := (B.sum_repr X.t).symm
  rw [hXt, map_sum]
  show ∑ idx, PiTensorProduct.map (fun s => (e s).toLinearMap) (c idx • B idx) =
    ∑ idx, c idx • tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul]
  congr 1
  simp only [B, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  congr 1; funext s
  ext j
  simp only [e, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Linear-map restriction between coordinate tensors corresponds to matrix restriction. -/
private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
        ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s) := by
  let b₁ : ∀ s : Fin d, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) :=
    fun s => Pi.basisFun K (Fin (n₁ s))
  let B₁ := Basis.piTensorProduct b₁
  let t₁ : PiTensorProduct K (finSpace K n₁) := (coordTensor K n₁ c₁).t
  let t₂ : PiTensorProduct K (finSpace K n₂) := (coordTensor K n₂ c₂).t
  have hcoord : ∀ (f : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s)
      (idx₁ : ∀ s, Fin (n₁ s)),
      B₁.repr (PiTensorProduct.map f t₂) idx₁ =
        ∑ idx₂, c₂ idx₂ * ∏ s : Fin d, f s (Pi.single (idx₂ s) (1 : K)) (idx₁ s) := by
    intro f idx₁
    simp only [t₂, coordTensor, mkFinObj, map_sum, map_smul, PiTensorProduct.map_tprod,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    congr 1
    rw [Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [b₁]
  have hrepr₁ : ∀ idx₁, B₁.repr t₁ idx₁ = c₁ idx₁ := fun idx₁ => by
    have ht : t₁ = ∑ idx, c₁ idx • B₁ idx := by
      show (∑ idx, c₁ idx • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx s) (1 : K))) = _
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [B₁, Basis.piTensorProduct_apply, b₁, Pi.basisFun_apply]
    rw [ht, map_sum, Finset.sum_apply']
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B₁.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  constructor
  · rintro ⟨f, hf⟩
    let f' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := f
    have hf' : PiTensorProduct.map f' t₂ = t₁ := hf
    refine ⟨fun s i j => f' s (Pi.single j (1 : K)) i, fun idx₁ => ?_⟩
    rw [← hrepr₁ idx₁, ← hf', hcoord f' idx₁]
  · rintro ⟨M, hM⟩
    let f : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by
          funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨f, ?_⟩
    show PiTensorProduct.map f t₂ = t₁
    apply B₁.repr.injective
    ext idx₁
    rw [hrepr₁ idx₁, hcoord f idx₁, hM idx₁]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Section 2: Coordinate tensors `CoordObj`, `O`-restrictions, and `ValuedPrice` -/


/-- A concrete coordinate tensor on `d` sites over a ring/field `K`. -/
private structure CoordObj (K : Type) (d : ℕ) where
  dims : Fin d → ℕ
  entry : (∀ s : Fin d, Fin (dims s)) → K

namespace CoordObj

variable {K : Type} {d : ℕ}

/-- Nonvanishing predicate on `CoordObj`. -/
@[reducible] private def NeZero [Zero K] (X : CoordObj K d) : Prop := ∃ idx, X.entry idx ≠ 0

/-- `O`-matrix restriction `X ≤_O Y` on coordinate tensors over `K` with valuation ring `O`. -/
private def ORestrict [CommSemiring K] (O : Set K) (X Y : CoordObj K d) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (X.dims s) → Fin (Y.dims s) → K,
    (∀ s i j, M s i j ∈ O) ∧
    ∀ idx₁, X.entry idx₁ = ∑ idx₂, Y.entry idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s)

/-- `O`-isomorphism: mutual `O`-restriction. -/
private def OIso [CommSemiring K] (O : Set K) (X Y : CoordObj K d) : Prop :=
  ORestrict O X Y ∧ ORestrict O Y X

/-- Kronecker product of two coordinate arrays. -/
@[reducible] private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

/-- Kronecker product of two `CoordObj`s. -/
@[reducible] private def kron [CommSemiring K] (X Y : CoordObj K d) : CoordObj K d where
  dims := fun s => X.dims s * Y.dims s
  entry := kronCoord X.entry Y.entry

/-- Unit tensor `⟨1⟩` as a `CoordObj`. -/
@[reducible] private def one [CommSemiring K] : CoordObj K d where
  dims := fun _ => 1
  entry := fun _ => 1

/-- Iterated Kronecker power of a coordinate array (matching `laurent_lift_and_star`). -/
@[reducible] private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

/-- Iterated Kronecker power of a `CoordObj`. -/
@[reducible] private def kronPow [CommSemiring K] (X : CoordObj K d) (m : ℕ) : CoordObj K d where
  dims := fun s => X.dims s ^ m
  entry := kronPowCoord X.entry m

/-- Direct sum of two coordinate arrays (matching `laurent_lift_and_star`). -/
@[reducible] private def addCoord {A : Type} [Zero A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

/-- Direct sum of two `CoordObj`s. -/
@[reducible] private def add [Zero K] (X Y : CoordObj K d) : CoordObj K d where
  dims := fun s => X.dims s + Y.dims s
  entry := addCoord X.entry Y.entry

/-- Diagonal tensor `⟨q⟩` coordinate array (matching `laurent_lift_and_star`). -/
@[reducible] private def diagCoord {A : Type} [Zero A] [One A] {k : ℕ} (q : ℕ) :
    (∀ _ : Fin k, Fin q) → A :=
  fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0

/-- Diagonal tensor `⟨q⟩` as a `CoordObj`. -/
@[reducible] private def diag [Zero K] [One K] (q : ℕ) : CoordObj K d where
  dims := fun _ => q
  entry := diagCoord q

/-- Edge tensor `E_{ij}(q)` as a `CoordObj`. -/
@[reducible] private def edge [Zero K] [One K] (i j : Fin d) (q : ℕ) : CoordObj K d :=
  if i = j then
    { dims := fun _ => 1, entry := fun _ => 1 }
  else
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    { dims := dims
      entry := fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0 }

/-- Scalar multiple `a • X` of a `CoordObj`. -/
@[reducible] private def smul [Mul K] (a : K) (X : CoordObj K d) : CoordObj K d where
  dims := X.dims
  entry := fun idx => a * X.entry idx

/-- Entrywise sum `X + Y` of two `CoordObj`s of identical dimensions. -/
@[reducible] private def entryAdd [Add K] {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s, Fin (n s)) → K) : CoordObj K d where
  dims := n
  entry := fun idx => c₁ idx + c₂ idx

/-- Closure of a `(d + m)`-site coordinate array on the last `m` sites (matching `laurent_lift_and_star`). -/
@[reducible] private def closeCoord [CommSemiring K] {m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → K)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → K :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

/-- Closure of a `CoordObj K (d + m)` on the last `m` sites. -/
@[reducible] private def close [CommSemiring K] {m : ℕ} (X : CoordObj K (d + m))
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K) : CoordObj K d where
  dims := fun i => X.dims (Fin.castAdd m i)
  entry := closeCoord X.entry ξ

/-- Fiber dimension equivalence for `relabel` along any `f : Fin d₁ → Fin d₂`. -/
private noncomputable def fiberEquiv {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (n : Fin d₁ → ℕ) (j : Fin d₂) :
    (∀ i : { i : Fin d₁ // f i = j }, Fin (n i.1)) ≃
      Fin (∏ i : { i : Fin d₁ // f i = j }, n i.1) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])

/-- Index equivalence for `relabel` along any `f : Fin d₁ → Fin d₂`. -/
private noncomputable def relabelIdxEquiv {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (n : Fin d₁ → ℕ) :
    (∀ i : Fin d₁, Fin (n i)) ≃
      (∀ j : Fin d₂, Fin (∏ i : { i : Fin d₁ // f i = j }, n i.1)) where
  toFun idx j := fiberEquiv f n j (fun i => idx i.1)
  invFun idx₂ i := ((fiberEquiv f n (f i)).symm (idx₂ (f i))) ⟨i, rfl⟩
  left_inv idx := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv idx₂ := by
    funext j
    change fiberEquiv f n j (fun i => ((fiberEquiv f n (f i.1)).symm (idx₂ (f i.1))) ⟨i.1, rfl⟩) =
      idx₂ j
    have : (fun i : { i : Fin d₁ // f i = j } =>
        ((fiberEquiv f n (f i.1)).symm (idx₂ (f i.1))) ⟨i.1, rfl⟩) =
        (fiberEquiv f n j).symm (idx₂ j) := by
      funext ⟨i, hi⟩
      subst hi; rfl
    rw [this, Equiv.apply_symm_apply]

/-- Relabel and group modes of a `CoordObj` along any `f : Fin d₁ → Fin d₂`. -/
@[reducible] private noncomputable def relabel {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (X : CoordObj K d₁) : CoordObj K d₂ where
  dims := fun j => ∏ i : { i : Fin d₁ // f i = j }, X.dims i.1
  entry := fun idx₂ => X.entry ((relabelIdxEquiv f X.dims).symm idx₂)

/-- `relabel` preserves nonvanishing. -/
private lemma relabel_neZero [Zero K] {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) {X : CoordObj K d₁}
    (hX : X.NeZero) : (relabel f X).NeZero := by
  obtain ⟨idx, hidx⟩ := hX
  exact ⟨relabelIdxEquiv f X.dims idx, by simpa [relabel] using hidx⟩

/-- Reflexivity of `ORestrict` whenever `0, 1 ∈ O`. -/
private lemma oRestrict_refl [CommSemiring K] {O : Set K} (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    (X : CoordObj K d) : ORestrict O X X := by
  refine ⟨fun s i j => if i = j then 1 else 0,
    fun s i j => by dsimp only []; split_ifs <;> assumption, ?_⟩
  intro idx₁
  rw [Finset.sum_eq_single idx₁]
  · simp
  · intro idx₂ _ hne
    have hnot : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := hnot
    have hprod0 : (∏ s : Fin d, if idx₁ s = idx₂ s then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₁) h

/-- Transitivity of `ORestrict` whenever `O` is closed under `+` and `*` with `0 ∈ O`. -/
private lemma oRestrict_trans [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (hadd : ∀ a ∈ O, ∀ b ∈ O, a + b ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {X Y Z : CoordObj K d} (hXY : ORestrict O X Y) (hYZ : ORestrict O Y Z) :
    ORestrict O X Z := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := hXY
  obtain ⟨M₂, hM₂O, hM₂⟩ := hYZ
  have hsumO : ∀ {ι : Type} (t : Finset ι) (g : ι → K), (∀ i ∈ t, g i ∈ O) → (∑ i ∈ t, g i) ∈ O := by
    intro ι t g hg
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ (hg a (Finset.mem_insert_self _ _)) _
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  refine ⟨fun s i k => ∑ j : Fin (Y.dims s), M₁ s i j * M₂ s j k, ?_, ?_⟩
  · intro s i k
    exact hsumO _ _ fun j _ => hmul _ (hM₁O s i j) _ (hM₂O s j k)
  · intro idx₁
    rw [hM₁ idx₁]
    simp_rw [hM₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₃ _ => ?_
    calc ∑ idx₂ : ∀ s, Fin (Y.dims s),
            (Z.entry idx₃ * ∏ s, M₂ s (idx₂ s) (idx₃ s)) * ∏ s, M₁ s (idx₁ s) (idx₂ s)
        = Z.entry idx₃ * ∑ idx₂ : ∀ s, Fin (Y.dims s),
            ∏ s, (M₁ s (idx₁ s) (idx₂ s) * M₂ s (idx₂ s) (idx₃ s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx₂ _ => ?_
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun s _ => mul_comm _ _
      _ = Z.entry idx₃ * ∏ s : Fin d, ∑ j : Fin (Y.dims s), M₁ s (idx₁ s) j * M₂ s j (idx₃ s) := by
          congr 1
          exact (Fintype.prod_sum fun s j => M₁ s (idx₁ s) j * M₂ s j (idx₃ s)).symm

/-- Permutation-of-indices `O`-isomorphism when each mode has a bijection `e s : Fin (X.dims s) ≃ Fin (Y.dims s)`. -/
private lemma oIso_of_modeEquivs [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {X Y : CoordObj K d}
    (e : ∀ s : Fin d, Fin (X.dims s) ≃ Fin (Y.dims s))
    (hent : ∀ idx, X.entry idx = Y.entry (fun s => e s (idx s))) :
    OIso O X Y := by
  constructor
  · refine ⟨fun s i j => if e s i = j then 1 else 0,
      fun s i j => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₁
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [hent idx₁]
    · intro idx₂ _ hne
      have hnot : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun s j i => if (e s).symm j = i then 1 else 0,
      fun s j i => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₂
    rw [Finset.sum_eq_single (fun s => (e s).symm (idx₂ s))]
    · simp [hent (fun s => (e s).symm (idx₂ s))]
    · intro idx₁ _ hne
      have hnot : ∃ s, (e s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h


/-- Functoriality of `kron` under `ORestrict`. -/
private lemma oRestrict_kron [CommSemiring K] {O : Set K}
    (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {X₁ Y₁ X₂ Y₂ : CoordObj K d}
    (h₁ : ORestrict O X₁ Y₁) (h₂ : ORestrict O X₂ Y₂) :
    ORestrict O (kron X₁ X₂) (kron Y₁ Y₂) := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂O, hM₂⟩ := h₂
  refine ⟨fun s i j =>
      M₁ s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      M₂ s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun s i j => hmul _ (hM₁O s _ _) _ (hM₂O s _ _), ?_⟩
  intro idx₁
  change X₁.entry (fun s => (finProdFinEquiv.symm (idx₁ s)).1) *
      X₂.entry (fun s => (finProdFinEquiv.symm (idx₁ s)).2) = _
  rw [hM₁, hM₂, Finset.sum_mul_sum]
  let e : (∀ s, Fin (Y₁.dims s)) × (∀ s, Fin (Y₂.dims s)) ≃
      (∀ s, Fin (Y₁.dims s * Y₂.dims s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun idx => (fun s => (finProdFinEquiv.symm (idx s)).1,
        fun s => (finProdFinEquiv.symm (idx s)).2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by funext s; simp) (by funext s; simp)
      right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply finProdFinEquiv (idx s) }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
  simp only [e, Equiv.coe_fn_mk, kronCoord, Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib]
  ring

/-- Functoriality of `add` under `ORestrict`. -/
private lemma oRestrict_add [CommSemiring K] {O : Set K} (h0 : (0 : K) ∈ O)
    {X₁ Y₁ X₂ Y₂ : CoordObj K d}
    (h₁ : ORestrict O X₁ Y₁) (h₂ : ORestrict O X₂ Y₂) :
    ORestrict O (add X₁ X₂) (add Y₁ Y₂) := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂O, hM₂⟩ := h₂
  let M : ∀ s : Fin d, Fin (X₁.dims s + X₂.dims s) → Fin (Y₁.dims s + Y₂.dims s) → K :=
    fun s i j =>
      if hi : i.1 < X₁.dims s then
        if hj : j.1 < Y₁.dims s then M₁ s ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : Y₁.dims s ≤ j.1 then
          M₂ s ⟨i.1 - X₁.dims s, by omega⟩ ⟨j.1 - Y₁.dims s, by omega⟩
        else 0
  have hMO : ∀ s i j, M s i j ∈ O := fun s i j => by
    dsimp only [M]; split_ifs
    · exact hM₁O s _ _
    · exact h0
    · exact hM₂O s _ _
    · exact h0
  refine ⟨M, hMO, ?_⟩
  intro idx₁
  dsimp only [add, addCoord]
  split_ifs with h1 h2
  · rw [hM₁]
    let emb : (∀ s, Fin (Y₁.dims s)) → (∀ s, Fin (Y₁.dims s + Y₂.dims s)) :=
      fun a s => ⟨(a s).1, by have := (a s).2; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => funext fun s =>
      Fin.ext (by have := congrArg (fun f => (f s).1) h; exact this)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hY1 : ∀ s, (emb a s).1 < Y₁.dims s := fun s => (a s).2
      simp only [dif_pos hY1, emb]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [M, h1 s, (a s).2]
    · intro idx₂ _ hnot
      by_cases hj1 : ∀ s, (idx₂ s).1 < Y₁.dims s
      · exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨fun s => ⟨(idx₂ s).1, hj1 s⟩, Finset.mem_univ _,
          funext fun s => Fin.ext rfl⟩
      · push Not at hj1
        obtain ⟨s₀, hs₀⟩ := hj1
        have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
          simp [M, h1 s₀, not_lt.mpr hs₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
  · rw [hM₂]
    let emb : (∀ s, Fin (Y₂.dims s)) → (∀ s, Fin (Y₁.dims s + Y₂.dims s)) :=
      fun a s => ⟨Y₁.dims s + (a s).1, by have := (a s).2; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => funext fun s =>
      Fin.ext (by have := congrArg (fun f => (f s).1) h; dsimp only [emb] at this; omega)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hnot1 : ¬ ∀ s, (emb a s).1 < Y₁.dims s := fun hall => by
        by_cases hd0 : d = 0
        · subst hd0; exact h1 (fun s => Fin.elim0 s)
        · have := hall ⟨0, Nat.pos_of_ne_zero hd0⟩; simp [emb] at this
      have hge1 : ∀ s, Y₁.dims s ≤ (emb a s).1 := fun s => Nat.le_add_right _ _
      simp only [dif_neg hnot1, dif_pos hge1, emb]
      congr 1
      · congr 1; funext s; apply Fin.ext; simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        have hni : ¬ (idx₁ s).1 < X₁.dims s := not_lt.mpr (h2 s)
        have hge : Y₁.dims s ≤ Y₁.dims s + (a s).1 := Nat.le_add_right _ _
        simp only [M, dif_neg hni, dif_pos hge]
        congr 1; apply Fin.ext; simp
    · intro idx₂ _ hnot
      by_cases hj2 : ∀ s, Y₁.dims s ≤ (idx₂ s).1
      · exfalso; apply hnot
        exact Finset.mem_image.mpr
          ⟨fun s => ⟨(idx₂ s).1 - Y₁.dims s, by have := (idx₂ s).2; have := hj2 s; omega⟩,
           Finset.mem_univ _, funext fun s => Fin.ext (by dsimp only [emb]; have := hj2 s; omega)⟩
      · push Not at hj2
        obtain ⟨s₀, hs₀⟩ := hj2
        have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
          simp [M, not_lt.mpr (h2 s₀), not_le.mpr hs₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
  · symm
    push Not at h1 h2
    obtain ⟨s₁, hs₁⟩ := h1
    obtain ⟨s₂, hs₂⟩ := h2
    refine Finset.sum_eq_zero fun idx₂ _ => ?_
    split_ifs with hj1 hj2
    · have hM0 : M s₁ (idx₁ s₁) (idx₂ s₁) = 0 := by
        simp [M, not_lt.mpr hs₁, not_le.mpr (hj1 s₁)]
      rw [Finset.prod_eq_zero (Finset.mem_univ s₁) hM0, mul_zero]
    · have hM0 : M s₂ (idx₁ s₂) (idx₂ s₂) = 0 := by
        simp [M, hs₂, not_lt.mpr (hj2 s₂)]
      rw [Finset.prod_eq_zero (Finset.mem_univ s₂) hM0, mul_zero]
    · rw [zero_mul]

/-- Entrywise sum `c₁ + c₂` restricts to direct sum `add c₁ c₂` via `[I, I]`. -/
private lemma oRestrict_entryAdd_add [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {n : Fin d → ℕ} (c₁ c₂ : (∀ s, Fin (n s)) → K) :
    ORestrict O (entryAdd c₁ c₂) (add ⟨n, c₁⟩ ⟨n, c₂⟩) := by
  let M : ∀ s : Fin d, Fin (n s) → Fin (n s + n s) → K :=
    fun s i j => if j.1 = i.1 ∨ j.1 = n s + i.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  have hlt_all : ∀ s, (idx₁ s).1 < n s := fun s => (idx₁ s).2
  let p₁ : ∀ s, Fin (n s + n s) := fun s => ⟨(idx₁ s).1, by have := hlt_all s; omega⟩
  let p₂ : ∀ s, Fin (n s + n s) := fun s => ⟨n s + (idx₁ s).1, by have := hlt_all s; omega⟩
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h0' := congrArg (fun f => (f ⟨0, hd⟩).1) h
    have hlt := hlt_all ⟨0, hd⟩
    dsimp only [p₁, p₂] at h0'
    omega
  change c₁ idx₁ + c₂ idx₁ = ∑ idx₂ : ∀ s, Fin (n s + n s), addCoord c₁ c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [← Finset.sum_subset (s₁ := ({p₁, p₂} : Finset _)) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hp_ne]
    have h1a : ∀ s, (p₁ s).1 < n s := fun s => hlt_all s
    have h2a : ¬ ∀ s, (p₂ s).1 < n s := fun hall => by
      have := hall ⟨0, hd⟩; dsimp only [p₂] at this; omega
    have h2b : ∀ s, n s ≤ (p₂ s).1 := fun s => Nat.le_add_right _ _
    have hp1M : (∏ s : Fin d, M s (idx₁ s) (p₁ s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p₁]
    have hp2M : (∏ s : Fin d, M s (idx₁ s) (p₂ s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p₂]
    rw [hp1M, hp2M, mul_one, mul_one]
    dsimp only [addCoord]
    rw [dif_pos h1a, dif_neg h2a, dif_pos h2b]
    congr 1
    · congr 1; funext s; apply Fin.ext; simp [p₂]
  · intro idx₂ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    dsimp only [addCoord]
    split_ifs with h1' h2'
    · have hex : ∃ s, (idx₂ s).1 ≠ (idx₁ s).1 := by
        by_contra hall; push Not at hall
        exact hnot.1 (funext fun s => Fin.ext (hall s))
      obtain ⟨s₀, hs₀⟩ := hex
      have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
        dsimp only [M]; rw [if_neg]; push Not
        exact ⟨hs₀, by have := h1' s₀; omega⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
    · have hex : ∃ s, (idx₂ s).1 ≠ n s + (idx₁ s).1 := by
        by_contra hall; push Not at hall
        exact hnot.2 (funext fun s => Fin.ext (hall s))
      obtain ⟨s₀, hs₀⟩ := hex
      have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
        dsimp only [M]; rw [if_neg]; push Not
        exact ⟨by have := h2' s₀; have := hlt_all s₀; omega, hs₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
    · rw [zero_mul]


private lemma oRestrict_one_of_unit [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {X : CoordObj K d} {idx₀ : ∀ s, Fin (X.dims s)} {inv : K}
    (hinvO : inv ∈ O) (hinv : X.entry idx₀ * inv = 1) :
    ORestrict O one X := by
  let s₀ : Fin d := ⟨0, hd⟩
  let M : ∀ s : Fin d, Fin 1 → Fin (X.dims s) → K :=
    fun s _ j => if j = idx₀ s then (if s = s₀ then inv else 1) else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  change (1 : K) = ∑ idx₂, X.entry idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single idx₀]
  · have hprod : (∏ s : Fin d, M s (idx₁ s) (idx₀ s)) = inv := by
      rw [Finset.prod_eq_single s₀]
      · simp [M]
      · intro s _ hs; simp [M, hs]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    rw [hprod, hinv]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₂ s ≠ idx₀ s := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨s₁, hs₁⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [M, hs₁]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₀) h

/-- Every `O`-entry coordinate tensor restricts to `diag (∏ s, X.dims s)`. -/
private lemma oRestrict_le_diag_of_O [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {X : CoordObj K d} (hXO : ∀ idx, X.entry idx ∈ O) :
    ORestrict O X (diag (∏ s : Fin d, X.dims s)) := by
  let N : ℕ := ∏ s : Fin d, X.dims s
  let e : (∀ s : Fin d, Fin (X.dims s)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [N, Fintype.card_pi, Fintype.card_fin])
  let s₀ : Fin d := ⟨0, hd⟩
  let M : ∀ s : Fin d, Fin (X.dims s) → Fin N → K :=
    fun s i j => if (e.symm j) s = i then (if s = s₀ then X.entry (e.symm j) else 1) else 0
  refine ⟨M, fun s i j => by
    dsimp only [M]; split_ifs <;> first | exact h0 | exact h1 | exact hXO _, ?_⟩
  intro idx₁
  symm
  let p : ∀ _ : Fin d, Fin N := fun _ => e idx₁
  change ∑ idx₂ : ∀ _ : Fin d, Fin N, diagCoord N idx₂ * ∏ s, M s (idx₁ s) (idx₂ s) = X.entry idx₁
  rw [Finset.sum_eq_single p]
  · have hdiag : diagCoord (A := K) N p = 1 := by simp [diagCoord, p]
    rw [hdiag, one_mul, Finset.prod_eq_single s₀]
    · simp [M, p]
    · intro s _ hs; simp [M, p, hs]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · intro idx₂ _ hne
    by_cases hconst : ∀ s t : Fin d, idx₂ s = idx₂ t
    · let j : Fin N := idx₂ s₀
      have hj_eq : ∀ s, idx₂ s = j := fun s => hconst s s₀
      have hj_ne : j ≠ e idx₁ := fun h => hne (funext fun s => (hj_eq s).trans h)
      have hex : ∃ s, (e.symm j) s ≠ idx₁ s := by
        by_contra hall; push Not at hall
        exact hj_ne (e.symm.injective (by rw [e.symm_apply_apply]; exact funext hall))
      obtain ⟨s₁, hs₁⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [M, hj_eq s₁, hs₁]), mul_zero]
    · simp [diagCoord, hconst]
  · intro h; exact absurd (Finset.mem_univ p) h


/-- `relabel` commutes with `kron` up to `O`-isomorphism. -/
private lemma oIso_relabel_kron [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (X Y : CoordObj K d₁) :
    OIso O (relabel f (kron X Y)) (kron (relabel f X) (relabel f Y)) := by
  let e : ∀ j : Fin d₂, Fin ((relabel f (kron X Y)).dims j) ≃
      Fin ((kron (relabel f X) (relabel f Y)).dims j) := fun j =>
    (fiberEquiv f (kron X Y).dims j).symm.trans
      (((Equiv.piCongrRight fun _ : { i : Fin d₁ // f i = j } => finProdFinEquiv.symm).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).trans
        ((Equiv.prodCongr (fiberEquiv f X.dims j) (fiberEquiv f Y.dims j)).trans finProdFinEquiv))
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change X.entry _ * Y.entry _ = X.entry _ * Y.entry _
  congr 1
  · congr 1; funext i
    simp [relabelIdxEquiv, e]
  · congr 1; funext i
    simp [relabelIdxEquiv, e]

private lemma oRestrict_relabel_castAdd_close [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {m : ℕ} (X : CoordObj K (d + m))
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K) (hξO : ∀ r j, ξ r j ∈ O) :
    ORestrict O (relabel (Fin.castAdd m) (close X ξ)) X := by
  let ML : ∀ i : Fin d, Fin ((relabel (Fin.castAdd m) (close X ξ)).dims (Fin.castAdd m i)) →
      Fin (X.dims (Fin.castAdd m i)) → K := fun i a b =>
    if ((fiberEquiv (Fin.castAdd m) (close X ξ).dims (Fin.castAdd m i)).symm a ⟨i, rfl⟩) = b then 1 else 0
  let MR : ∀ r : Fin m, Fin ((relabel (Fin.castAdd m) (close X ξ)).dims (Fin.natAdd d r)) →
      Fin (X.dims (Fin.natAdd d r)) → K := fun r _ b => ξ r b
  let M : ∀ s : Fin (d + m), Fin ((relabel (Fin.castAdd m) (close X ξ)).dims s) →
      Fin (X.dims s) → K :=
    Fin.addCases (motive := fun s => Fin ((relabel (Fin.castAdd m) (close X ξ)).dims s) →
      Fin (X.dims s) → K) ML MR
  have hMO : ∀ s a b, M s a b ∈ O := fun s =>
    Fin.addCases (motive := fun s => ∀ a b, M s a b ∈ O)
      (fun i a b => by simp only [M, Fin.addCases_left, ML]; split_ifs <;> assumption)
      (fun r a b => by simp only [M, Fin.addCases_right, MR]; exact hξO r b) s
  refine ⟨M, hMO, ?_⟩
  intro idx₁
  let idx_d : ∀ i : Fin d, Fin (X.dims (Fin.castAdd m i)) :=
    (relabelIdxEquiv (Fin.castAdd m) (close X ξ).dims).symm idx₁
  change ∑ idx_m : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)),
      X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r) =
    ∑ idx₂ : ∀ s : Fin (d + m), Fin (X.dims s), X.entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  let eX : ((∀ i : Fin d, Fin (X.dims (Fin.castAdd m i))) ×
      (∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)))) ≃ (∀ s : Fin (d + m), Fin (X.dims s)) :=
    { toFun := fun p => Fin.addCases (motive := fun s => Fin (X.dims s)) p.1 p.2
      invFun := fun idx => (fun i => idx (Fin.castAdd m i), fun r => idx (Fin.natAdd d r))
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) (funext fun r => by simp)
      right_inv := fun idx => funext fun s =>
        Fin.addCases (motive := fun s =>
          Fin.addCases (motive := fun s => Fin (X.dims s))
            (fun i => idx (Fin.castAdd m i)) (fun r => idx (Fin.natAdd d r)) s = idx s)
          (fun i => by simp) (fun r => by simp) s }
  symm
  refine (Fintype.sum_equiv eX.symm _ (fun p =>
      X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) p.1 p.2) *
      (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (p.1 i)) *
      (∏ r : Fin m, ξ r (p.2 r))) (fun idx₂ => by
        have heq : Fin.addCases (motive := fun s => Fin (X.dims s))
            (eX.symm idx₂).1 (eX.symm idx₂).2 = idx₂ := eX.apply_symm_apply idx₂
        rw [heq, Fin.prod_univ_add (b := m) (f := fun s => M s (idx₁ s) (idx₂ s))]
        simp only [M, Fin.addCases_left, Fin.addCases_right, MR, eX, Equiv.coe_fn_symm_mk,
          mul_assoc])).trans ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single idx_d]
  · refine Finset.sum_congr rfl fun idx_m _ => ?_
    have hML1 : (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (idx_d i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [ML, idx_d, relabelIdxEquiv]
    rw [hML1, mul_one]
  · intro a _ hne
    have hex : ∃ i, idx_d i ≠ a i := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    obtain ⟨i₀, hi₀⟩ := hex
    have hML0 : (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (a i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [ML]; rw [if_neg]; exact hi₀)
    exact Finset.sum_eq_zero fun idx_m _ => by rw [hML0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx_d) h


private lemma oRestrict_move_one_leg [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {a b : Fin d} (hab : a ≠ b) (X : CoordObj K d) (ha1 : X.dims a = 1) :
    let q := X.dims b
    let fSwap : Fin d → Fin d := Equiv.swap a b
    ORestrict O (relabel fSwap X) (kron X (edge a b q)) := by
  intro q fSwap
  have hba : b ≠ a := hab.symm
  let getCoord : ∀ s : Fin d, Fin ((relabel fSwap X).dims s) → Fin (X.dims (fSwap s)) := fun s i =>
    (fiberEquiv fSwap X.dims s).symm i ⟨fSwap s, Equiv.swap_apply_self a b s⟩
  let M : ∀ s : Fin d, Fin ((relabel fSwap X).dims s) →
      Fin (X.dims s * (edge (K := K) a b q).dims s) → K := fun s i j =>
    let p := finProdFinEquiv.symm j
    if _ : s = a then
      if (getCoord s i).1 = p.2.1 then 1 else 0
    else if _ : s = b then
      if p.1.1 = p.2.1 then 1 else 0
    else
      if (getCoord s i).1 = p.1.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  let c_a : Fin q := Fin.cast (by simp [fSwap, q]) (getCoord a (idx₁ a))
  have hXa_pos : 0 < X.dims a := by omega
  have hEd_a : (edge (K := K) a b q).dims a = q := by simp [edge, hab]
  have hEd_b : (edge (K := K) a b q).dims b = q := by simp [edge, hab]
  have hEd_o : ∀ s, s ≠ a → s ≠ b → (edge (K := K) a b q).dims s = 1 := fun s hsa hsb => by
    simp [edge, hab, hsa, hsb]
  let idx₂0 : ∀ s : Fin d, Fin (X.dims s * (edge (K := K) a b q).dims s) := fun s =>
    if hsa : s = a then
      finProdFinEquiv (⟨0, by rw [hsa]; exact hXa_pos⟩,
        ⟨c_a.1, by rw [hsa, hEd_a]; exact c_a.2⟩)
    else if hsb : s = b then
      finProdFinEquiv (⟨c_a.1, by rw [hsb]; exact c_a.2⟩,
        ⟨c_a.1, by rw [hsb, hEd_b]; exact c_a.2⟩)
    else
      finProdFinEquiv (⟨(getCoord s (idx₁ s)).1, by
          have hlt := (getCoord s (idx₁ s)).2
          have hfs : X.dims (fSwap s) = X.dims s :=
            congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa hsb)
          omega⟩,
        ⟨0, by rw [hEd_o s hsa hsb]; omega⟩)
  change X.entry ((relabelIdxEquiv fSwap X.dims).symm idx₁) =
    ∑ idx₂, kronCoord X.entry (edge (K := K) a b q).entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single idx₂0]
  · have hM1 : (∏ s : Fin d, M s (idx₁ s) (idx₂0 s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      dsimp only [M, idx₂0]
      by_cases hsa : a = s
      · rcases hsa with rfl; simp [c_a]
      · have hsa' : s ≠ a := Ne.symm hsa
        by_cases hsb : b = s
        · rcases hsb with rfl; simp [hsa']
        · have hsb' : s ≠ b := Ne.symm hsb; simp [hsa', hsb']
    have hed_eval : ∀ g : ∀ s : Fin d, Fin ((edge (K := K) a b q).dims s),
        (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
      unfold edge
      rw [if_neg hab]
      intro g; rfl
    have hidx₂0_a : idx₂0 a = finProdFinEquiv (⟨0, hXa_pos⟩, ⟨c_a.1, by rw [hEd_a]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_pos rfl]
    have hidx₂0_b : idx₂0 b = finProdFinEquiv (⟨c_a.1, c_a.2⟩, ⟨c_a.1, by rw [hEd_b]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_neg hba, dif_pos rfl]
    have hed1 : (edge (K := K) a b q).entry (fun s => (finProdFinEquiv.symm (idx₂0 s)).2) = 1 := by
      rw [hed_eval]
      have hEq_ab : ((finProdFinEquiv.symm (idx₂0 a)).2).1 = ((finProdFinEquiv.symm (idx₂0 b)).2).1 := by
        rw [hidx₂0_a, hidx₂0_b, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact if_pos hEq_ab
    have hfib_val_congr : ∀ {s : Fin d} {u v : { i : Fin d // fSwap i = s }},
        u = v → ((fiberEquiv fSwap X.dims s).symm (idx₁ s) u).1 =
          ((fiberEquiv fSwap X.dims s).symm (idx₁ s) v).1 := by
      rintro s u _ rfl; rfl
    have hfib_base_congr : ∀ {x y : Fin d} (hxy : x = y) (k : Fin d) (hk : fSwap k = x),
        ((fiberEquiv fSwap X.dims x).symm (idx₁ x) ⟨k, hk⟩).1 =
          ((fiberEquiv fSwap X.dims y).symm (idx₁ y) ⟨k, hk.trans hxy⟩).1 := by
      rintro x _ rfl _ _; rfl
    have hXeq : (fun s => (finProdFinEquiv.symm (idx₂0 s)).1) =
        (relabelIdxEquiv fSwap X.dims).symm idx₁ := by
      funext s
      apply Fin.ext
      by_cases hsa : a = s
      · rcases hsa with rfl
        have h1' := ((relabelIdxEquiv fSwap X.dims).symm idx₁ a).2
        rw [hidx₂0_a, Equiv.symm_apply_apply]; dsimp only []; omega
      · have hsa' : s ≠ a := Ne.symm hsa
        by_cases hsb : b = s
        · rcases hsb with rfl
          rw [hidx₂0_b, Equiv.symm_apply_apply]
          dsimp only [c_a, Fin.val_cast, getCoord, relabelIdxEquiv, Equiv.coe_fn_symm_mk]
          have hfa : fSwap a = b := Equiv.swap_apply_left a b
          have hfb : fSwap b = a := Equiv.swap_apply_right a b
          exact (hfib_val_congr (u := ⟨fSwap a, Equiv.swap_apply_self a b a⟩)
            (v := ⟨b, hfb⟩) (Subtype.ext hfa)).trans (hfib_base_congr hfb.symm b hfb)
        · have hsb' : s ≠ b := Ne.symm hsb
          have hs_eq : idx₂0 s = finProdFinEquiv (⟨(getCoord s (idx₁ s)).1, by
              have hlt := (getCoord s (idx₁ s)).2
              have hfs : X.dims (fSwap s) = X.dims s :=
                congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa' hsb')
              omega⟩, ⟨0, by rw [hEd_o s hsa' hsb']; omega⟩) := by
            dsimp only [idx₂0]; rw [dif_neg hsa', dif_neg hsb']
          rw [hs_eq, Equiv.symm_apply_apply]
          dsimp only [getCoord, relabelIdxEquiv, Equiv.coe_fn_symm_mk]
          have hfs : fSwap s = s := Equiv.swap_apply_of_ne_of_ne hsa' hsb'
          exact (hfib_val_congr (u := ⟨fSwap s, Equiv.swap_apply_self a b s⟩)
            (v := ⟨s, hfs⟩) (Subtype.ext hfs)).trans (hfib_base_congr hfs.symm s hfs)
    change (X.entry _ * (edge (K := K) a b q).entry _) * _ = _
    rw [hM1, hed1, mul_one, mul_one, hXeq]
  · intro idx₂ _ hne
    have hed_eval : ∀ g : ∀ s : Fin d, Fin ((edge (K := K) a b q).dims s),
        (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
      unfold edge; rw [if_neg hab]; intro g; rfl
    have hidx₂0_a : idx₂0 a = finProdFinEquiv (⟨0, hXa_pos⟩, ⟨c_a.1, by rw [hEd_a]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_pos rfl]
    have hidx₂0_b : idx₂0 b = finProdFinEquiv (⟨c_a.1, c_a.2⟩, ⟨c_a.1, by rw [hEd_b]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_neg hba, dif_pos rfl]
    by_cases hed0 : (edge (K := K) a b q).entry (fun s => (finProdFinEquiv.symm (idx₂ s)).2) = 0
    · change (X.entry _ * _) * _ = 0
      rw [hed0, mul_zero, zero_mul]
    · have hed_eq : ((finProdFinEquiv.symm (idx₂ a)).2).1 = ((finProdFinEquiv.symm (idx₂ b)).2).1 := by
        rw [hed_eval] at hed0
        by_contra h; exact hed0 (if_neg h)
      have hex : ∃ s, idx₂ s ≠ idx₂0 s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      by_cases hsa : a = s₀
      · rcases hsa with rfl
        have hne2 : (getCoord a (idx₁ a)).1 ≠ ((finProdFinEquiv.symm (idx₂ a)).2).1 := by
          intro heq
          apply hs₀
          apply finProdFinEquiv.symm.injective
          rw [hidx₂0_a, Equiv.symm_apply_apply]
          apply Prod.ext
          · apply Fin.ext; have := (finProdFinEquiv.symm (idx₂ a)).1.2; dsimp only []; omega
          · apply Fin.ext; dsimp only [c_a, Fin.val_cast]; omega
        have hMa0 : M a (idx₁ a) (idx₂ a) = 0 := by
          dsimp only [M]; rw [dif_pos rfl, if_neg hne2]
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hMa0, mul_zero]
      · have hsa' : s₀ ≠ a := Ne.symm hsa
        by_cases hsb : b = s₀
        · rcases hsb with rfl
          by_cases heqa : (getCoord a (idx₁ a)).1 = ((finProdFinEquiv.symm (idx₂ a)).2).1
          · have hne_b : ((finProdFinEquiv.symm (idx₂ b)).1).1 ≠ ((finProdFinEquiv.symm (idx₂ b)).2).1 := by
              intro heqb
              apply hs₀
              apply finProdFinEquiv.symm.injective
              rw [hidx₂0_b, Equiv.symm_apply_apply]
              apply Prod.ext <;> (apply Fin.ext; dsimp only [c_a, Fin.val_cast]; omega)
            have hMb0 : M b (idx₁ b) (idx₂ b) = 0 := by
              dsimp only [M]; rw [dif_neg hba, dif_pos rfl, if_neg hne_b]
            rw [Finset.prod_eq_zero (Finset.mem_univ b) hMb0, mul_zero]
          · have hMa0 : M a (idx₁ a) (idx₂ a) = 0 := by
              dsimp only [M]; rw [dif_pos rfl, if_neg heqa]
            rw [Finset.prod_eq_zero (Finset.mem_univ a) hMa0, mul_zero]
        · have hsb' : s₀ ≠ b := Ne.symm hsb
          have hne_o : (getCoord s₀ (idx₁ s₀)).1 ≠ ((finProdFinEquiv.symm (idx₂ s₀)).1).1 := by
            intro heq
            apply hs₀
            apply finProdFinEquiv.symm.injective
            have hs_eq : idx₂0 s₀ = finProdFinEquiv (⟨(getCoord s₀ (idx₁ s₀)).1, by
                have hlt := (getCoord s₀ (idx₁ s₀)).2
                have hfs : X.dims (fSwap s₀) = X.dims s₀ :=
                  congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa' hsb')
                omega⟩, ⟨0, by rw [hEd_o s₀ hsa' hsb']; omega⟩) := by
              dsimp only [idx₂0]; rw [dif_neg hsa', dif_neg hsb']
            rw [hs_eq, Equiv.symm_apply_apply]
            apply Prod.ext
            · apply Fin.ext; dsimp only []; omega
            · apply Fin.ext
              have hlt := (finProdFinEquiv.symm (idx₂ s₀)).2.2
              have h1 := hEd_o s₀ hsa' hsb'
              dsimp only []
              omega
          have hMs0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
            dsimp only [M]; rw [dif_neg hsa', dif_neg hsb', if_neg hne_o]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hMs0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₂0) h

end CoordObj

/-- Axioms for a valued field `(K, ν, tPow)` as produced by `laurent_lift_and_star`. -/
private structure VField (K : Type) [Field K] where
  ν : K → WithTop ℚ
  tPow : ℚ → K
  ν_zero : ν 0 = ⊤
  ν_eq_top_iff : ∀ x, ν x = ⊤ ↔ x = 0
  ν_mul : ∀ x y, ν (x * y) = ν x + ν y
  ν_add : ∀ x y, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q

namespace VField

variable {K : Type} [Field K] (V : VField K)

/-- Valuation ring `O = { x : K | 0 ≤ ν x }`. -/
@[reducible] private def O : Set K := { x : K | (0 : WithTop ℚ) ≤ V.ν x }

private lemma zero_mem_O : (0 : K) ∈ V.O := by simp [O, V.ν_zero]

private lemma ν_one : V.ν 1 = 0 := by
  have hne : V.ν (1 : K) ≠ ⊤ := fun h => one_ne_zero ((V.ν_eq_top_iff 1).mp h)
  cases h : V.ν (1 : K) with
  | top => exact absurd h hne
  | coe q =>
    have hmul := V.ν_mul 1 1
    rw [one_mul, h] at hmul
    have hq : q = q + q := WithTop.coe_injective (by simpa [WithTop.coe_add] using hmul)
    have hq0 : q = 0 := by linarith
    simp [hq0]

private lemma one_mem_O : (1 : K) ∈ V.O := by simp [O, V.ν_one]

private lemma add_mem_O {a b : K} (ha : a ∈ V.O) (hb : b ∈ V.O) : a + b ∈ V.O :=
  le_trans (le_min ha hb) (V.ν_add a b)

private lemma mul_mem_O {a b : K} (ha : a ∈ V.O) (hb : b ∈ V.O) : a * b ∈ V.O := by
  change (0 : WithTop ℚ) ≤ V.ν (a * b)
  rw [V.ν_mul]
  exact add_nonneg ha hb

private lemma ν_eq_coe_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ q : ℚ, V.ν a = ↑q := by
  have hne : V.ν a ≠ ⊤ := fun h => ha ((V.ν_eq_top_iff a).mp h)
  cases h : V.ν a with
  | top => exact absurd h hne
  | coe q => exact ⟨q, rfl⟩

end VField

/-- A valued price of positive scale `D > 0` on `d` sites over a valued field `V : VField K`. -/
private structure ValuedPrice {K : Type} [Field K] (V : VField K) (D : ℝ) (d : ℕ) where
  val : CoordObj K d → ℝ
  mono : ∀ {X Y : CoordObj K d}, X.NeZero → CoordObj.ORestrict V.O X Y → val X ≤ val Y
  kron_add : ∀ {X Y : CoordObj K d}, X.NeZero → Y.NeZero →
    val (CoordObj.kron X Y) = val X + val Y
  direct_add : ∀ {X Y : CoordObj K d}, X.NeZero → Y.NeZero →
    val (CoordObj.add X Y) = D * Real.log (Real.exp (val X / D) + Real.exp (val Y / D))
  diag_val : ∀ q : ℕ, 0 < q → val (CoordObj.diag q) = D * Real.log (q : ℝ)
  smul_val : ∀ (a : K) (q : ℚ), V.ν a = ↑q → ∀ {X : CoordObj K d}, X.NeZero →
    val (CoordObj.smul a X) = val X - (q : ℝ)

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma val_congr_oIso (P : ValuedPrice V D d) {X Y : CoordObj K d}
    (hX : X.NeZero) (hY : Y.NeZero) (h : CoordObj.OIso V.O X Y) : P.val X = P.val Y :=
  le_antisymm (P.mono hX h.1) (P.mono hY h.2)

private lemma val_one (P : ValuedPrice V D d) : P.val CoordObj.one = 0 := by
  have heq : (CoordObj.one : CoordObj K d) = CoordObj.diag 1 := by
    dsimp only [CoordObj.one, CoordObj.diag]
    congr 1; funext idx
    simp [CoordObj.diagCoord, Fin.eq_zero]
  rw [heq, P.diag_val 1 Nat.one_pos, Nat.cast_one, Real.log_one, mul_zero]

private lemma val_kronPow (P : ValuedPrice V D d) {X : CoordObj K d} (hX : X.NeZero) (n : ℕ) :
    P.val (CoordObj.kronPow X n) = (n : ℝ) * P.val X := by
  induction n with
  | zero =>
    have heq : CoordObj.kronPow X 0 = CoordObj.one := by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hdims : (fun s : Fin d => X.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hdims; rfl
    rw [heq, P.val_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hpow_ne : ∀ m, (CoordObj.kronPow X m).NeZero := by
      intro m; induction m with
      | zero => exact ⟨fun _ => 0, one_ne_zero⟩
      | succ m ihm =>
        obtain ⟨idx₁, h₁⟩ := ihm
        obtain ⟨idx₂, h₂⟩ := hX
        exact ⟨fun s => finProdFinEquiv (idx₁ s, idx₂ s), by
          change CoordObj.kronPowCoord X.entry m _ * X.entry _ ≠ 0
          simp only [Equiv.symm_apply_apply]
          exact mul_ne_zero h₁ h₂⟩
    have heq : CoordObj.kronPow X (n + 1) = CoordObj.kron (CoordObj.kronPow X n) X := rfl
    rw [heq, P.kron_add (hpow_ne n) hX, ih, Nat.cast_add, Nat.cast_one]; ring

/-- `MME.TensorObj.oneObj` is isomorphic to `coordTensor K (fun _ => 1) (fun _ => 1)`. -/
private lemma coordTensor_one_iso {K : Type} [Field K] {d : ℕ} :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => 1)) := by
  let e : ∀ s : Fin d, K ≃ₗ[K] finSpace K (fun _ => 1) s := fun _ =>
    { toFun := fun x _ => x
      invFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap)
      (tprod K (s := fun _ : Fin d => K) fun _ => (1 : K)) =
    ∑ idx : ∀ _ : Fin d, Fin 1, (1 : K) • tprod K (s := finSpace K (fun _ => 1))
      (fun s => Pi.single (idx s) (1 : K))
  rw [PiTensorProduct.map_tprod]
  symm
  rw [Finset.sum_eq_single (fun _ : Fin d => (0 : Fin 1))]
  · rw [one_smul]; congr 1; funext s; funext i; rw [Fin.eq_zero i]; simp [e]
  · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `kron (coordTensor n₁ c₁) (coordTensor n₂ c₂) ≅ coordTensor (n₁ * n₂) (kronCoord c₁ c₂)`. -/
private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) (CoordObj.kronCoord c₁ c₂)) := by
  let b₁ : ∀ s : Fin d, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) :=
    fun s => Pi.basisFun K (Fin (n₁ s))
  let b₂ : ∀ s : Fin d, Module.Basis (Fin (n₂ s)) K (finSpace K n₂ s) :=
    fun s => Pi.basisFun K (Fin (n₂ s))
  let b12 : ∀ s : Fin d, Module.Basis (Fin (n₁ s) × Fin (n₂ s)) K
      (finSpace K n₁ s ⊗[K] finSpace K n₂ s) :=
    fun s => (b₁ s).tensorProduct (b₂ s)
  let e : ∀ s : Fin d, (finSpace K n₁ s ⊗[K] finSpace K n₂ s) ≃ₗ[K]
      finSpace K (fun s => n₁ s * n₂ s) s :=
    fun s => (b12 s).equivFun.trans (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)
  have he_tmul : ∀ s (i : Fin (n₁ s)) (j : Fin (n₂ s)),
      e s (Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K)) =
        Pi.single (finProdFinEquiv (i, j)) (1 : K) := fun s i j => by
    ext k
    have hb₁ : Pi.single i (1 : K) = b₁ s i := (Pi.basisFun_apply K (Fin (n₁ s)) i).symm
    have hb₂ : Pi.single j (1 : K) = b₂ s j := (Pi.basisFun_apply K (Fin (n₂ s)) j).symm
    rw [hb₁, hb₂]
    change (b12 s).repr (b₁ s i ⊗ₜ[K] b₂ s j) (finProdFinEquiv.symm k) =
      (Pi.single (M := fun _ => K) (finProdFinEquiv (i, j)) (1 : K)) k
    rw [show b₁ s i ⊗ₜ[K] b₂ s j = b12 s (i, j) from (Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j).symm,
      Module.Basis.repr_self, Finsupp.single_apply]
    change (if (i, j) = finProdFinEquiv.symm k then (1 : K) else 0) =
      (Pi.single (M := fun _ => K) (finProdFinEquiv (i, j)) (1 : K)) k
    by_cases h : k = finProdFinEquiv (i, j)
    · subst h; simp
    · have h' : (i, j) ≠ finProdFinEquiv.symm k := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg h']
      exact (Pi.single_eq_of_ne (M := fun _ => K) h (1 : K)).symm
  have hinter : ∀ (v : ∀ s, finSpace K n₁ s) (w : ∀ s, finSpace K n₂ s),
      MME.interchange (tprod K v) (tprod K w) = tprod K (fun s => v s ⊗ₜ[K] w s) := fun v w => by
    show (MME.interchange (tprod K v)) (tprod K w) = _
    unfold MME.interchange
    rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  let t₁ : PiTensorProduct K (finSpace K n₁) :=
    ∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))
  let t₂ : PiTensorProduct K (finSpace K n₂) :=
    ∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap) (MME.interchange t₁ t₂) =
    ∑ idx, CoordObj.kronCoord c₁ c₂ idx •
      tprod K (s := finSpace K (fun s => n₁ s * n₂ s)) (fun s => Pi.single (idx s) (1 : K))
  dsimp only [t₁, t₂]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hinter,
    PiTensorProduct.map_tprod]
  let eIdx : ((∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s))) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun idx => (fun s => (finProdFinEquiv.symm (idx s)).1,
        fun s => (finProdFinEquiv.symm (idx s)).2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun s => by simp) (funext fun s => by simp)
      right_inv := fun idx => funext fun s => finProdFinEquiv.apply_symm_apply _ }
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eIdx _ _ fun ⟨idx₁, idx₂⟩ => ?_
  rw [smul_smul, mul_comm (c₂ idx₂)]
  have hcoord : CoordObj.kronCoord c₁ c₂ (eIdx (idx₁, idx₂)) = c₁ idx₁ * c₂ idx₂ := by
    simp [CoordObj.kronCoord, eIdx]
  rw [hcoord]
  congr 1; congr 1; funext s
  exact he_tmul s (idx₁ s) (idx₂ s)

/-- `add (coordTensor n₁ c₁) (coordTensor n₂ c₂) ≅ coordTensor (n₁ + n₂) (addCoord c₁ c₂)`. -/
private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) (CoordObj.addCoord c₁ c₂)) := by
  let e : ∀ s : Fin d, (finSpace K n₁ s × finSpace K n₂ s) ≃ₗ[K]
      finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun p i =>
        if h : i.1 < n₁ s then p.1 ⟨i.1, h⟩
        else p.2 ⟨i.1 - n₁ s, by have hi := i.2; dsimp only [] at hi; omega⟩
      invFun := fun f =>
        (fun i => f ⟨i.1, by have hi := i.2; dsimp only []; omega⟩,
         fun j => f ⟨n₁ s + j.1, by have hj := j.2; dsimp only []; omega⟩)
      map_add' := fun p q => funext fun i => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := fun r p => funext fun i => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; split_ifs <;> rfl
      left_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun i => by dsimp only []; rw [dif_pos i.2])
        (funext fun j => by
          dsimp only []
          have hge : ¬ n₁ s + j.1 < n₁ s := by omega
          rw [dif_neg hge]; congr 1; apply Fin.ext; simp)
      right_inv := fun f => funext fun i => by
        dsimp only []
        by_cases h : i.1 < n₁ s
        · rw [dif_pos h]
        · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only []; omega }
  have he_inl : ∀ s (i : Fin (n₁ s)),
      e s (Pi.single i (1 : K), 0) = Pi.single (⟨i.1, by have := i.2; omega⟩ : Fin (n₁ s + n₂ s)) (1 : K) := by
    intro s i; funext k; dsimp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 < n₁ s
    · rw [dif_pos hk, Pi.single_apply, Pi.single_apply]
      by_cases hEq : k.1 = i.1
      · rw [if_pos (Fin.ext hEq), if_pos (Fin.ext hEq)]
      · rw [if_neg (fun h => hEq (congrArg Fin.val h)), if_neg (fun h => hEq (congrArg Fin.val h))]
    · rw [dif_neg hk, Pi.zero_apply, Pi.single_apply, if_neg]
      intro h; have hv := congrArg Fin.val h; have hi := i.2; dsimp only [] at hv; omega
  have he_inr : ∀ s (j : Fin (n₂ s)),
      e s (0, Pi.single j (1 : K)) = Pi.single (⟨n₁ s + j.1, by have := j.2; omega⟩ : Fin (n₁ s + n₂ s)) (1 : K) := by
    intro s j; funext k; dsimp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 < n₁ s
    · rw [dif_pos hk, Pi.zero_apply, Pi.single_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp only [] at this; omega
    · rw [dif_neg hk, Pi.single_apply, Pi.single_apply]
      by_cases hEq : k.1 = n₁ s + j.1
      · rw [if_pos (Fin.ext (by dsimp only []; omega)), if_pos (Fin.ext hEq)]
      · rw [if_neg (fun h => hEq (by have := congrArg Fin.val h; dsimp only [] at this; omega)),
          if_neg (fun h => hEq (congrArg Fin.val h))]
  let t₁ : PiTensorProduct K (finSpace K n₁) :=
    ∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))
  let t₂ : PiTensorProduct K (finSpace K n₂) :=
    ∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap)
      (PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) t₁ +
       PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) t₂) =
    ∑ idx, CoordObj.addCoord c₁ c₂ idx •
      tprod K (s := finSpace K (fun s => n₁ s + n₂ s)) (fun s => Pi.single (idx s) (1 : K))
  dsimp only [t₁, t₂]
  rw [map_add]
  simp only [map_sum, map_smul, PiTensorProduct.map_tprod, LinearMap.inl_apply, LinearMap.inr_apply]
  let emb₁ : (∀ s, Fin (n₁ s)) → (∀ s, Fin (n₁ s + n₂ s)) :=
    fun a s => ⟨(a s).1, by have := (a s).2; omega⟩
  let emb₂ : (∀ s, Fin (n₂ s)) → (∀ s, Fin (n₁ s + n₂ s)) :=
    fun b s => ⟨n₁ s + (b s).1, by have := (b s).2; omega⟩
  have hemb₁_inj : Function.Injective emb₁ := fun a b h => funext fun s =>
    Fin.ext (congrArg (fun f => (f s).1) h)
  have hemb₂_inj : Function.Injective emb₂ := fun a b h => funext fun s =>
    Fin.ext (by have := congrArg (fun f => (f s).1) h; dsimp only [emb₂] at this; omega)
  have hdisj : Disjoint (Finset.univ.image emb₁) (Finset.univ.image emb₂) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have h0 := congrArg (fun f => (f ⟨0, hd⟩).1) hb
    have ha := (a ⟨0, hd⟩).2
    dsimp only [emb₁, emb₂] at h0; omega
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb₁ ∪ Finset.univ.image emb₂) (Finset.subset_univ _)]
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hemb₁_inj h),
      Finset.sum_image (fun a _ b _ h => hemb₂_inj h)]
    congr 1
    · refine Finset.sum_congr rfl fun idx₁ _ => ?_
      have h1a : ∀ s, (emb₁ idx₁ s).1 < n₁ s := fun s => (idx₁ s).2
      simp only [CoordObj.addCoord, dif_pos h1a, emb₁]
      congr 1; congr 1; funext s; exact (he_inl s (idx₁ s)).symm
    · refine Finset.sum_congr rfl fun idx₂ _ => ?_
      have h1a : ¬ ∀ s, (emb₂ idx₂ s).1 < n₁ s := fun hall => by
        have := hall ⟨0, hd⟩; dsimp only [emb₂] at this; omega
      have h2a : ∀ s, n₁ s ≤ (emb₂ idx₂ s).1 := fun s => Nat.le_add_right _ _
      simp only [CoordObj.addCoord, dif_neg h1a, dif_pos h2a, emb₂]
      congr 1
      · congr 1; funext s; apply Fin.ext; simp
      · congr 1; funext s; exact (he_inr s (idx₂ s)).symm
  · intro idx _ hnot
    rw [Finset.mem_union, not_or] at hnot
    have h0 : CoordObj.addCoord c₁ c₂ idx = 0 := by
      dsimp only [CoordObj.addCoord]
      split_ifs with h1a h2a
      · exfalso; exact hnot.1 (Finset.mem_image.mpr ⟨fun s => ⟨(idx s).1, h1a s⟩, Finset.mem_univ _,
          funext fun s => Fin.ext rfl⟩)
      · exfalso; exact hnot.2 (Finset.mem_image.mpr ⟨fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2a s; omega⟩,
          Finset.mem_univ _, funext fun s => Fin.ext (by dsimp only [emb₂]; have := h2a s; omega)⟩)
      · rfl
    rw [h0, zero_smul]

/-- Restrict a `ValuedPrice V D d` over `K` to an ordinary `ScalePrice F d hd` along `ι : F →+* K`
whenever `ι a ∈ V.O` for all `a : F`. -/
private noncomputable def restrictToF {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d) :
    ScalePrice F d hd := by
  let SP := MME.TensorQ.tensorStrassen F d hd
  let toCoord (X : MME.TensorObj F d) : CoordObj K d :=
    let h := exists_coordTensor_iso X
    ⟨h.choose, fun idx => ι (h.choose_spec.choose idx)⟩
  have htoCoord_iso : ∀ X : MME.TensorObj F d,
      MME.TensorObj.Isomorphic X (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose) :=
    fun X => (exists_coordTensor_iso X).choose_spec.choose_spec.2
  have htoCoord_ne : ∀ {X : MME.TensorObj F d}, X.t ≠ 0 → (toCoord X).NeZero := fun {X} hX => by
    have hc_ne : (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose).t ≠ 0 := by
      intro h0; apply hX
      obtain ⟨f, hf⟩ := (htoCoord_iso X).1
      rw [h0, map_zero] at hf; exact hf.symm
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff _ _).mp hc_ne
    exact ⟨idx, by change ι _ ≠ 0; exact (map_ne_zero ι).mpr hidx⟩
  have htoCoord_mono : ∀ {X Y : MME.TensorObj F d},
      MME.TensorObj.Restrict X Y → CoordObj.ORestrict V.O (toCoord X) (toCoord Y) := by
    intro X Y hXY
    have hR : MME.TensorObj.Restrict
        (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose)
        (coordTensor F (toCoord Y).dims (exists_coordTensor_iso Y).choose_spec.choose) :=
      MME.TensorObj.Restrict.trans (htoCoord_iso X).2 (MME.TensorObj.Restrict.trans hXY (htoCoord_iso Y).1)
    obtain ⟨M, hM⟩ := (coordTensor_restrict_iff _ _).mp hR
    refine ⟨fun s i j => ι (M s i j), fun s i j => hιO _, fun idx₁ => ?_⟩
    change ι _ = _
    rw [hM idx₁, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [map_mul, map_prod]
  let evalObj (X : MME.TensorObj F d) : ℝ :=
    if X.t = 0 then 0 else Real.exp (P.val (toCoord X) / D)
  have heval_mono : ∀ {X Y : MME.TensorObj F d}, MME.TensorObj.Restrict X Y → evalObj X ≤ evalObj Y := by
    intro X Y hXY
    dsimp only [evalObj]
    by_cases hX : X.t = 0
    · rw [if_pos hX]; split_ifs; exact le_rfl; exact le_of_lt (Real.exp_pos _)
    · have hY : Y.t ≠ 0 := fun h0 => by
        obtain ⟨f, hf⟩ := hXY; rw [h0, map_zero] at hf; exact hX hf.symm
      rw [if_neg hX, if_neg hY]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (P.mono (htoCoord_ne hX) (htoCoord_mono hXY)) (le_of_lt hD))
  have heval_iso : ∀ {X Y : MME.TensorObj F d}, MME.TensorObj.Isomorphic X Y → evalObj X = evalObj Y :=
    fun h => le_antisymm (heval_mono h.1) (heval_mono h.2)
  have heval_coord : ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
      evalObj (coordTensor F n c) = Real.exp (P.val ⟨n, fun idx => ι (c idx)⟩ / D) := by
    intro n c hc
    have hne : (coordTensor F n c).t ≠ 0 := (coordTensor_ne_zero_iff n c).mpr hc
    dsimp only [evalObj]; rw [if_neg hne]
    congr 1; congr 1
    have h1 := (coordTensor_restrict_iff _ _).mp (htoCoord_iso (coordTensor F n c)).1
    have h2 := (coordTensor_restrict_iff _ _).mp (htoCoord_iso (coordTensor F n c)).2
    have hO1 : CoordObj.ORestrict V.O ⟨n, fun idx => ι (c idx)⟩ (toCoord (coordTensor F n c)) := by
      obtain ⟨M, hM⟩ := h1
      refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
      change ι (c idx₁) = _; rw [hM idx₁, map_sum]
      exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
    have hO2 : CoordObj.ORestrict V.O (toCoord (coordTensor F n c)) ⟨n, fun idx => ι (c idx)⟩ := by
      obtain ⟨M, hM⟩ := h2
      refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
      change ι _ = _; rw [hM idx₁, map_sum]
      exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
    obtain ⟨idx, hidx⟩ := hc
    exact P.val_congr_oIso (htoCoord_ne hne) ⟨idx, (map_ne_zero ι).mpr hidx⟩ ⟨hO2, hO1⟩
  let φ_fun : MME.TensorQ F d → ℝ :=
    Quotient.lift evalObj (fun _ _ h => heval_iso h)
  have hφ_mono : ∀ {a b : MME.TensorQ F d}, SP.le a b → φ_fun a ≤ φ_fun b := by
    intro a b hab
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    exact heval_mono hab
  have hφ_zero : φ_fun 0 = 0 := by
    change evalObj MME.TensorObj.zeroObj = 0; simp [evalObj, MME.TensorObj.zeroObj]
  have hφ_one : φ_fun 1 = 1 := by
    change evalObj MME.TensorObj.oneObj = 1
    rw [heval_iso coordTensor_one_iso, heval_coord (fun _ => 1) (fun _ => 1) ⟨fun _ => 0, one_ne_zero⟩]
    have heq : (⟨fun _ => 1, fun _ => ι (1 : F)⟩ : CoordObj K d) = CoordObj.one := by
      simp [CoordObj.one]
    rw [heq, P.val_one, zero_div, Real.exp_zero]
  have hφ_mul : ∀ a b : MME.TensorQ F d, φ_fun (a * b) = φ_fun a * φ_fun b := by
    intro a b
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    change evalObj (MME.TensorObj.kron X Y) = evalObj X * evalObj Y
    by_cases hX : X.t = 0
    · have hXY : (MME.TensorObj.kron X Y).t = 0 := by
        rw [← toQ_eq_zero_iff hd, ← MME.TensorQ.toQ_mul, (toQ_eq_zero_iff hd X).mpr hX, zero_mul]
      simp [evalObj, hX, hXY]
    · by_cases hY : Y.t = 0
      · have hXY : (MME.TensorObj.kron X Y).t = 0 := by
          rw [← toQ_eq_zero_iff hd, ← MME.TensorQ.toQ_mul, (toQ_eq_zero_iff hd Y).mpr hY, mul_zero]
        simp [evalObj, hY, hXY]
      · obtain ⟨n₁, c₁, _, h₁⟩ := exists_coordTensor_iso X
        obtain ⟨n₂, c₂, _, h₂⟩ := exists_coordTensor_iso Y
        have hc₁ : ∃ idx, c₁ idx ≠ 0 := (coordTensor_ne_zero_iff n₁ c₁).mp (by
          intro h0; apply hX; obtain ⟨f, hf⟩ := h₁.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc₂ : ∃ idx, c₂ idx ≠ 0 := (coordTensor_ne_zero_iff n₂ c₂).mp (by
          intro h0; apply hY; obtain ⟨f, hf⟩ := h₂.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc12 : ∃ idx, CoordObj.kronCoord c₁ c₂ idx ≠ 0 := by
          obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
          exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
            simp [CoordObj.kronCoord, mul_ne_zero hi₁ hi₂]⟩
        rw [heval_iso h₁, heval_iso h₂,
          heval_iso ((MME.TensorQ.mul_respects_iso h₁ h₂).trans (coordTensor_kron_iso c₁ c₂)),
          heval_coord _ _ hc₁, heval_coord _ _ hc₂, heval_coord _ _ hc12]
        have hKeq : (⟨fun s => n₁ s * n₂ s, fun idx => ι (CoordObj.kronCoord c₁ c₂ idx)⟩ : CoordObj K d) =
            CoordObj.kron ⟨n₁, fun idx => ι (c₁ idx)⟩ ⟨n₂, fun idx => ι (c₂ idx)⟩ := by
          congr 1; funext idx; simp [CoordObj.kronCoord]
        obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
        rw [hKeq, P.kron_add ⟨i₁, (map_ne_zero ι).mpr hi₁⟩ ⟨i₂, (map_ne_zero ι).mpr hi₂⟩,
          add_div, Real.exp_add]
  have hφ_add : ∀ a b : MME.TensorQ F d, φ_fun (a + b) = φ_fun a + φ_fun b := by
    intro a b
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    change evalObj (MME.TensorObj.add X Y) = evalObj X + evalObj Y
    by_cases hX : X.t = 0
    · have hQ : MME.TensorQ.toQ (MME.TensorObj.add X Y) = MME.TensorQ.toQ Y := by
        rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd X).mpr hX, zero_add]
      rw [heval_iso (Quotient.exact hQ)]
      simp [evalObj, hX]
    · by_cases hY : Y.t = 0
      · have hQ : MME.TensorQ.toQ (MME.TensorObj.add X Y) = MME.TensorQ.toQ X := by
          rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd Y).mpr hY, add_zero]
        rw [heval_iso (Quotient.exact hQ)]
        simp [evalObj, hY]
      · obtain ⟨n₁, c₁, _, h₁⟩ := exists_coordTensor_iso X
        obtain ⟨n₂, c₂, _, h₂⟩ := exists_coordTensor_iso Y
        have hc₁ : ∃ idx, c₁ idx ≠ 0 := (coordTensor_ne_zero_iff n₁ c₁).mp (by
          intro h0; apply hX; obtain ⟨f, hf⟩ := h₁.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc₂ : ∃ idx, c₂ idx ≠ 0 := (coordTensor_ne_zero_iff n₂ c₂).mp (by
          intro h0; apply hY; obtain ⟨f, hf⟩ := h₂.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc12 : ∃ idx, CoordObj.addCoord c₁ c₂ idx ≠ 0 := by
          obtain ⟨i₁, hi₁⟩ := hc₁
          refine ⟨fun s => ⟨(i₁ s).1, by have := (i₁ s).2; omega⟩, ?_⟩
          have hlt : ∀ s, (⟨(i₁ s).1, by have := (i₁ s).2; omega⟩ : Fin (n₁ s + n₂ s)).1 < n₁ s :=
            fun s => (i₁ s).2
          simp only [CoordObj.addCoord, dif_pos hlt]; exact hi₁
        rw [heval_iso h₁, heval_iso h₂,
          heval_iso ((MME.TensorQ.add_respects_iso h₁ h₂).trans (coordTensor_add_iso (by omega) c₁ c₂)),
          heval_coord _ _ hc₁, heval_coord _ _ hc₂, heval_coord _ _ hc12]
        have hKeq : (⟨fun s => n₁ s + n₂ s, fun idx => ι (CoordObj.addCoord c₁ c₂ idx)⟩ : CoordObj K d) =
            CoordObj.add ⟨n₁, fun idx => ι (c₁ idx)⟩ ⟨n₂, fun idx => ι (c₂ idx)⟩ := by
          congr 1; funext idx; dsimp only [CoordObj.addCoord]; split_ifs <;> simp
        obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
        rw [hKeq, P.direct_add ⟨i₁, (map_ne_zero ι).mpr hi₁⟩ ⟨i₂, (map_ne_zero ι).mpr hi₂⟩,
          mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)]
  exact ⟨D, hD,
    { toRingHom :=
        { toFun := φ_fun
          map_zero' := hφ_zero
          map_one' := hφ_one
          map_add' := hφ_add
          map_mul' := hφ_mul }
      monotone' := hφ_mono }⟩

/-- Evaluation of `restrictToF` on a nonzero `coordTensor F n c` equals `P.val (ι ∘ c)`. -/
private lemma restrictToF_eval_coord {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d)
    (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F) (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (P.restrictToF ι hιO hD hd)) (coordTensor F n c) =
      P.val ⟨n, fun idx => ι (c idx)⟩ := by
  have hne : (coordTensor F n c).t ≠ 0 := (coordTensor_ne_zero_iff n c).mpr hc
  simp only [Price.eval, restrictToF]
  change D * Real.log (if (coordTensor F n c).t = 0 then 0 else Real.exp _) = _
  rw [if_neg hne, Real.log_exp, mul_div_cancel₀ _ (ne_of_gt hD)]
  have h1 := (coordTensor_restrict_iff _ _).mp
    (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.1
  have h2 := (coordTensor_restrict_iff _ _).mp
    (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.2
  let X' : CoordObj K d := ⟨(exists_coordTensor_iso (coordTensor F n c)).choose,
    fun idx => ι ((exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose idx)⟩
  have hO1 : CoordObj.ORestrict V.O ⟨n, fun idx => ι (c idx)⟩ X' := by
    obtain ⟨M, hM⟩ := h1
    refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
    change ι (c idx₁) = _; rw [hM idx₁, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
  have hO2 : CoordObj.ORestrict V.O X' ⟨n, fun idx => ι (c idx)⟩ := by
    obtain ⟨M, hM⟩ := h2
    refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
    change ι _ = _; rw [hM idx₁, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
  have hX'_ne : X'.NeZero := by
    have ht : (coordTensor F (exists_coordTensor_iso (coordTensor F n c)).choose
        (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose).t ≠ 0 := by
      intro h0; apply hne
      obtain ⟨f, hf⟩ := (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.1
      rw [h0, map_zero] at hf; exact hf.symm
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff _ _).mp ht
    exact ⟨idx, (map_ne_zero ι).mpr hidx⟩
  obtain ⟨idx, hidx⟩ := hc
  exact P.val_congr_oIso hX'_ne ⟨idx, (map_ne_zero ι).mpr hidx⟩ ⟨hO2, hO1⟩

/-! ### Section 2c: Valued-price lower extension functional `betaVal` and concave support -/

/-- `ValuedPrice` extension predicate: `Q` on `d + m` sites extends `P` on `d` sites. -/
private def Extends {m : ℕ} (P : ValuedPrice V D d) (Q : ValuedPrice V D (d + m)) : Prop :=
  ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel (Fin.castAdd m) X) = P.val X

/-- Lower extension functional `β_P(X)` for a valued price `P : ValuedPrice V D d`. -/
private noncomputable def betaVal {m : ℕ} (P : ValuedPrice V D d) (X : CoordObj K (d + m)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
    (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
    r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }

private lemma kron_neZero {X Y : CoordObj K d} (hX : X.NeZero) (hY : Y.NeZero) :
    (CoordObj.kron X Y).NeZero := by
  obtain ⟨i₁, h₁⟩ := hX; obtain ⟨i₂, h₂⟩ := hY
  exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
    change X.entry _ * Y.entry _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩

private lemma kronPow_neZero {X : CoordObj K d} (hX : X.NeZero) (n : ℕ) :
    (CoordObj.kronPow X n).NeZero := by
  induction n with
  | zero => exact ⟨fun _ => 0, one_ne_zero⟩
  | succ n ih => exact kron_neZero ih hX

private lemma smul_neZero {a : K} (ha : a ≠ 0) {X : CoordObj K d} (hX : X.NeZero) :
    (CoordObj.smul a X).NeZero := by
  obtain ⟨idx, hidx⟩ := hX; exact ⟨idx, mul_ne_zero ha hidx⟩

private lemma add_neZero_left {X Y : CoordObj K d} (hX : X.NeZero) :
    (CoordObj.add X Y).NeZero := by
  obtain ⟨i₁, h₁⟩ := hX
  refine ⟨fun s => ⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩, ?_⟩
  change CoordObj.addCoord X.entry Y.entry _ ≠ 0
  have hlt : ∀ s, (⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩ :
      Fin (X.dims s + Y.dims s)).1 < X.dims s := fun s => (i₁ s).2
  dsimp only [CoordObj.addCoord]; rw [dif_pos hlt]; exact h₁


private lemma diag_neZero {q : ℕ} (hq : 0 < q) : (CoordObj.diag (K := K) (d := d) q).NeZero :=
  ⟨fun _ => ⟨0, hq⟩, by simp [CoordObj.diag, CoordObj.diagCoord]⟩

/-- Coordinate closure at a nonzero entry `idx₀` yields a nonzero closed tensor with entry `X.entry idx₀`. -/
private lemma exists_O_close_at_entry {m : ℕ} (X : CoordObj K (d + m))
    (idx₀ : ∀ s : Fin (d + m), Fin (X.dims s)) :
    ∃ ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j)) → K,
      (∀ j i, ξ j i ∈ V.O) ∧
      (CoordObj.close X ξ).entry (fun i => idx₀ (Fin.castAdd m i)) = X.entry idx₀ := by
  let ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j)) → K :=
    fun j i => if i = idx₀ (Fin.natAdd d j) then 1 else 0
  refine ⟨ξ, fun j i => by dsimp only [ξ]; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
  change ∑ idx_m, X.entry (Fin.addCases (motive := fun s => Fin (X.dims s))
      (fun i => idx₀ (Fin.castAdd m i)) idx_m) * ∏ r, ξ r (idx_m r) = X.entry idx₀
  rw [Finset.sum_eq_single (fun r => idx₀ (Fin.natAdd d r))]
  · have hprod1 : (∏ r : Fin m, ξ r (idx₀ (Fin.natAdd d r))) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [ξ]
    rw [hprod1, mul_one]
    congr 1; funext s
    exact Fin.addCases (motive := fun s =>
        Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => idx₀ (Fin.castAdd m i)) (fun r => idx₀ (Fin.natAdd d r)) s = idx₀ s)
      (fun i => by simp) (fun r => by simp) s
  · intro idx_m _ hne
    have hex : ∃ r, idx_m r ≠ idx₀ (Fin.natAdd d r) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [ξ, hr₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


private lemma betaVal_set_nonempty (P : ValuedPrice V D d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }.Nonempty := by
  obtain ⟨idx₀, hidx₀⟩ := kronPow_neZero hX 1
  obtain ⟨ξ, hξO, hξeq⟩ := exists_O_close_at_entry (V := V) (CoordObj.kronPow X 1) idx₀
  exact ⟨_, 1, Nat.one_pos, ξ, hξO, ⟨fun i => idx₀ (Fin.castAdd m i), by rw [hξeq]; exact hidx₀⟩, rfl⟩



end ValuedPrice

namespace CoordObj

@[reducible] private def kronFold {K : Type} [CommSemiring K] {d : ℕ} (q : ℕ)
    (A : Fin q → CoordObj K d) : CoordObj K d :=
  Fin.foldl q (fun acc r => kron acc (A r)) one

end CoordObj

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma oIso_trans {A B C : CoordObj K d}
    (h1 : CoordObj.OIso V.O A B) (h2 : CoordObj.OIso V.O B C) :
    CoordObj.OIso V.O A C :=
  ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
   CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) h2.2 h1.2⟩

private lemma oIso_refl (A : CoordObj K d) : CoordObj.OIso V.O A A :=
  ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A,
   CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A⟩

private lemma oIso_symm {A B : CoordObj K d} (h : CoordObj.OIso V.O A B) :
    CoordObj.OIso V.O B A := ⟨h.2, h.1⟩

private lemma oIso_kron {A₁ B₁ A₂ B₂ : CoordObj K d}
    (h1 : CoordObj.OIso V.O A₁ B₁) (h2 : CoordObj.OIso V.O A₂ B₂) :
    CoordObj.OIso V.O (CoordObj.kron A₁ A₂) (CoordObj.kron B₁ B₂) :=
  ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
   CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.2 h2.2⟩


private lemma neZero_of_oRestrict {A B : CoordObj K d}
    (hA : A.NeZero) (hAB : CoordObj.ORestrict V.O A B) : B.NeZero := by
  obtain ⟨idx₁, hidx₁⟩ := hA
  obtain ⟨M, _, hM⟩ := hAB
  by_contra hall; push Not at hall
  apply hidx₁; rw [hM idx₁]
  exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]

private lemma oRestrict_smul {a : K} {A B : CoordObj K d}
    (hAB : CoordObj.ORestrict V.O A B) :
    CoordObj.ORestrict V.O (CoordObj.smul a A) (CoordObj.smul a B) := by
  obtain ⟨M, hMO, hM⟩ := hAB
  refine ⟨M, hMO, fun idx₁ => ?_⟩
  change a * A.entry idx₁ = ∑ idx₂, (a * B.entry idx₂) * ∏ s, M s (idx₁ s) (idx₂ s)
  rw [hM idx₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


private lemma kronFold_neZero {q : ℕ} {A : Fin q → CoordObj K d}
    (hA : ∀ i, (A i).NeZero) : (CoordObj.kronFold q A).NeZero := by
  induction q with
  | zero => exact ⟨fun _ => (0 : Fin 1), one_ne_zero⟩
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last]
    exact kron_neZero (ih fun i => hA i.castSucc) (hA (Fin.last q))

private lemma val_kronFold (P : ValuedPrice V D d) {q : ℕ} {A : Fin q → CoordObj K d}
    (hA : ∀ i, (A i).NeZero) :
    P.val (CoordObj.kronFold q A) = ∑ i : Fin q, P.val (A i) := by
  induction q with
  | zero =>
    rw [CoordObj.kronFold, Fin.foldl_zero, Fin.sum_univ_zero]
    have h1 : (CoordObj.one : CoordObj K d) = CoordObj.diag 1 := by
      dsimp only [CoordObj.one, CoordObj.diag]; congr 1; funext idx
      simp [CoordObj.diagCoord, Fin.eq_zero]
    rw [h1, P.diag_val 1 Nat.one_pos]; simp
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      P.kron_add (kronFold_neZero fun i => hA i.castSucc) (hA (Fin.last q)),
      ih fun i => hA i.castSucc]


private lemma oIso_relabel_castAdd_padRight {d m : ℕ} (X : CoordObj K d) :
    let dims_r : Fin (d + m) → ℕ := Fin.addCases X.dims (fun _ => 1)
    let ent_r : (∀ s : Fin (d + m), Fin (dims_r s)) → K :=
      fun idx => X.entry (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
    CoordObj.OIso V.O (CoordObj.relabel (Fin.castAdd m) X) ⟨dims_r, ent_r⟩ := by
  intro dims_r ent_r
  let e_fib (j : Fin (d + m)) : (∀ k : { k : Fin d // Fin.castAdd m k = j }, Fin (X.dims k.1)) ≃ Fin (dims_r j) :=
    Fin.addCases (motive := fun j => (∀ k : { k : Fin d // Fin.castAdd m k = j }, Fin (X.dims k.1)) ≃ Fin (dims_r j))
      (fun i =>
        { toFun := fun g => Fin.cast (by dsimp only [dims_r]; rw [Fin.addCases_left]) (g ⟨i, rfl⟩)
          invFun := fun y k => Fin.cast (by rw [Fin.castAdd_injective d m k.2]; dsimp only [dims_r]; rw [Fin.addCases_left]) y
          left_inv := fun g => funext fun ⟨k, hk⟩ => by
            have hk' : k = i := Fin.castAdd_injective d m hk
            subst hk'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      (fun r =>
        { toFun := fun _ => Fin.cast (by dsimp only [dims_r]; rw [Fin.addCases_right]) (0 : Fin 1)
          invFun := fun _ ⟨k, hk⟩ => False.elim (by have := congrArg Fin.val hk; simp at this; omega)
          left_inv := fun g => funext fun ⟨k, hk⟩ => False.elim (by have := congrArg Fin.val hk; simp at this; omega)
          right_inv := fun y => by
            apply Fin.ext
            have hlt : y.1 < 1 := by simpa [dims_r, Fin.addCases_right] using y.2
            simp [Nat.lt_one_iff.mp hlt] })
      j
  let e (j : Fin (d + m)) : Fin ((CoordObj.relabel (Fin.castAdd m) X).dims j) ≃ Fin (dims_r j) :=
    (CoordObj.fiberEquiv (Fin.castAdd m) X.dims j).symm.trans (e_fib j)
  refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e (fun idx => ?_)
  change X.entry ((CoordObj.relabelIdxEquiv (Fin.castAdd m) X.dims).symm idx) =
    X.entry (fun i => Fin.cast (Fin.addCases_left i) (e (Fin.castAdd m i) (idx (Fin.castAdd m i))))
  congr 1; funext i
  apply Fin.ext
  change ((CoordObj.relabelIdxEquiv (Fin.castAdd m) X.dims).symm idx i).1 =
    (e (Fin.castAdd m i) (idx (Fin.castAdd m i))).1
  dsimp only [e, Equiv.trans_apply, e_fib]
  rw [Fin.addCases_left]
  rfl

end ValuedPrice




/-- Exact type of the `hBusProp` hypothesis from `busemann_convexity`. -/
private abbrev BusPropType (F : Type) [Field F] : Prop :=
  (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
      (a b z z' : Fin d) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    P.dist a z = t * P.dist a b →
    P.dist z b = (1 - t) * P.dist a b →
    P.dist a z' = t * P.dist a b →
    P.dist z' b = (1 - t) * P.dist a b →
    P.dist z z' = 0) ∧
  (∀ {d k : ℕ} (hd : 1 < d)
      (w : Fin k → ℝ) (H₀ : Price F (d + 1) (by omega))
      (H_e : Fin k → Price F (d + 1) (by omega)),
    (∀ e : Fin k, 0 ≤ w e) →
    (∀ X : MME.TensorObj F d, X.t ≠ 0 →
      H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
        ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
    (∃ a b : Fin d,
      let a' : Fin (d + 1) := Fin.castAdd 1 a
      let b' : Fin (d + 1) := Fin.castAdd 1 b
      let y : Fin (d + 1) := Fin.last d
      H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
      (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
      (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
    ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
      H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
  (∀ {d m : ℕ} (hd : 1 < d) (P : Price F d hd)
      (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
    (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
    (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
      P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
    (∀ x : Fin m → Bool, 0 ≤ μ x) →
    (∑ x : Fin m → Bool, μ x) = 1 →
    (∀ r : Fin m,
      (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
    ∀ T : MME.TensorObj F m, T.t ≠ 0 →
      P.eval (relabelObj F z T) ≤
        ∑ x : Fin m → Bool,
          μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
  (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
  (∀ (S₀ : Type)
      (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
    (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
        (x : Fin d' → S₀) (T : MME.TensorObj F d),
      T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
    ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
      ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
        T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
  (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
    ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
      (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
      (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j))


private noncomputable def fD (D r : ℝ) : ℝ :=
  D * Real.log (1 + Real.exp (r * Real.log 2 / D))

private noncomputable def cD (D : ℝ) : ℝ :=
  (Real.log 2) ^ 2 / (40 * D)

private lemma cD_pos {D : ℝ} (hD : 0 < D) : 0 < cD D := by
  dsimp only [cD]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity


namespace CoordObj

variable {K : Type}


private lemma oIso_relabel_comp [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ d₃ : ℕ}
    (f : Fin d₁ → Fin d₂) (g : Fin d₂ → Fin d₃) (X : CoordObj K d₁) :
    OIso O (relabel g (relabel f X)) (relabel (g ∘ f) X) := by
  let e : ∀ k : Fin d₃, Fin ((relabel g (relabel f X)).dims k) ≃ Fin ((relabel (g ∘ f) X).dims k) :=
    fun k =>
      { toFun := fun t =>
          fiberEquiv (g ∘ f) X.dims k fun ⟨i, hi⟩ =>
            (fiberEquiv f X.dims (f i)).symm
              ((fiberEquiv g (relabel f X).dims k).symm t ⟨f i, hi⟩) ⟨i, rfl⟩
        invFun := fun u =>
          fiberEquiv g (relabel f X).dims k fun ⟨j, hj⟩ =>
            fiberEquiv f X.dims j fun ⟨i, hi⟩ =>
              (fiberEquiv (g ∘ f) X.dims k).symm u ⟨i, by change g (f i) = k; rw [hi, hj]⟩
        left_inv := fun t => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv g (relabel f X).dims k).apply_symm_apply t]
          simp only [Equiv.symm_apply_apply]; congr 1; funext ⟨j, hj⟩
          conv_rhs => rw [← (fiberEquiv f X.dims j).apply_symm_apply ((fiberEquiv g (relabel f X).dims k).symm t ⟨j, hj⟩)]
          congr 1; funext ⟨i, hi⟩
          have hgen : ∀ (j' : Fin d₂) (h1 : f i = j') (h2 : g j' = k),
              (fiberEquiv f X.dims j').symm ((fiberEquiv g (relabel f X).dims k).symm t ⟨j', h2⟩) ⟨i, h1⟩ =
              (fiberEquiv f X.dims (f i)).symm ((fiberEquiv g (relabel f X).dims k).symm t ⟨f i, h1.symm ▸ h2⟩) ⟨i, rfl⟩ := by
            rintro _ rfl _; rfl
          exact (hgen j hi hj).symm
        right_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv (g ∘ f) X.dims k).apply_symm_apply u]
          simp only [Equiv.symm_apply_apply] }
  refine oIso_of_modeEquivs h0 h1 e fun idx => ?_
  change X.entry ((relabelIdxEquiv f X.dims).symm ((relabelIdxEquiv g (relabel f X).dims).symm idx)) =
    X.entry ((relabelIdxEquiv (g ∘ f) X.dims).symm (fun k => e k (idx k)))
  congr 1; funext i
  dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]; rfl

/-- Any `O`-valued tensor with dimension `1` outside a single site `s₀` and at least one entry `= 1`
is `O`-isomorphic to `one`. -/
private lemma oIso_one_of_single_site [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d : ℕ} (hd : 0 < d)
    (X : CoordObj K d) (s₀ : Fin d) (hdim1 : ∀ s, s ≠ s₀ → X.dims s = 1)
    (hO : ∀ idx, X.entry idx ∈ O) (idx₀ : ∀ s, Fin (X.dims s)) (hidx₀ : X.entry idx₀ = 1) :
    OIso O X one := by
  refine ⟨?_, oRestrict_one_of_unit h0 h1 hd h1 (by rw [hidx₀, mul_one])⟩
  have hpos : ∀ s, s ≠ s₀ → 0 < X.dims s := fun s hs => by rw [hdim1 s hs]; exact Nat.one_pos
  let mkIdx : Fin (X.dims s₀) → (∀ s : Fin d, Fin (X.dims s)) := fun i s =>
    if hs : s = s₀ then Fin.cast (congrArg X.dims hs.symm) i else ⟨0, hpos s hs⟩
  let M : ∀ s : Fin d, Fin (X.dims s) → Fin 1 → K := fun s i _ =>
    if hs : s = s₀ then X.entry (mkIdx (Fin.cast (congrArg X.dims hs) i)) else 1
  refine ⟨M, fun s i _ => by dsimp only [M]; split_ifs; exact hO _; exact h1, fun idx => ?_⟩
  change X.entry idx = ∑ idx₂ : ∀ _ : Fin d, Fin 1, (1 : K) * ∏ s, M s (idx s) (idx₂ s)
  rw [Finset.sum_eq_single (fun _ : Fin d => (0 : Fin 1))]
  · rw [one_mul, Finset.prod_eq_single s₀]
    · dsimp only [M]; rw [dif_pos rfl]
      congr 1; funext s; dsimp only [mkIdx]
      by_cases hs : s = s₀
      · subst hs; simp
      · rw [dif_neg hs]; apply Fin.ext; have := (idx s).2; have := hdim1 s hs; omega
    · intro s _ hs; dsimp only [M]; rw [dif_neg hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro idx₂ _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx₂ s))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `relabel f (edge a b q)` when `f a = f b` (`q > 0`) is `O`-isomorphic to `one`. -/
private lemma oIso_relabel_edge_eq [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    (f : Fin d₁ → Fin d₂) {a b : Fin d₁} (hfab : f a = f b) {q : ℕ} (hq : 0 < q) :
    OIso O (relabel f (edge a b q)) one := by
  have hdim1 : ∀ s : Fin d₂, s ≠ f a → (relabel f (edge a b q)).dims s = 1 := fun s hs => by
    change ∏ i : { i : Fin d₁ // f i = s }, (edge (K := K) a b q).dims i.1 = 1
    refine Finset.prod_eq_one fun ⟨i, hi⟩ _ => ?_
    by_cases hab : a = b
    · rw [edge, if_pos hab]
    · rw [edge, if_neg hab]; dsimp only []
      rw [if_neg]
      rintro (hia | hib)
      · exact hs (by rw [← hia, hi])
      · exact hs (by rw [hfab, ← hib, hi])
  have hO : ∀ idx, (relabel f (edge (K := K) a b q)).entry idx ∈ O := fun idx => by
    change (edge (K := K) a b q).entry _ ∈ O
    by_cases hab : a = b
    · have heq : ∀ g, (edge (K := K) a b q).entry g = 1 := by unfold edge; rw [if_pos hab]; intro g; rfl
      rw [heq]; exact h1
    · have heq : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
        unfold edge; rw [if_neg hab]; intro g; rfl
      rw [heq]; split_ifs <;> assumption
  have hpos : ∀ s : Fin d₁, 0 < (edge (K := K) a b q).dims s := fun s => by
    by_cases hab : a = b
    · dsimp only [edge]; rw [if_pos hab]; exact Nat.one_pos
    · dsimp only [edge]; rw [if_neg hab]; dsimp only []; split_ifs <;> omega
  let idx₀ : ∀ s : Fin d₁, Fin ((edge (K := K) a b q).dims s) := fun s => ⟨0, hpos s⟩
  have hidx₀ : (relabel f (edge (K := K) a b q)).entry (relabelIdxEquiv f _ idx₀) = 1 := by
    change (edge (K := K) a b q).entry ((relabelIdxEquiv f _).symm (relabelIdxEquiv f _ idx₀)) = 1
    rw [Equiv.symm_apply_apply]
    by_cases hab : a = b
    · have heq : ∀ g, (edge (K := K) a b q).entry g = 1 := by unfold edge; rw [if_pos hab]; intro g; rfl
      exact heq idx₀
    · have heq : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
        unfold edge; rw [if_neg hab]; intro g; rfl
      rw [heq]; dsimp only [idx₀]; simp
  exact oIso_one_of_single_site h0 h1 hd₂ (relabel f (edge a b q)) (f a) hdim1 hO _ hidx₀

/-- `relabel f (edge a b q)` when `f a ≠ f b` is `O`-isomorphic to `edge (f a) (f b) q`. -/
private lemma oIso_relabel_edge_ne [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) {a b : Fin d₁} (hfab : f a ≠ f b) (q : ℕ) :
    OIso O (relabel f (edge a b q)) (edge (f a) (f b) q) := by
  have hab : a ≠ b := fun h => hfab (congrArg f h)
  have hdim_ed1 : ∀ s : Fin d₁, (edge (K := K) a b q).dims s = if s = a ∨ s = b then q else 1 := fun s => by
    dsimp only [edge]; rw [if_neg hab]
  have hdim_ed2 : ∀ t : Fin d₂, (edge (K := K) (f a) (f b) q).dims t = if t = f a ∨ t = f b then q else 1 := fun t => by
    dsimp only [edge]; rw [if_neg hfab]
  let e : ∀ t : Fin d₂, Fin ((relabel f (edge (K := K) a b q)).dims t) ≃
      Fin ((edge (K := K) (f a) (f b) q).dims t) := fun t =>
    if hta : t = f a then
      { toFun := fun u =>
          Fin.cast (by rw [hdim_ed1 a, if_pos (Or.inl rfl), hdim_ed2 t, if_pos (Or.inl hta)])
            ((fiberEquiv f _ t).symm u ⟨a, hta.symm⟩)
        invFun := fun v =>
          fiberEquiv f _ t fun ⟨i, hi⟩ =>
            if hia : i = a then
              Fin.cast (by rw [hdim_ed2 t, if_pos (Or.inl hta), hdim_ed1 i, if_pos (Or.inl hia)]) v
            else
              ⟨0, by
                have hib : i ≠ b := fun h => hfab (hta.symm.trans (hi.symm.trans (congrArg f h)))
                rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]; exact Nat.one_pos⟩
        left_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv f _ t).apply_symm_apply u]
          congr 1; funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · rw [dif_neg hia]; apply Fin.ext
            have hib : i ≠ b := fun h => hfab (hta.symm.trans (hi.symm.trans (congrArg f h)))
            have hdim_i : (edge (K := K) a b q).dims i = 1 := by rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]
            have hlt : ((fiberEquiv f _ t).symm u ⟨i, hi⟩).1 < 1 := by
              rw [← hdim_i]; exact ((fiberEquiv f _ t).symm u ⟨i, hi⟩).2
            dsimp only []; omega
        right_inv := fun v => by simp }
    else if htb : t = f b then
      { toFun := fun u =>
          Fin.cast (by rw [hdim_ed1 b, if_pos (Or.inr rfl), hdim_ed2 t, if_pos (Or.inr htb)])
            ((fiberEquiv f _ t).symm u ⟨b, htb.symm⟩)
        invFun := fun v =>
          fiberEquiv f _ t fun ⟨i, hi⟩ =>
            if hib : i = b then
              Fin.cast (by rw [hdim_ed2 t, if_pos (Or.inr htb), hdim_ed1 i, if_pos (Or.inr hib)]) v
            else
              ⟨0, by
                have hia : i ≠ a := fun h => hta (hi.symm.trans (congrArg f h))
                rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]; exact Nat.one_pos⟩
        left_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv f _ t).apply_symm_apply u]
          congr 1; funext ⟨i, hi⟩
          by_cases hib : i = b
          · subst hib; simp
          · rw [dif_neg hib]; apply Fin.ext
            have hia : i ≠ a := fun h => hta (hi.symm.trans (congrArg f h))
            have hdim_i : (edge (K := K) a b q).dims i = 1 := by rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]
            have hlt : ((fiberEquiv f _ t).symm u ⟨i, hi⟩).1 < 1 := by
              rw [← hdim_i]; exact ((fiberEquiv f _ t).symm u ⟨i, hi⟩).2
            dsimp only []; omega
        right_inv := fun v => by simp }
    else
      have h1 : (relabel f (edge (K := K) a b q)).dims t = 1 := by
        change ∏ i : { i : Fin d₁ // f i = t }, (edge (K := K) a b q).dims i.1 = 1
        refine Finset.prod_eq_one fun ⟨i, hi⟩ _ => ?_
        rw [hdim_ed1 i, if_neg]
        rintro (rfl | rfl); exact hta hi.symm; exact htb hi.symm
      have h2 : (edge (K := K) (f a) (f b) q).dims t = 1 := by
        rw [hdim_ed2 t, if_neg (not_or.mpr ⟨hta, htb⟩)]
      (finCongr h1).trans (finCongr h2).symm
  refine oIso_of_modeEquivs h0 h1 e fun idx => ?_
  change (edge (K := K) a b q).entry ((relabelIdxEquiv f _).symm idx) =
    (edge (K := K) (f a) (f b) q).entry (fun t => e t (idx t))
  have hed1 : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
    unfold edge; rw [if_neg hab]; intro g; rfl
  have hed2 : ∀ g, (edge (K := K) (f a) (f b) q).entry g = if (g (f a)).1 = (g (f b)).1 then 1 else 0 := by
    unfold edge; rw [if_neg hfab]; intro g; rfl
  rw [hed1, hed2]
  have hval_a : (e (f a) (idx (f a))).1 = ((relabelIdxEquiv f (edge (K := K) a b q).dims).symm idx a).1 := by
    dsimp only [e]; rw [dif_pos rfl]; rfl
  have hval_b : (e (f b) (idx (f b))).1 = ((relabelIdxEquiv f (edge (K := K) a b q).dims).symm idx b).1 := by
    dsimp only [e]; rw [dif_neg hfab.symm, dif_pos rfl]; rfl
  simp only [hval_a, hval_b]

end CoordObj

/-- `relabelObj F f (coordTensor F X.dims X.entry) ≅ coordTensor F (CoordObj.relabel f X).dims ...`. -/
private lemma coordTensor_relabel_iso {F : Type} [Field F] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) (X : CoordObj F d₁) :
    MME.TensorObj.Isomorphic
      (relabelObj F f (coordTensor F X.dims X.entry))
      (coordTensor F (CoordObj.relabel f X).dims (CoordObj.relabel f X).entry) := by
  let b : ∀ j : Fin d₂, Module.Basis (∀ i : { i : Fin d₁ // f i = j }, Fin (X.dims i.1)) F
      (PiTensorProduct F (fun i : { i : Fin d₁ // f i = j } => finSpace F X.dims i.1)) :=
    fun j => Basis.piTensorProduct (fun i => Pi.basisFun F (Fin (X.dims i.1)))
  let e : ∀ j : Fin d₂,
      (relabelObj F f (coordTensor F X.dims X.entry)).V j ≃ₗ[F]
        finSpace F (CoordObj.relabel f X).dims j :=
    fun j => (b j).equivFun.trans (LinearEquiv.funCongrLeft F F (CoordObj.fiberEquiv f X.dims j).symm)
  have he_tprod : ∀ (j : Fin d₂) (g : ∀ i : { i : Fin d₁ // f i = j }, Fin (X.dims i.1)),
      e j (tprod F (fun i => Pi.single (g i) (1 : F))) =
        Pi.single (CoordObj.fiberEquiv f X.dims j g) (1 : F) := fun j g => by
    ext k
    have htp : tprod F (s := fun i : { i : Fin d₁ // f i = j } => finSpace F X.dims i.1)
        (fun i => Pi.single (g i) (1 : F)) = b j g := by
      change _ = Basis.piTensorProduct (fun i => Pi.basisFun F (Fin (X.dims i.1))) g
      rw [Basis.piTensorProduct_apply]; congr 1; funext i; exact (Pi.basisFun_apply F _ (g i)).symm
    change (b j).repr (tprod F (fun i => Pi.single (g i) (1 : F)))
        ((CoordObj.fiberEquiv f X.dims j).symm k) =
      (Pi.single (M := fun _ => F) (CoordObj.fiberEquiv f X.dims j g) (1 : F)) k
    rw [htp, Module.Basis.repr_self, Finsupp.single_apply]
    change (if g = (CoordObj.fiberEquiv f X.dims j).symm k then (1 : F) else 0) = _
    by_cases h : k = CoordObj.fiberEquiv f X.dims j g
    · subst h; simp
    · have h' : g ≠ (CoordObj.fiberEquiv f X.dims j).symm k :=
        fun heq => h (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg h']; exact (Pi.single_eq_of_ne (M := fun _ => F) h (1 : F)).symm
  refine iso_of_equivs e ?_
  let L : PiTensorProduct F (finSpace F X.dims) →ₗ[F]
      PiTensorProduct F (finSpace F (CoordObj.relabel f X).dims) :=
    (PiTensorProduct.map (fun j => (e j).toLinearMap)).comp
      (PiTensorProduct.lift (relabelMultilinear F f (coordTensor F X.dims X.entry)))
  show L (∑ idx, X.entry idx • tprod F (s := finSpace F X.dims) (fun s => Pi.single (idx s) (1 : F))) =
    ∑ idx₂, (CoordObj.relabel f X).entry idx₂ •
      tprod F (s := finSpace F (CoordObj.relabel f X).dims) (fun j => Pi.single (idx₂ j) (1 : F))
  rw [map_sum]
  refine Fintype.sum_equiv (CoordObj.relabelIdxEquiv f X.dims) _ _ fun idx => ?_
  have hentry : (CoordObj.relabel f X).entry (CoordObj.relabelIdxEquiv f X.dims idx) = X.entry idx := by
    simp
  rw [hentry, map_smul]; congr 1
  let T₀ := coordTensor F X.dims X.entry
  let _ := T₀.acg; let _ := T₀.mod
  have hstep : (PiTensorProduct.lift (relabelMultilinear F f T₀))
      (tprod F (s := T₀.V) (fun s => (Pi.single (idx s) (1 : F) : T₀.V s))) =
      tprod F (fun j => tprod F (fun i : { i : Fin d₁ // f i = j } => (Pi.single (idx i.1) (1 : F) : T₀.V i.1))) :=
    PiTensorProduct.lift.tprod _
  have hstep' : L (tprod F (s := finSpace F X.dims) (fun s => Pi.single (idx s) (1 : F))) =
      PiTensorProduct.map (fun j => (e j).toLinearMap)
        (tprod F (s := (relabelObj F f T₀).V) (fun j => tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) :=
    congrArg (PiTensorProduct.map fun j => (e j).toLinearMap) hstep
  have hstep2 : PiTensorProduct.map (fun j => (e j).toLinearMap)
      (tprod F (s := (relabelObj F f T₀).V) (fun j => tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) =
      tprod F (s := finSpace F (CoordObj.relabel f X).dims)
        (fun j => (e j).toLinearMap (tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) :=
    PiTensorProduct.map_tprod _ _
  exact hstep'.trans (hstep2.trans (by congr 1; funext j; exact he_tprod j (fun i => idx i.1)))

/-- `edgeObj F d a b q` is isomorphic to `coordTensor F` of `CoordObj.edge a b q`. -/
private lemma edgeObj_iso_coordTensor {F : Type} [Field F] {d : ℕ} (a b : Fin d) (q : ℕ) :
    MME.TensorObj.Isomorphic (edgeObj F d a b q)
      (coordTensor F (CoordObj.edge (K := F) a b q).dims (CoordObj.edge (K := F) a b q).entry) := by
  by_cases hab : a = b
  · subst hab
    have h1 : edgeObj F d a a q = MME.TensorObj.oneObj := by simp [edgeObj]
    have h2 : CoordObj.edge (K := F) a a q = CoordObj.one := by simp [CoordObj.edge, CoordObj.one]
    rw [h1, h2]; exact ValuedPrice.coordTensor_one_iso
  · have hEq : edgeObj F d a b q =
        coordTensor F (CoordObj.edge (K := F) a b q).dims (CoordObj.edge (K := F) a b q).entry := by
      dsimp only [edgeObj, CoordObj.edge, coordTensor, mkFinObj]
      rw [dif_neg hab, if_neg hab]
      congr 1
      let dims : Fin d → ℕ := fun s => if s = a ∨ s = b then q else 1
      let emb : Fin q → (∀ s : Fin d, Fin (dims s)) := fun k s =>
        if hs : s = a ∨ s = b then ⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩
        else ⟨0, by simp only [dims, if_neg hs]; omega⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h => by
        have := congrArg (fun g => (g a).1) h
        simp only [emb, dif_pos (Or.inl rfl)] at this; exact Fin.ext this
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image fun k₁ _ k₂ _ h => hemb_inj h]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hEq_ab : (emb k a).1 = (emb k b).1 := by simp [emb]
        dsimp only []
        rw [if_pos hEq_ab, one_smul]
        congr 1; funext s; dsimp only [emb]; split_ifs <;> rfl
      · intro idx _ hnot
        have hne : (idx a).1 ≠ (idx b).1 := by
          intro heq
          apply hnot
          have ha_lt : (idx a).1 < q := by
            have := (idx a).2; simp only [dims, if_pos (Or.inl rfl)] at this; exact this
          refine Finset.mem_image.mpr ⟨⟨(idx a).1, ha_lt⟩, Finset.mem_univ _, funext fun s => ?_⟩
          dsimp only [emb]
          by_cases hsa : s = a
          · subst hsa; rw [dif_pos (Or.inl rfl)]
          · by_cases hsb : s = b
            · subst hsb; rw [dif_pos (Or.inr rfl)]; exact Fin.ext heq
            · rw [dif_neg (not_or.mpr ⟨hsa, hsb⟩)]
              have hds : dims s = 1 := by dsimp only [dims]; rw [if_neg (not_or.mpr ⟨hsa, hsb⟩)]
              have hlt : (idx s).1 < dims s := (idx s).2
              exact Fin.ext (by omega)
        dsimp only []; rw [if_neg hne, zero_smul]
    rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩

private lemma edge_neZero_any {K : Type} [Field K] {d : ℕ} (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    (CoordObj.edge (K := K) a b q).NeZero := by
  by_cases hab : a = b
  · rw [CoordObj.edge, if_pos hab]; exact ⟨fun _ => 0, one_ne_zero⟩
  · rw [CoordObj.edge, if_neg hab]
    exact ⟨fun s => ⟨0, by dsimp only []; split_ifs <;> omega⟩, by simp⟩

/-- If `P'` agrees with `P ∘ relabelObj f`, then `P'.dist a b = P.dist (f a) (f b)`. -/
private lemma price_relabel_dist {F : Type} [Field F] {d₁ d₂ : ℕ} {hd₁ : 1 < d₁} {hd₂ : 1 < d₂}
    (P : Price F d₂ hd₂) (f : Fin d₁ → Fin d₂) (P' : Price F d₁ hd₁)
    (hagree : ∀ X : MME.TensorObj F d₁, X.t ≠ 0 → P'.eval X = P.eval (relabelObj F f X))
    (a b : Fin d₁) : P'.dist a b = P.dist (f a) (f b) := by
  have hed_ne : (edgeObj F d₁ a b 2).t ≠ 0 := by
    intro h0
    have hiso := edgeObj_iso_coordTensor (F := F) a b 2
    obtain ⟨g, hg⟩ := hiso.2
    rw [h0, map_zero] at hg
    exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) a b (by omega : 0 < 2)) hg.symm
  dsimp only [Price.dist]
  rw [hagree (edgeObj F d₁ a b 2) hed_ne]
  congr 1
  have h1 : MME.TensorObj.Isomorphic (relabelObj F f (edgeObj F d₁ a b 2))
      (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
        (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry) := by
    have map_rel : ∀ {A B : MME.TensorObj F d₁}, MME.TensorObj.Restrict A B →
        MME.TensorObj.Restrict (relabelObj F f A) (relabelObj F f B) := by
      intro A B ⟨φ, hφ⟩
      let _ := A.acg; let _ := A.mod; let _ := B.acg; let _ := B.mod
      refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1), ?_⟩
      show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1))
          (PiTensorProduct.lift (relabelMultilinear F f B) B.t) =
        PiTensorProduct.lift (relabelMultilinear F f A) A.t
      rw [← hφ]
      have heq_lin :
          (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1))).comp
            (PiTensorProduct.lift (relabelMultilinear F f B)) =
          (PiTensorProduct.lift (relabelMultilinear F f A)).comp (PiTensorProduct.map φ) := by
        apply PiTensorProduct.ext; ext v
        simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
      exact LinearMap.congr_fun heq_lin B.t
    have hiso := edgeObj_iso_coordTensor (F := F) a b 2
    exact ⟨MME.TensorObj.Restrict.trans (map_rel hiso.1) (coordTensor_relabel_iso f _).1,
           MME.TensorObj.Restrict.trans (coordTensor_relabel_iso f _).2 (map_rel hiso.2)⟩
  have h2 : MME.TensorObj.Isomorphic
      (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
        (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
      (edgeObj F d₂ (f a) (f b) 2) := by
    by_cases hfab : f a = f b
    · have ho := CoordObj.oIso_relabel_edge_eq (K := F) (O := Set.univ) trivial trivial (by omega) f hfab (by omega : 0 < 2)
      have h12 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
            (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
          (coordTensor F (CoordObj.one : CoordObj F d₂).dims (CoordObj.one : CoordObj F d₂).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      have h3 : edgeObj F d₂ (f a) (f b) 2 = MME.TensorObj.oneObj := by simp [edgeObj, hfab]
      rw [h3]
      exact ⟨MME.TensorObj.Restrict.trans h12.1 ValuedPrice.coordTensor_one_iso.2,
             MME.TensorObj.Restrict.trans ValuedPrice.coordTensor_one_iso.1 h12.2⟩
    · have ho := CoordObj.oIso_relabel_edge_ne (K := F) (O := Set.univ) trivial trivial f hfab 2
      have h12 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
            (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
          (coordTensor F (CoordObj.edge (K := F) (f a) (f b) 2).dims
            (CoordObj.edge (K := F) (f a) (f b) 2).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      exact ⟨MME.TensorObj.Restrict.trans h12.1 (edgeObj_iso_coordTensor (F := F) (f a) (f b) 2).2,
             MME.TensorObj.Restrict.trans (edgeObj_iso_coordTensor (F := F) (f a) (f b) 2).1 h12.2⟩
  exact price_eval_congr_iso P ⟨MME.TensorObj.Restrict.trans h1.1 h2.1, MME.TensorObj.Restrict.trans h2.2 h1.2⟩

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma edge_neZero (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    (CoordObj.edge (K := K) a b q).NeZero := edge_neZero_any a b hq

/-- `P.val (CoordObj.edge a b q) = (some (P.restrictToF ...)).dist a b * Real.log q`. -/
private lemma val_edge_eq_dist {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d)
    (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    P.val (CoordObj.edge a b q) =
      Price.dist (some (P.restrictToF ι hιO hD hd)) a b * Real.log (q : ℝ) := by
  have h1 := (price_basics.2.2.1 F hd (some (P.restrictToF ι hιO hD hd))).2.2.2.2.2 a b q hq
  rw [← h1]
  have hiso := edgeObj_iso_coordTensor (F := F) a b q
  have hcF : ∃ idx, (CoordObj.edge (K := F) a b q).entry idx ≠ 0 := edge_neZero_any (K := F) a b hq
  rw [price_eval_congr_iso _ hiso, P.restrictToF_eval_coord ι hιO hD hd _ _ hcF]
  congr 1
  by_cases hab : a = b
  · rw [CoordObj.edge, if_pos hab, CoordObj.edge, if_pos hab]
    congr 1; funext _; simp
  · rw [CoordObj.edge, if_neg hab, CoordObj.edge, if_neg hab]
    dsimp only []; congr 1; funext idx; split_ifs <;> simp

private lemma snoc_castAdd1 {α : Type} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
    Fin.snoc (α := fun _ => α) f x (Fin.castAdd 1 i) = f i := Fin.snoc_castSucc (α := fun _ => α) x f i

private lemma snoc_last_val {α : Type} {n : ℕ} (f : Fin n → α) (x : α) :
    Fin.snoc (α := fun _ => α) f x (Fin.last n) = x := Fin.snoc_last (α := fun _ => α) x f

/-- General `Extends` along any injective `emb_d : Fin d → Fin n`:
placing `one ⊕ edge o y 2` via `Fin.snoc emb_d y` has value `fD D (d_{P_F}(emb_d o, y))`. -/
private lemma val_relabel_add_edge_gen {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d)
    (pVal : ValuedPrice V D d) {n : ℕ} (hn : 1 < n) (P : ValuedPrice V D n)
    (emb_d : Fin d → Fin n) (hExt : ∀ X : CoordObj K d, X.NeZero → P.val (CoordObj.relabel emb_d X) = pVal.val X)
    (o : Fin d) (y : Fin n) :
    let emb : Fin (d + 1) → Fin n := Fin.snoc emb_d y
    P.val (CoordObj.relabel emb (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))) =
      fD D (Price.dist (some (P.restrictToF ι hιO hD hn)) (emb_d o) y) := by
  intro emb
  let P_F : ScalePrice F n hn := P.restrictToF ι hιO hD hn
  obtain ⟨P', hP'_le, hP'_eq⟩ := price_basics.2.2.2.1 F hn (by omega : 1 < d + 1) emb (some P_F)
  -- Show `P'.scale = D` by testing `diagObj F d 2` embedded via `Fin.castAdd 1`
  have hP'_ge : D ≤ P'.scale := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiag_le : CoordObj.ORestrict (Set.univ : Set F)
        (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))
        (CoordObj.diag (K := F) (d := d + 1) 2) := by
      have hcl : CoordObj.close (CoordObj.diag (K := F) (d := d + 1) 2) (fun _ _ => (1 : F)) =
          CoordObj.diag (K := F) (d := d) 2 := by
        dsimp only [CoordObj.close, CoordObj.diag]
        congr 1; funext idx_d
        dsimp only [CoordObj.closeCoord, CoordObj.diagCoord]
        by_cases hall : ∀ s t : Fin d, idx_d s = idx_d t
        · rw [if_pos hall]
          let c0 : Fin 2 := idx_d ⟨0, by omega⟩
          rw [Finset.sum_eq_single (fun _ : Fin 1 => c0)]
          · rw [Finset.prod_const_one, mul_one, if_pos]
            intro s t
            refine Fin.addCases (motive := fun s =>
              Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) s =
              Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun i => ?_) (fun r => ?_) s
            · refine Fin.addCases (motive := fun t =>
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) (Fin.castAdd 1 i) =
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun j => ?_) (fun r' => ?_) t
              · rw [Fin.addCases_left, Fin.addCases_left]; exact hall i j
              · rw [Fin.addCases_left, Fin.addCases_right]; exact hall i ⟨0, by omega⟩
            · refine Fin.addCases (motive := fun t =>
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) (Fin.natAdd d r) =
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun j => ?_) (fun r' => ?_) t
              · rw [Fin.addCases_right, Fin.addCases_left]; exact hall ⟨0, by omega⟩ j
              · rw [Fin.addCases_right, Fin.addCases_right]
          · intro idx_1 _ hne
            rw [Finset.prod_const_one, mul_one, if_neg]
            intro h; apply hne; funext r
            have hr0 : r = 0 := Fin.eq_zero r; subst hr0
            have := h (Fin.natAdd d 0) (Fin.castAdd 1 ⟨0, by omega⟩)
            simpa only [Fin.addCases_left, Fin.addCases_right] using this
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hall]
          refine Finset.sum_eq_zero fun idx_1 _ => ?_
          rw [if_neg, zero_mul]
          intro h; apply hall; intro s t
          have := h (Fin.castAdd 1 s) (Fin.castAdd 1 t)
          simpa only [Fin.addCases_left] using this
      rw [← hcl]
      exact CoordObj.oRestrict_relabel_castAdd_close (O := Set.univ) trivial trivial _ _ (fun _ _ => trivial)
    have hdiag_F_le : MME.TensorObj.Restrict
        (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
          (CoordObj.diag (K := F) (d := d) 2).entry))
        (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
          (CoordObj.diag (K := F) (d := d + 1) 2).entry) :=
      MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.castAdd 1) _).1
        ((coordTensor_restrict_iff _ _).mpr ⟨hdiag_le.choose, hdiag_le.choose_spec.2⟩)
    have hrel_ne : (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
        (CoordObj.diag (K := F) (d := d) 2).entry)).t ≠ 0 := by
      intro h0; apply (coordTensor_ne_zero_iff _ _).mpr
        (CoordObj.relabel_neZero (Fin.castAdd 1) (diag_neZero (K := F) (d := d) (by omega : 0 < 2)))
      obtain ⟨g, hg⟩ := (coordTensor_relabel_iso (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2)).2
      rw [h0, map_zero] at hg; exact hg.symm
    have hdiag_iso : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F (d + 1) 2)
        (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
          (CoordObj.diag (K := F) (d := d + 1) 2).entry) := by
      have hEq : MME.TensorObj.diagObj F (d + 1) 2 =
          coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
            (CoordObj.diag (K := F) (d := d + 1) 2).entry := by
        dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj, CoordObj.diag, CoordObj.diagCoord]
        congr 1; symm
        let embD : Fin 2 → (∀ _ : Fin (d + 1), Fin 2) := fun k _ => k
        have hinj : Function.Injective embD := fun k₁ k₂ h => congrFun h 0
        rw [← Finset.sum_subset (s₁ := Finset.univ.image embD) (Finset.subset_univ _)]
        · rw [Finset.sum_image fun k₁ _ k₂ _ h => hinj h]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [embD]
        · intro idx _ hnot
          rw [if_neg, zero_smul]
          intro hall; apply hnot
          exact Finset.mem_image.mpr ⟨idx 0, Finset.mem_univ _, funext fun s => hall 0 s⟩
      rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
    have hP'_eval_diag : P'.eval (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
        (CoordObj.diag (K := F) (d := d + 1) 2).entry) = P'.scale * Real.log 2 := by
      rw [← price_eval_congr_iso P' hdiag_iso]
      exact (price_basics.1 F (by omega) P').2.2.2.2.2.1 2 (by omega)
    have hmono := (price_basics.1 F (by omega) P').2.2.1 _ _ hdiag_F_le hrel_ne
    rw [hP'_eval_diag, hP'_eq _ hrel_ne] at hmono
    have hcomp_iso : MME.TensorObj.Isomorphic
        (relabelObj F emb (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
          (CoordObj.diag (K := F) (d := d) 2).entry)))
        (coordTensor F (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims
          (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry) := by
      have map_rel : ∀ {A B : MME.TensorObj F (d + 1)}, MME.TensorObj.Restrict A B →
          MME.TensorObj.Restrict (relabelObj F emb A) (relabelObj F emb B) := by
        intro A B ⟨φ, hφ⟩
        let _ := A.acg; let _ := A.mod; let _ := B.acg; let _ := B.mod
        refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1), ?_⟩
        show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1))
            (PiTensorProduct.lift (relabelMultilinear F emb B) B.t) =
          PiTensorProduct.lift (relabelMultilinear F emb A) A.t
        rw [← hφ]
        have heq_lin :
            (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1))).comp
              (PiTensorProduct.lift (relabelMultilinear F emb B)) =
            (PiTensorProduct.lift (relabelMultilinear F emb A)).comp (PiTensorProduct.map φ) := by
          apply PiTensorProduct.ext; ext v
          simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
        exact LinearMap.congr_fun heq_lin B.t
      have h1 := coordTensor_relabel_iso (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2)
      have h2 := coordTensor_relabel_iso emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))
      have ho := CoordObj.oIso_relabel_comp (K := F) (O := Set.univ) trivial trivial (Fin.castAdd 1) emb
        (CoordObj.diag (K := F) (d := d) 2)
      have hemb_cast : emb ∘ Fin.castAdd 1 = emb_d := funext fun i => snoc_castAdd1 emb_d y i
      rw [hemb_cast] at ho
      have h3 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))).dims
            (CoordObj.relabel emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))).entry)
          (coordTensor F (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims
            (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      exact ⟨MME.TensorObj.Restrict.trans (map_rel h1.1) (MME.TensorObj.Restrict.trans h2.1 h3.1),
             MME.TensorObj.Restrict.trans h3.2 (MME.TensorObj.Restrict.trans h2.2 (map_rel h1.2))⟩
    have hc_rel_ne : ∃ idx, (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry idx ≠ 0 :=
      CoordObj.relabel_neZero emb_d (diag_neZero (K := F) (d := d) (by omega : 0 < 2))
    rw [price_eval_congr_iso _ hcomp_iso, P.restrictToF_eval_coord ι hιO hD hn _ _ hc_rel_ne] at hmono
    have hKeq : (⟨(CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims,
        fun idx => ι ((CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry idx)⟩ : CoordObj K n) =
        CoordObj.relabel emb_d (CoordObj.diag (K := K) (d := d) 2) := by
      dsimp only [CoordObj.relabel, CoordObj.diag, CoordObj.diagCoord]
      congr 1; funext idx; split_ifs <;> simp
    rw [hKeq, hExt _ (diag_neZero (by omega)), pVal.diag_val 2 (by omega)] at hmono
    have h2' : D * Real.log 2 ≤ P'.scale * Real.log 2 := by simpa using hmono
    exact le_of_mul_le_mul_right h2' hlog2
  have hP'_scale : P'.scale = D := le_antisymm hP'_le hP'_ge
  rcases hP'eq_some : P' with _ | H'
  · rw [hP'eq_some] at hP'_scale; simp [Price.scale] at hP'_scale; linarith
  · subst hP'eq_some
    have hH'_scale : H'.scale = D := hP'_scale
    let W_F := CoordObj.add (CoordObj.one : CoordObj F (d + 1))
      (CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2)
    have hW_ne : W_F.NeZero := add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
    have hW_iso : MME.TensorObj.Isomorphic
        (MME.TensorObj.add MME.TensorObj.oneObj (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2))
        (coordTensor F W_F.dims W_F.entry) :=
      MME.TensorQ.add_respects_iso coordTensor_one_iso (edgeObj_iso_coordTensor _ _ 2) |>
        fun h => ⟨MME.TensorObj.Restrict.trans h.1 (coordTensor_add_iso (by omega) _ _).1,
                  MME.TensorObj.Restrict.trans (coordTensor_add_iso (by omega) _ _).2 h.2⟩
    have hrelW_ne : (CoordObj.relabel emb W_F).NeZero := CoordObj.relabel_neZero emb hW_ne
    have hKeq : CoordObj.relabel emb (CoordObj.add CoordObj.one
        (CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2)) =
        ⟨(CoordObj.relabel emb W_F).dims, fun idx => ι ((CoordObj.relabel emb W_F).entry idx)⟩ := by
      have hne_oy : (Fin.castAdd 1 o : Fin (d + 1)) ≠ Fin.last d := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hE_eq : CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2 =
          ⟨(CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).dims,
            fun idx => ι ((CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).entry idx)⟩ := by
        rw [CoordObj.edge, if_neg hne_oy, CoordObj.edge, if_neg hne_oy]
        dsimp only []; congr 1; funext idx; split_ifs <;> simp
      rw [hE_eq]
      dsimp only [CoordObj.relabel, W_F, CoordObj.add, CoordObj.addCoord, CoordObj.one]
      congr 1; funext idx; split_ifs <;> simp
    rw [hKeq, ← P.restrictToF_eval_coord ι hιO hD hn _ _ hrelW_ne,
      ← price_eval_congr_iso (some P_F) (coordTensor_relabel_iso emb W_F),
      ← hP'_eq _ ((coordTensor_ne_zero_iff _ _).mpr hW_ne)]
    have hed_ne : (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2).t ≠ 0 := by
      intro h0
      have h1 := edgeObj_iso_coordTensor (F := F) (Fin.castAdd 1 o) (Fin.last d) 2
      obtain ⟨g, hg⟩ := h1.2; rw [h0, map_zero] at hg
      exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero (K := F) _ _ (by omega : 0 < 2)) hg.symm
    rw [← price_eval_congr_iso (some H') hW_iso,
      price_basics.2.1 F (by omega) H' _ _ (oneObj_t_ne_zero (by omega)) hed_ne,
      hH'_scale]
    have hone_val : Price.eval (some H') MME.TensorObj.oneObj = 0 := by
      have := (price_basics.1 F (by omega) (some H')).2.2.2.2.2.1 1 Nat.one_pos
      have hd1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F (d + 1) 1) MME.TensorObj.oneObj := by
        have hEq : MME.TensorObj.diagObj F (d + 1) 1 = coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
          dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
          congr 1
          symm
          rw [Finset.sum_eq_single (fun _ : Fin (d + 1) => (0 : Fin 1))]
          · simp
          · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEq]; exact ⟨coordTensor_one_iso.2, coordTensor_one_iso.1⟩
      rw [← price_eval_congr_iso (some H') hd1, this]; simp
    have hedge_val : Price.eval (some H') (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2) =
        Price.dist (some P_F) (emb_d o) y * Real.log 2 := by
      have h1 := (price_basics.2.2.1 F (by omega) (some H')).2.2.2.2.2 (Fin.castAdd 1 o) (Fin.last d) 2 (by omega)
      have h2 := price_relabel_dist (some P_F) emb (some H') hP'_eq (Fin.castAdd 1 o) (Fin.last d)
      have hemb_o : emb (Fin.castAdd 1 o) = emb_d o := snoc_castAdd1 emb_d y o
      have hemb_y : emb (Fin.last d) = y := snoc_last_val emb_d y
      rw [h1, h2, hemb_o, hemb_y]; norm_num
    rw [hone_val, zero_div, Real.exp_zero, hedge_val]
    rfl

/-- General `betaVal` lower bound along ANY injective `emb_d : Fin d → Fin n` and fresh site `y ∉ range emb_d`:
if `Q : ValuedPrice V D n` extends `pVal` along `emb_d`, then `pVal.betaVal W ≤ Q.val (relabel (snoc emb_d y) W)`. -/
private lemma betaVal_le_val_relabel_snoc_gen (pVal : ValuedPrice V D d) {n : ℕ}
    (Q : ValuedPrice V D n) (emb_d : Fin d → Fin n) (hemb_inj : Function.Injective emb_d)
    (hExt : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_d X) = pVal.val X)
    (y : Fin n) (hy : ∀ i : Fin d, emb_d i ≠ y)
    (W : CoordObj K (d + 1)) (hW : W.NeZero) :
    pVal.betaVal W ≤ Q.val (CoordObj.relabel (Fin.snoc emb_d y) W) := by
  let emb : Fin (d + 1) → Fin n := Fin.snoc emb_d y
  have hemb_snoc_inj : Function.Injective emb := by
    intro a b hab
    refine Fin.lastCases ?_ (fun i => ?_) a hab
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
      simp only [emb, Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hy j)
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
      · simp only [emb, Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hy i)
      · simp only [emb, Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hemb_inj h)
  have hpow_rel : ∀ q : ℕ, CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.relabel emb W) q)
      (CoordObj.relabel emb (CoordObj.kronPow W q)) := by
    intro q; induction q with
    | zero =>
      have h0 : ∀ {k'} (Z : CoordObj K k'), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
        dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
        have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
        cases hd0; rfl
      rw [h0, h0]
      refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
        (fun s =>
          { toFun := fun _ => ⟨0, by simp⟩
            invFun := fun _ => 0
            left_inv := fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm
            right_inv := fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega) })
        (fun _ => rfl)
    | succ q ihq =>
      change CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow (CoordObj.relabel emb W) q) (CoordObj.relabel emb W))
        (CoordObj.relabel emb (CoordObj.kron (CoordObj.kronPow W q) W))
      exact oIso_trans (V := V) (oIso_kron (V := V) ihq (oIso_refl (V := V) _))
        (oIso_symm (V := V) (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O emb (CoordObj.kronPow W q) W))
  refine csSup_le (pVal.betaVal_set_nonempty hW) ?_
  rintro r ⟨q, hq, ξ, hξO, hcl_ne, rfl⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Wq := CoordObj.kronPow W q
  have hlast_eq : (Fin.natAdd d (0 : Fin 1) : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
  -- Direct `O`-restriction `relabel emb_d (close Wq ξ) ≤_O relabel emb Wq`!
  have hR_close : CoordObj.ORestrict V.O (CoordObj.relabel emb_d (CoordObj.close Wq ξ))
      (CoordObj.relabel emb Wq) := by
    let getEmbD : ∀ (s : Fin n) (i : Fin d), emb_d i = s →
        Fin ((CoordObj.relabel emb_d (CoordObj.close Wq ξ)).dims s) → Fin (Wq.dims (Fin.castAdd 1 i)) :=
      fun s i hi a => (CoordObj.fiberEquiv emb_d (CoordObj.close Wq ξ).dims s).symm a ⟨i, hi⟩
    let getEmb : ∀ (s : Fin n) (u : Fin (d + 1)), emb u = s →
        Fin ((CoordObj.relabel emb Wq).dims s) → Fin (Wq.dims u) :=
      fun s u hu b => (CoordObj.fiberEquiv emb Wq.dims s).symm b ⟨u, hu⟩
    let M : ∀ s : Fin n, Fin ((CoordObj.relabel emb_d (CoordObj.close Wq ξ)).dims s) →
        Fin ((CoordObj.relabel emb Wq).dims s) → K := fun s a b =>
      if h : ∃ i : Fin d, emb_d i = s then
        if (getEmbD s h.choose h.choose_spec a).1 =
           (getEmb s (Fin.castAdd 1 h.choose) (by dsimp only [emb]; rw [snoc_castAdd1, h.choose_spec]) b).1
        then 1 else 0
      else if hsy : s = y then
        ξ 0 (Fin.cast (by rw [hlast_eq]) (getEmb s (Fin.last d) (by dsimp only [emb]; rw [snoc_last_val, hsy]) b))
      else 1
    have hM_O : ∀ s a b, M s a b ∈ V.O := fun s a b => by
      dsimp only [M]; split_ifs
      · exact V.one_mem_O
      · exact V.zero_mem_O
      · exact hξO 0 _
      · exact V.one_mem_O
    refine ⟨M, hM_O, fun idx₁ => ?_⟩
    change ∑ idx_1 : (∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t))),
        Wq.entry (Fin.addCases (motive := fun s => Fin (Wq.dims s))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1) *
          ∏ t : Fin 1, ξ t (idx_1 t) =
      ∑ idx₂ : (∀ s : Fin n, Fin ((CoordObj.relabel emb Wq).dims s)),
        Wq.entry ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂) *
          ∏ s : Fin n, M s (idx₁ s) (idx₂ s)
    -- Map `idx_1` bijectively to the unique `idx₂` matching `idx₁` on `range emb_d` and `idx_1 0` on `y`
    let mkIdx₂ : (∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t))) →
        (∀ s : Fin n, Fin ((CoordObj.relabel emb Wq).dims s)) := fun idx_1 =>
      CoordObj.relabelIdxEquiv emb Wq.dims
        (Fin.addCases (motive := fun u => Fin (Wq.dims u))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1)
    have hmk_inj : Function.Injective mkIdx₂ := fun g₁ g₂ h => by
      have h1 := (CoordObj.relabelIdxEquiv emb Wq.dims).injective h
      funext t; have := congrFun h1 (Fin.natAdd d t); simpa only [Fin.addCases_right] using this
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image mkIdx₂) (Finset.subset_univ _)]
    · rw [Finset.sum_image fun g₁ _ g₂ _ h => hmk_inj h]
      refine Finset.sum_congr rfl fun idx_1 _ => ?_
      dsimp only [mkIdx₂]; rw [Equiv.symm_apply_apply]; congr 1
      rw [Fin.prod_univ_one]
      rw [Finset.prod_eq_single y]
      · dsimp only [M]
        have hnot : ¬ ∃ i : Fin d, emb_d i = y := fun ⟨i, hi⟩ => hy i hi
        rw [dif_neg hnot, dif_pos rfl]
        congr 1; apply Fin.ext
        dsimp only [getEmb, CoordObj.relabelIdxEquiv, Equiv.coe_fn_mk]
        rw [Equiv.symm_apply_apply]
        change (Fin.addCases (motive := fun u => Fin (Wq.dims u))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1 (Fin.last d)).1 = (idx_1 0).1
        rw [← hlast_eq, Fin.addCases_right]
      · intro s _ hsy
        dsimp only [M]
        by_cases hex : ∃ i : Fin d, emb_d i = s
        · rw [dif_pos hex, if_pos]
          dsimp only [getEmbD, getEmb, CoordObj.relabelIdxEquiv, Equiv.coe_fn_mk]
          rw [Equiv.symm_apply_apply, Fin.addCases_left]
          have hgen : ∀ (t : Fin n) (ht : emb_d hex.choose = t),
              ((CoordObj.fiberEquiv emb_d (CoordObj.close Wq ξ).dims t).symm (idx₁ t) ⟨hex.choose, ht⟩).1 =
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁ hex.choose).1 := by
            rintro _ rfl; rfl
          exact hgen s hex.choose_spec
        · rw [dif_neg hex, dif_neg hsy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro idx₂ _ hnot
      -- If `idx₂` is not in the image of `mkIdx₂`, some `s = emb_d i` fails the Kronecker delta in `M s`
      have hex_zero : ∃ s : Fin n, M s (idx₁ s) (idx₂ s) = 0 := by
        by_contra hall; push Not at hall
        apply hnot
        let idx_1 : ∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t)) := fun t =>
          (CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.natAdd d t)
        refine Finset.mem_image.mpr ⟨idx_1, Finset.mem_univ _, ?_⟩
        apply (CoordObj.relabelIdxEquiv emb Wq.dims).symm.injective
        dsimp only [mkIdx₂]; rw [Equiv.symm_apply_apply]
        funext u
        refine Fin.addCases (motive := fun u =>
            Fin.addCases (motive := fun u => Fin (Wq.dims u))
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1 u =
            (CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ u)
          (fun i => ?_) (fun t => ?_) u
        · rw [Fin.addCases_left]
          have hne0 := hall (emb_d i)
          have hex : ∃ j : Fin d, emb_d j = emb_d i := ⟨i, rfl⟩
          dsimp only [M] at hne0; rw [dif_pos hex] at hne0
          have heq_j : hex.choose = i := hemb_inj hex.choose_spec
          have hcond : (getEmbD (emb_d i) hex.choose hex.choose_spec (idx₁ (emb_d i))).1 =
              (getEmb (emb_d i) (Fin.castAdd 1 hex.choose) (by dsimp only [emb]; rw [snoc_castAdd1, hex.choose_spec]) (idx₂ (emb_d i))).1 := by
            by_contra hc; rw [if_neg hc] at hne0; exact hne0 rfl
          apply Fin.ext
          have hL_gen : ∀ (j : Fin d) (hj : emb_d j = emb_d i),
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁ i).1 =
              (getEmbD (emb_d i) j hj (idx₁ (emb_d i))).1 := fun j hj => by
            have : j = i := hemb_inj hj; subst this; rfl
          have hR_gen : ∀ (j : Fin d) (hj : emb (Fin.castAdd 1 j) = emb_d i),
              ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.castAdd 1 i)).1 =
              (getEmb (emb_d i) (Fin.castAdd 1 j) hj (idx₂ (emb_d i))).1 := fun j hj => by
            have hj' : emb_d j = emb_d i := by simpa only [emb, snoc_castAdd1] using hj
            have : j = i := hemb_inj hj'; subst this
            have hgen : ∀ (t : Fin n) (ht : emb (Fin.castAdd 1 j) = t),
                ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.castAdd 1 j)).1 =
                (getEmb t (Fin.castAdd 1 j) ht (idx₂ t)).1 := by rintro _ rfl; rfl
            exact hgen (emb_d j) hj
          rw [hL_gen hex.choose hex.choose_spec,
              hR_gen hex.choose (by dsimp only [emb]; rw [snoc_castAdd1, hex.choose_spec])]
          exact hcond
        · rw [Fin.addCases_right]
      obtain ⟨s, hs⟩ := hex_zero
      rw [Finset.prod_eq_zero (Finset.mem_univ s) hs, mul_zero]
  have hR_tot : CoordObj.ORestrict V.O (CoordObj.relabel emb_d (CoordObj.close Wq ξ))
      (CoordObj.kronPow (CoordObj.relabel emb W) q) :=
    CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) hR_close (hpow_rel q).2
  have hval_le : pVal.val (CoordObj.close Wq ξ) ≤ (q : ℝ) * Q.val (CoordObj.relabel emb W) := by
    calc pVal.val (CoordObj.close Wq ξ)
        = Q.val (CoordObj.relabel emb_d (CoordObj.close Wq ξ)) := (hExt _ hcl_ne).symm
      _ ≤ Q.val (CoordObj.kronPow (CoordObj.relabel emb W) q) :=
            Q.mono (CoordObj.relabel_neZero _ hcl_ne) hR_tot
      _ = (q : ℝ) * Q.val (CoordObj.relabel emb W) := Q.val_kronPow (CoordObj.relabel_neZero emb hW) q
  exact (div_le_iff₀ hq_pos).mpr (by linarith)

omit [Field K] in
private lemma modeEquiv_relabel_snoc_padSite {d r : ℕ} (k : Fin r) (X : CoordObj K (d + 1)) :
    let dims_s : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => X.dims (Fin.castAdd 1 i)) (fun j => if j = k then X.dims (Fin.last d) else 1)
    let ent_s : (∀ s : Fin (d + r), Fin (dims_s s)) → K :=
      fun idx =>
        X.entry (Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
          (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
    ∃ e : ∀ s : Fin (d + r),
        Fin ((CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X).dims s) ≃ Fin (dims_s s),
      ∀ idx, (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X).entry idx =
        ent_s (fun s => e s (idx s)) := by
  intro dims_s ent_s
  let f : Fin (d + 1) → Fin (d + r) := Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Fin.lastCases (motive := fun x => f x = f y → x = y) ?_ (fun i => ?_) x hxy
    · refine Fin.lastCases (motive := fun y => f (Fin.last d) = f y → Fin.last d = y) (fun _ => rfl) (fun i' h => ?_) y
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      have := congrArg Fin.val h; simp at this; omega
    · refine Fin.lastCases (motive := fun y => f i.castSucc = f y → i.castSucc = y) (fun h => ?_) (fun i' h => ?_) y
      · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
        have := congrArg Fin.val h; simp at this; omega
      · simp only [f, Fin.snoc_castSucc] at h
        have := congrArg Fin.val h; simp at this
        exact congrArg Fin.castSucc (Fin.ext this)
  have hfc : ∀ i : Fin d, f (Fin.castAdd 1 i) = Fin.castAdd r i := fun i =>
    Fin.snoc_castSucc (α := fun _ => Fin (d + r)) (Fin.natAdd d k) (Fin.castAdd r) i
  have hfl : f (Fin.last d) = Fin.natAdd d k := Fin.snoc_last _ _
  let e_fib (s : Fin (d + r)) : (∀ t : { t : Fin (d + 1) // f t = s }, Fin (X.dims t.1)) ≃ Fin (dims_s s) :=
    Fin.addCases (motive := fun s => (∀ t : { t : Fin (d + 1) // f t = s }, Fin (X.dims t.1)) ≃ Fin (dims_s s))
      (fun i =>
        { toFun := fun g =>
            Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_left])
              (g ⟨Fin.castAdd 1 i, hfc i⟩)
          invFun := fun y t =>
            Fin.cast (by
              have ht' : t.1 = Fin.castAdd 1 i := hf_inj (t.2.trans (hfc i).symm)
              rw [ht']; dsimp only [dims_s]; rw [Fin.addCases_left]) y
          left_inv := fun g => funext fun ⟨t, ht⟩ => by
            have ht' : t = Fin.castAdd 1 i := hf_inj (ht.trans (hfc i).symm)
            subst ht'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      (fun j =>
        if hjk : j = k then
          have hfj : f (Fin.last d) = Fin.natAdd d j := hfl.trans (congrArg (Fin.natAdd d) hjk.symm)
          { toFun := fun g =>
              Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_right, if_pos hjk])
                (g ⟨Fin.last d, hfj⟩)
            invFun := fun y t =>
              Fin.cast (by
                have ht' : t.1 = Fin.last d := hf_inj (t.2.trans hfj.symm)
                rw [ht']; dsimp only [dims_s]; rw [Fin.addCases_right, if_pos hjk]) y
            left_inv := fun g => funext fun ⟨t, ht⟩ => by
              have ht' : t = Fin.last d := hf_inj (ht.trans hfj.symm)
              subst ht'; exact Fin.ext rfl
            right_inv := fun y => Fin.ext rfl }
        else
          { toFun := fun _ => Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_right, if_neg hjk]) (0 : Fin 1)
            invFun := fun _ ⟨t, ht⟩ => False.elim (by
              refine Fin.lastCases (motive := fun t => f t = Fin.natAdd d j → False) ?_ (fun i h => ?_) t ht
              · intro h; rw [hfl] at h
                exact hjk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
              · rw [show i.castSucc = Fin.castAdd 1 i from rfl, hfc i] at h
                have := congrArg Fin.val h; simp at this; omega)
            left_inv := fun g => funext fun ⟨t, ht⟩ => False.elim (by
              refine Fin.lastCases (motive := fun t => f t = Fin.natAdd d j → False) ?_ (fun i h => ?_) t ht
              · intro h; rw [hfl] at h
                exact hjk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
              · rw [show i.castSucc = Fin.castAdd 1 i from rfl, hfc i] at h
                have := congrArg Fin.val h; simp at this; omega)
            right_inv := fun y => by
              apply Fin.ext
              have hlt : y.1 < 1 := by simpa [dims_s, Fin.addCases_right, if_neg hjk] using y.2
              simp [Nat.lt_one_iff.mp hlt] })
      s
  let e (s : Fin (d + r)) : Fin ((CoordObj.relabel f X).dims s) ≃ Fin (dims_s s) :=
    (CoordObj.fiberEquiv f X.dims s).symm.trans (e_fib s)
  refine ⟨e, fun idx => ?_⟩
  change X.entry ((CoordObj.relabelIdxEquiv f X.dims).symm idx) = _
  congr 1; funext t
  have hfib_eq : ∀ (x : Fin (d + 1)) (y : Fin (d + r)) (hxy : f x = y),
      ((CoordObj.fiberEquiv f X.dims (f x)).symm (idx (f x)) ⟨x, rfl⟩).1 =
        ((CoordObj.fiberEquiv f X.dims y).symm (idx y) ⟨x, hxy⟩).1 := fun x y hxy => by
    subst hxy; rfl
  refine Fin.lastCases (motive := fun t =>
      (CoordObj.relabelIdxEquiv f X.dims).symm idx t =
        Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (e (Fin.natAdd d k) (idx (Fin.natAdd d k))))
          (fun i => Fin.cast (Fin.addCases_left i) (e (Fin.castAdd r i) (idx (Fin.castAdd r i)))) t)
    ?_ (fun i => ?_) t
  · rw [Fin.lastCases_last]; apply Fin.ext
    change ((CoordObj.fiberEquiv f X.dims (f (Fin.last d))).symm (idx (f (Fin.last d))) ⟨Fin.last d, rfl⟩).1 =
      (e (Fin.natAdd d k) (idx (Fin.natAdd d k))).1
    dsimp only [e, Equiv.trans_apply, e_fib]; rw [Fin.addCases_right, dif_pos rfl]
    exact hfib_eq (Fin.last d) (Fin.natAdd d k) (by dsimp only [f]; rw [Fin.snoc_last])
  · rw [Fin.lastCases_castSucc]; apply Fin.ext
    change ((CoordObj.fiberEquiv f X.dims (f i.castSucc)).symm (idx (f i.castSucc)) ⟨i.castSucc, rfl⟩).1 =
      (e (Fin.castAdd r i) (idx (Fin.castAdd r i))).1
    dsimp only [e, Equiv.trans_apply, e_fib]; rw [Fin.addCases_left]
    exact hfib_eq i.castSucc (Fin.castAdd r i) (by dsimp only [f]; exact Fin.snoc_castSucc _ _ i)

private lemma oIso_relabel_snoc_padSite {d r : ℕ} (k : Fin r) (X : CoordObj K (d + 1)) :
    let dims_s : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => X.dims (Fin.castAdd 1 i)) (fun j => if j = k then X.dims (Fin.last d) else 1)
    let ent_s : (∀ s : Fin (d + r), Fin (dims_s s)) → K :=
      fun idx =>
        X.entry (Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
          (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
    CoordObj.OIso V.O (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X) ⟨dims_s, ent_s⟩ := by
  intro dims_s ent_s
  obtain ⟨e, he⟩ := modeEquiv_relabel_snoc_padSite (K := K) k X
  exact CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e he

private def powEquiv (m : ℕ) : ∀ q : ℕ, Fin (m ^ q) ≃ (Fin q → Fin m)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun idx => Fin.ext (by
        have h : idx.1 < 1 := by simpa using idx.2
        simp [Nat.lt_one_iff.mp h])
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | q + 1 =>
    { toFun := fun idx => Fin.snoc ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      invFun := fun f => finProdFinEquiv ((powEquiv m q).symm (fun k => f k.castSucc), f (Fin.last q))
      left_inv := fun idx => by
        dsimp only []
        have h1 : (fun k : Fin q => Fin.snoc (α := fun _ => Fin m)
            ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 k.castSucc) =
            (powEquiv m q) (finProdFinEquiv.symm idx).1 := funext fun k => Fin.snoc_castSucc _ _ k
        rw [h1, Equiv.symm_apply_apply, Fin.snoc_last, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply idx
      right_inv := fun f => funext fun k => by
        dsimp only []
        rw [Equiv.symm_apply_apply]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Equiv.apply_symm_apply] }

private lemma powEquiv_succ_finProd (m t : ℕ) (a : Fin (m ^ t)) (b : Fin m) :
    (powEquiv m (t + 1)) (finProdFinEquiv (a, b)) = Fin.snoc ((powEquiv m t) a) b := by
  change Fin.snoc (α := fun _ => Fin m)
    ((powEquiv m t) (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = _
  have h : finProdFinEquiv.symm (finProdFinEquiv (a, b)) = (a, b) :=
    finProdFinEquiv.symm_apply_apply (a, b)
  rw [h]

private lemma powEquiv_toFun_eq_decodePow (m : ℕ) :
    ∀ (q : ℕ) (idx : Fin (m ^ q)),
      (powEquiv m q) idx =
        Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
          (fun _ i => Fin.elim0 i)
          (fun _ ih j => Fin.snoc (ih (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2) q idx
  | 0, _ => rfl
  | q + 1, idx => by
    change Fin.snoc (α := fun _ => Fin m) ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
      Fin.snoc (α := fun _ => Fin m) _ (finProdFinEquiv.symm idx).2
    congr 1
    exact powEquiv_toFun_eq_decodePow m q _

private lemma modeEquiv_kronPow {d : ℕ} {A B : CoordObj K d}
    (e : ∀ s : Fin d, Fin (A.dims s) ≃ Fin (B.dims s))
    (he : ∀ idx, A.entry idx = B.entry (fun s => e s (idx s))) :
    ∀ n : ℕ, ∃ en : ∀ s : Fin d, Fin (A.dims s ^ n) ≃ Fin (B.dims s ^ n),
      ∀ idx, (CoordObj.kronPow A n).entry idx = (CoordObj.kronPow B n).entry (fun s => en s (idx s))
  | 0 => ⟨fun s => Equiv.cast (by simp), fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨en, hen⟩ := modeEquiv_kronPow e he n
    refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (en s) (e s)).trans finProdFinEquiv), fun idx => ?_⟩
    change (CoordObj.kronPow A n).entry (fun s => (finProdFinEquiv.symm (idx s)).1) *
        A.entry (fun s => (finProdFinEquiv.symm (idx s)).2) =
      (CoordObj.kronPow B n).entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).1) *
        B.entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).2)
    have hL : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).1 =
        en s (finProdFinEquiv.symm (idx s)).1 := fun s => by rw [Equiv.symm_apply_apply]
    have hR : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).2 =
        e s (finProdFinEquiv.symm (idx s)).2 := fun s => by rw [Equiv.symm_apply_apply]
    simp only [hL, hR]
    exact congrArg₂ (· * ·) (hen (fun s => (finProdFinEquiv.symm (idx s)).1))
      (he (fun s => (finProdFinEquiv.symm (idx s)).2))

private lemma modeEquiv_kron {d : ℕ} {A₁ B₁ A₂ B₂ : CoordObj K d}
    (e₁ : ∀ s : Fin d, Fin (A₁.dims s) ≃ Fin (B₁.dims s))
    (he₁ : ∀ idx, A₁.entry idx = B₁.entry (fun s => e₁ s (idx s)))
    (e₂ : ∀ s : Fin d, Fin (A₂.dims s) ≃ Fin (B₂.dims s))
    (he₂ : ∀ idx, A₂.entry idx = B₂.entry (fun s => e₂ s (idx s))) :
    ∃ e : ∀ s : Fin d, Fin ((CoordObj.kron A₁ A₂).dims s) ≃ Fin ((CoordObj.kron B₁ B₂).dims s),
      ∀ idx, (CoordObj.kron A₁ A₂).entry idx = (CoordObj.kron B₁ B₂).entry (fun s => e s (idx s)) := by
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (e₁ s) (e₂ s)).trans finProdFinEquiv), fun idx => ?_⟩
  change A₁.entry _ * A₂.entry _ = B₁.entry _ * B₂.entry _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  exact congrArg₂ (· * ·) (he₁ _) (he₂ _)

private lemma betaVal_congr_modeEquiv {d m : ℕ} (P : ValuedPrice V D d)
    {A B : CoordObj K (d + m)}
    (e : ∀ s : Fin (d + m), Fin (A.dims s) ≃ Fin (B.dims s))
    (he : ∀ idx, A.entry idx = B.entry (fun s => e s (idx s))) :
    P.betaVal A = P.betaVal B := by
  have hle_dir : ∀ {X Y : CoordObj K (d + m)}
      (f : ∀ s : Fin (d + m), Fin (X.dims s) ≃ Fin (Y.dims s))
      (hf : ∀ idx, X.entry idx = Y.entry (fun s => f s (idx s))),
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) } ⊆
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow Y n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow Y n) ξ) / (n : ℝ) } := by
    intro X Y f hf r hr
    rcases hr with ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    obtain ⟨fn, hfn⟩ := modeEquiv_kronPow f hf n
    let ξ' : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n) → K :=
      fun j i => ξ j ((fn (Fin.natAdd d j)).symm i)
    have hξ'O : ∀ j i, ξ' j i ∈ V.O := fun j i => hξO j _
    let e_m : (∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n)) ≃
        (∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n)) :=
      Equiv.piCongrRight fun j => fn (Fin.natAdd d j)
    have hcl_eq : ∀ idx_d,
        (CoordObj.close (CoordObj.kronPow X n) ξ).entry idx_d =
          (CoordObj.close (CoordObj.kronPow Y n) ξ').entry (fun i => fn (Fin.castAdd m i) (idx_d i)) := fun idx_d => by
      dsimp only [CoordObj.close, CoordObj.closeCoord]
      refine Fintype.sum_equiv e_m _ _ fun idx_m => ?_
      change (CoordObj.kronPow X n).entry _ * _ = (CoordObj.kronPow Y n).entry _ * _
      rw [hfn]
      congr 1
      · congr 1; funext s
        refine Fin.addCases (motive := fun s => fn s (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m s) =
            Fin.addCases (motive := fun s => Fin (Y.dims s ^ n)) (fun i => fn (Fin.castAdd m i) (idx_d i)) (e_m idx_m) s)
          (fun i => by rw [Fin.addCases_left, Fin.addCases_left])
          (fun j => by rw [Fin.addCases_right, Fin.addCases_right]; rfl) s
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp only [ξ', e_m, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
    have ho : CoordObj.OIso V.O (CoordObj.close (CoordObj.kronPow X n) ξ)
        (CoordObj.close (CoordObj.kronPow Y n) ξ') :=
      CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O (fun i => fn (Fin.castAdd m i)) hcl_eq
    have hcl'_ne : (CoordObj.close (CoordObj.kronPow Y n) ξ').NeZero :=
      neZero_of_oRestrict (V := V) hcl_ne ho.1
    refine ⟨n, hn, ξ', hξ'O, hcl'_ne, ?_⟩
    rw [P.val_congr_oIso hcl_ne hcl'_ne ho]
  have hset :
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (A.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow A n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow A n) ξ) / (n : ℝ) } =
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (B.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow B n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow B n) ξ) / (n : ℝ) } :=
    Set.Subset.antisymm (hle_dir e he)
      (hle_dir (fun s => (e s).symm) (fun idx => by rw [he]; simp))
  exact congrArg sSup hset

private lemma modeEquiv_kronFold_starProd {d r : ℕ} {n_V : Fin (d + 1) → ℕ}
    (V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K)) :
    let W_fold : CoordObj K (d + r) :=
      CoordObj.kronFold r fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam k⟩
    let starDims : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
    let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
      fun idx =>
        ∏ k : Fin r,
          V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
            (fun i => (powEquiv (n_V (Fin.castAdd 1 i)) r)
              (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
    ∃ e : ∀ s : Fin (d + r), Fin (W_fold.dims s) ≃ Fin (starDims s),
      ∀ idx, W_fold.entry idx = starEnt (fun s => e s (idx s)) := by
  intro W_fold starDims starEnt
  -- Induct on `t ≤ r`: build a CoordObj `S t` with `dims` = `n_V(i)^t` on `castAdd r i` and `if j < t then n_V(last d) else 1` on `natAdd d j`.
  have hrec : ∀ (t : ℕ) (ht : t ≤ r),
      let W_t : CoordObj K (d + r) :=
        CoordObj.kronFold t fun k : Fin t =>
          CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht⟩))
            ⟨n_V, V_fam ⟨k.1, lt_of_lt_of_le k.2 ht⟩⟩
      let S_dims : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ t)
          (fun j => if j.1 < t then n_V (Fin.last d) else 1)
      let S_ent : (∀ s : Fin (d + r), Fin (S_dims s)) → K :=
        fun idx =>
          ∏ k : Fin t,
            V_fam ⟨k.1, lt_of_lt_of_le k.2 ht⟩ (Fin.lastCases (motive := fun s => Fin (n_V s))
              (Fin.cast (by dsimp only [S_dims]; rw [Fin.addCases_right, if_pos k.2])
                (idx (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht⟩)))
              (fun i => (powEquiv (n_V (Fin.castAdd 1 i)) t)
                (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
      ∃ e : ∀ s : Fin (d + r), Fin (W_t.dims s) ≃ Fin (S_dims s),
        ∀ idx, W_t.entry idx = S_ent (fun s => e s (idx s)) := by
    intro t; induction t with
    | zero =>
      intro _
      dsimp only []
      rw [CoordObj.kronFold, Fin.foldl_zero]
      let e0 (s : Fin (d + r)) : Fin ((CoordObj.one (K := K) (d := d + r)).dims s) ≃
          Fin (Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ 0) (fun j => if j.1 < 0 then n_V (Fin.last d) else 1) s) :=
        Equiv.cast (congrArg Fin (Fin.addCases (motive := fun s =>
            (CoordObj.one (K := K) (d := d + r)).dims s =
              Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ 0) (fun j => if j.1 < 0 then n_V (Fin.last d) else 1) s)
          (fun i => by rw [Fin.addCases_left, pow_zero])
          (fun j => by rw [Fin.addCases_right, if_neg (Nat.not_lt_zero _)]) s))
      refine ⟨e0, fun _ => by simp [CoordObj.one]⟩
    | succ t iht =>
      intro ht
      dsimp only []
      rw [CoordObj.kronFold, Fin.foldl_succ_last]
      have ht_le : t ≤ r := Nat.le_of_succ_le ht
      obtain ⟨e_prev, he_prev⟩ := iht ht_le
      let k_last : Fin r := ⟨t, ht⟩
      obtain ⟨e_last, he_last⟩ := modeEquiv_relabel_snoc_padSite (K := K) k_last ⟨n_V, V_fam k_last⟩
      let S_dims_prev : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ t) (fun j => if j.1 < t then n_V (Fin.last d) else 1)
      let P_dims_last : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i)) (fun j => if j = k_last then n_V (Fin.last d) else 1)
      let S_dims_next : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ (t + 1)) (fun j => if j.1 < t + 1 then n_V (Fin.last d) else 1)
      have hdim_comb : ∀ s : Fin (d + r), S_dims_prev s * P_dims_last s = S_dims_next s := fun s =>
        Fin.addCases (motive := fun s => S_dims_prev s * P_dims_last s = S_dims_next s)
          (fun i => by
            dsimp only [S_dims_prev, P_dims_last, S_dims_next]
            rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, pow_succ])
          (fun j => by
            dsimp only [S_dims_prev, P_dims_last, S_dims_next]
            rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
            by_cases h1 : j.1 < t
            · have hne : j ≠ k_last := fun h => by subst h; exact Nat.lt_irrefl t h1
              rw [if_pos h1, if_neg hne, if_pos (Nat.lt_succ_of_lt h1), mul_one]
            · by_cases h2 : j = k_last
              · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; exact Nat.lt_succ_self t), one_mul]
              · have hnot : ¬ j.1 < t + 1 := fun hlt => by
                  have : j.1 = t := by omega
                  exact h2 (Fin.ext this)
                rw [if_neg h1, if_neg h2, if_neg hnot, one_mul]) s
      let e_comb (s : Fin (d + r)) : Fin (S_dims_prev s * P_dims_last s) ≃ Fin (S_dims_next s) :=
        { toFun := Fin.cast (hdim_comb s)
          invFun := Fin.cast (hdim_comb s).symm
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      let e_step (s : Fin (d + r)) :
          Fin (((CoordObj.kronFold t fun k : Fin t =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩))
              ⟨n_V, V_fam ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩⟩).kron
            (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩)).dims s) ≃ Fin (S_dims_next s) :=
        (finProdFinEquiv.symm.trans ((Equiv.prodCongr (e_prev s) (e_last s)).trans finProdFinEquiv)).trans (e_comb s)
      refine ⟨e_step, fun idx => ?_⟩
      change (CoordObj.kronFold t _).entry (fun s => (finProdFinEquiv.symm (idx s)).1) *
          (CoordObj.relabel _ _).entry (fun s => (finProdFinEquiv.symm (idx s)).2) =
        ∏ k : Fin (t + 1), _
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [he_prev]
      have hlast_eq : (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩).entry
          (fun s => (finProdFinEquiv.symm (idx s)).2) =
          (fun idx => V_fam k_last (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast ((Fin.addCases_right k_last).trans (if_pos rfl)) (idx (Fin.natAdd d k_last)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i)))))
            (fun s => e_last s (finProdFinEquiv.symm (idx s)).2) := he_last _
      rw [show V_fam ⟨t, ht⟩ ((CoordObj.relabelIdxEquiv (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨t, ht⟩)) n_V).symm
            (fun s => (finProdFinEquiv.symm (idx s)).2)) =
          (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩).entry
            (fun s => (finProdFinEquiv.symm (idx s)).2) from rfl, hlast_eq, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        congr 1; funext s
        cases s using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_last]; apply Fin.ext
          simp only [Fin.val_castSucc]
          have h1 : (⟨k.1, lt_of_lt_of_le k.2 ht_le⟩ : Fin r) ≠ k_last := fun h => by
            have := congrArg Fin.val h; exact Nat.ne_of_lt k.2 this
          have h2 : P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) = 1 := by
            dsimp only [P_dims_last]; rw [Fin.addCases_right, if_neg h1]
          have h0 : (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 = 0 := by
            have hlt : (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 <
                P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) :=
              (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).2
            rw [h2] at hlt; omega
          change (e_prev _ _).1 =
            (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 +
            P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) * (e_prev _ _).1
          rw [h2, h0, one_mul, zero_add]; rfl
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          have hcast_eq : Fin.cast (Fin.addCases_left i) (e_step (Fin.castAdd r i) (idx (Fin.castAdd r i))) =
              finProdFinEquiv (Fin.cast (Fin.addCases_left i) (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1),
                Fin.cast (Fin.addCases_left i) (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2)) := by
            apply Fin.ext
            change (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                P_dims_last (Fin.castAdd r i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1 =
              (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                n_V (Fin.castAdd 1 i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1
            have hP : P_dims_last (Fin.castAdd r i) = n_V (Fin.castAdd 1 i) := by
              dsimp only [P_dims_last]; rw [Fin.addCases_left]
            rw [hP]
          rw [hcast_eq, powEquiv_succ_finProd, Fin.snoc_castSucc]
      · simp only [Fin.val_last]
        congr 1; funext s
        cases s using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_last]; apply Fin.ext
          have h2 : S_dims_prev (Fin.natAdd d k_last) = 1 := by
            dsimp only [S_dims_prev]; rw [Fin.addCases_right, if_neg (Nat.lt_irrefl t)]
          have h0 : (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1 = 0 := by
            have hlt : (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1 < S_dims_prev (Fin.natAdd d k_last) :=
              (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).2
            rw [h2] at hlt; omega
          change (e_last _ _).1 =
            (e_last _ _).1 + P_dims_last (Fin.natAdd d k_last) *
              (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1
          rw [h0, mul_zero, add_zero]; rfl
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          have hcast_eq : Fin.cast (Fin.addCases_left i) (e_step (Fin.castAdd r i) (idx (Fin.castAdd r i))) =
              finProdFinEquiv (Fin.cast (Fin.addCases_left i) (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1),
                Fin.cast (Fin.addCases_left i) (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2)) := by
            apply Fin.ext
            change (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                P_dims_last (Fin.castAdd r i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1 =
              (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                n_V (Fin.castAdd 1 i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1
            have hP : P_dims_last (Fin.castAdd r i) = n_V (Fin.castAdd 1 i) := by
              dsimp only [P_dims_last]; rw [Fin.addCases_left]
            rw [hP]
          rw [hcast_eq, powEquiv_succ_finProd, Fin.snoc_last]
  obtain ⟨er, her⟩ := hrec r le_rfl
  have hdim_fin : ∀ s : Fin (d + r),
      Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s = starDims s := fun s =>
    Fin.addCases (motive := fun s =>
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s = starDims s)
      (fun i => by dsimp only [starDims]; rw [Fin.addCases_left, Fin.addCases_left])
      (fun j => by dsimp only [starDims]; rw [Fin.addCases_right, Fin.addCases_right, if_pos j.2]) s
  let e_fin (s : Fin (d + r)) :
      Fin (Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s) ≃ Fin (starDims s) :=
    { toFun := Fin.cast (hdim_fin s)
      invFun := Fin.cast (hdim_fin s).symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine ⟨fun s => (er s).trans (e_fin s), fun idx => ?_⟩
  rw [her idx]
  exact Finset.prod_congr rfl fun k _ => rfl


end ValuedPrice

/-- Pinning-core oracle supplied by `frozen_pinning_core`. -/
private class PinCoreOracle {F : Type} [Field F] {K : Type} [Field K]
    (ι : F →+* K) (V : VField K) (hιO : ∀ a : F, ι a ∈ V.O)
    (D : ℝ) (hD : 0 < D) {d : ℕ} (hd : 1 < d) (P : ValuedPrice V D d) : Prop where
  pinning_ineq :
    ∀ (Q : ValuedPrice V D (d + 2)), P.Extends Q →
      ∀ (o : Fin d) (U : CoordObj K (d + 1)), U.NeZero →
        let V₀ := CoordObj.kron U (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
        P.betaVal V₀ ≤
          (1 / 2) * Q.val (CoordObj.relabel (Fin.snoc (Fin.castAdd 2) (Fin.natAdd d 0)) V₀) +
          (1 / 2) * Q.val (CoordObj.relabel (Fin.snoc (Fin.castAdd 2) (Fin.natAdd d 1)) V₀) -
          cD D * (Price.dist (some (Q.restrictToF ι hιO hD (by omega))) (Fin.natAdd d 0) (Fin.natAdd d 1)) ^ 2
  sim_minimizer :
    ∀ (r : ℕ) (V_fam : Fin r → CoordObj K (d + 1)), (∀ k, (V_fam k).NeZero) →
      ∃ P₀ : ValuedPrice V D (d + r),
        P.Extends P₀ ∧
        ∀ k : Fin r, P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k)) = P.betaVal (V_fam k)
  ct_over_n :
    ∀ {r : ℕ} (o : Fin d) {n_U : Fin (d + 1) → ℕ}
      (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
      (∀ k, (⟨n_U, U_fam k⟩ : CoordObj K (d + 1)).NeZero) →
      let V_fam : Fin r → CoordObj K (d + 1) :=
        fun k => CoordObj.kron ⟨n_U, U_fam k⟩ (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
      ∀ (P₀ : ValuedPrice V D (d + r)), P.Extends P₀ →
        (∀ k : Fin r, P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k)) = P.betaVal (V_fam k)) →
        ∀ (T : CoordObj K (d + r)), T.NeZero →
        ∀ (n : ℕ), 0 < n →
          let C_T : ℝ := (∑ k : Fin r, (Real.log (T.dims (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD D)
          let W_all := CoordObj.kronFold r fun k =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k)
          P₀.val T - C_T / (n : ℝ) ≤
            P.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T) - (n : ℝ) * ∑ k : Fin r, P.betaVal (V_fam k) ∧
          P.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T) - (n : ℝ) * ∑ k : Fin r, P.betaVal (V_fam k) ≤
            P₀.val T
  compat :
    ∀ {r r' : ℕ} (o : Fin d) (hr : 1 < r) (f : Fin r → Fin r') {n_U : Fin (d + 1) → ℕ}
      (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
      (∀ j, (⟨n_U, U_fam j⟩ : CoordObj K (d + 1)).NeZero) →
      let V_fam : Fin r' → CoordObj K (d + 1) :=
        fun j => CoordObj.kron ⟨n_U, U_fam j⟩ (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
      ∀ (P₁ : ValuedPrice V D (d + r)), P.Extends P₁ →
        (∀ k : Fin r, P₁.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam (f k))) = P.betaVal (V_fam (f k))) →
        ∀ (P₂ : ValuedPrice V D (d + r')), P.Extends P₂ →
        (∀ j : Fin r', P₂.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r') (Fin.natAdd d j)) (V_fam j)) = P.betaVal (V_fam j)) →
        ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
          Price.eval (some (P₁.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d) T) =
            Price.eval (some (P₂.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d ∘ f) T)

/-- Helper converting raw `hPinCore` from `frozen_pinning_core` into `PinCoreOracle` cleanly outside `theorem solution`. -/
private lemma mkPinCoreOracle {F : Type} [Field F] {K : Type} [Field K]
    (ι : F →+* K) (V : VField K) (hιO : ∀ a : F, ι a ∈ V.O)
    (D : ℝ) (hD : 0 < D) {d : ℕ} (hd : 1 < d) (P : ValuedPrice V D d)
    (h1 :
      ∀ (q : ∀ (n : Fin (d + 2) → ℕ), ((∀ s : Fin (d + 2), Fin (n s)) → K) → ℝ),
        (∃ Q : ValuedPrice V D (d + 2), (∀ n c, Q.val ⟨n, c⟩ = q n c) ∧ P.Extends Q) →
        ∀ (o : Fin d) (n_U : Fin (d + 1) → ℕ) (U : (∀ s : Fin (d + 1), Fin (n_U s)) → K),
          (∃ idx, U idx ≠ 0) →
          let eoyDims : Fin (d + 1) → ℕ :=
            fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
          let eoyCoord : (∀ s : Fin (d + 1), Fin (eoyDims s)) → K :=
            CoordObj.addCoord (n₁ := fun _ => 1)
              (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
              (fun _ => (1 : K))
              (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
          let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims s
          let V_ent : (∀ s : Fin (d + 1), Fin (n_V s)) → K := CoordObj.kronCoord U eoyCoord
          let padSiteDims (k : Fin 2) (n : Fin (d + 1) → ℕ) : Fin (d + 2) → ℕ :=
            Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
          let padSiteEntry (k : Fin 2) {n : Fin (d + 1) → ℕ}
              (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
              (∀ s : Fin (d + 2), Fin (padSiteDims k n s)) → K :=
            fun idx =>
              c (Fin.lastCases (motive := fun s => Fin (n s))
                (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
                (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd 2 i))))
          let edge01Dims : Fin (d + 2) → ℕ :=
            fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
          let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
            fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
          P.betaVal ⟨n_V, V_ent⟩ ≤
            (1 / 2) * q (padSiteDims 0 n_V) (padSiteEntry 0 V_ent) +
            (1 / 2) * q (padSiteDims 1 n_V) (padSiteEntry 1 V_ent) -
            cD D * (q edge01Dims edge01Coord / Real.log 2) ^ 2)
    (h2 :
      ∀ (r : ℕ) (n_V : Fin r → Fin (d + 1) → ℕ)
          (V_fam : ∀ k : Fin r, (∀ s : Fin (d + 1), Fin (n_V k s)) → K),
        (∀ k, ∃ idx, V_fam k idx ≠ 0) →
        let padSiteDims (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        ∃ Q : ValuedPrice V D (d + r),
          P.Extends Q ∧
          ∀ k : Fin r, Q.val ⟨padSiteDims k (n_V k), padSiteEntry k (V_fam k)⟩ = P.betaVal ⟨n_V k, V_fam k⟩)
    (h3 :
      ∀ (r : ℕ) (o : Fin d) (n_U : Fin (d + 1) → ℕ)
          (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
        (∀ k, ∃ idx, U_fam k idx ≠ 0) →
        let eoyDims : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord : (∀ s : Fin (d + 1), Fin (eoyDims s)) → K :=
          CoordObj.addCoord (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims s
        let V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => CoordObj.kronCoord (U_fam k) eoyCoord
        let padSiteDims (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
          Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
            (fun _ i => Fin.elim0 i)
            (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
        let starDims : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
        let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
          fun idx =>
            ∏ k : Fin r,
              V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
                (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
                (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
        ∀ (Q : ValuedPrice V D (d + r)), P.Extends Q →
          (∀ k : Fin r, Q.val ⟨padSiteDims k n_V, padSiteEntry k (V_fam k)⟩ = P.betaVal ⟨n_V, V_fam k⟩) →
          ∀ (T : CoordObj K (d + r)), T.NeZero →
          ∀ (n : ℕ), 0 < n →
            let C_T : ℝ := (∑ k : Fin r, (Real.log (T.dims (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD D)
            let WT_dims : Fin (d + r) → ℕ := fun s => starDims s ^ n * T.dims s
            let WT_ent : (∀ s : Fin (d + r), Fin (WT_dims s)) → K :=
              CoordObj.kronCoord (CoordObj.kronPowCoord starEnt n) T.entry
            Q.val T - C_T / (n : ℝ) ≤
              P.betaVal ⟨WT_dims, WT_ent⟩ - (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam k⟩ ∧
            P.betaVal ⟨WT_dims, WT_ent⟩ - (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam k⟩ ≤
              Q.val T)
    (h4 :
      ∀ {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r') (o : Fin d)
          (n_U : Fin (d + 1) → ℕ) (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
        (∀ j, ∃ idx, U_fam j idx ≠ 0) →
        let eoyDims : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord : (∀ s : Fin (d + 1), Fin (eoyDims s)) → K :=
          CoordObj.addCoord (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims s
        let V_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => CoordObj.kronCoord (U_fam j) eoyCoord
        let padSiteDims {m : ℕ} (k : Fin m) (n : Fin (d + 1) → ℕ) : Fin (d + m) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry {m : ℕ} (k : Fin m) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + m), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i))))
        ∀ (Q : ValuedPrice V D (d + r)) (Q' : ValuedPrice V D (d + r')),
          P.Extends Q →
          (∀ k : Fin r, Q.val ⟨padSiteDims k n_V, padSiteEntry k (V_fam (f k))⟩ = P.betaVal ⟨n_V, V_fam (f k)⟩) →
          P.Extends Q' →
          (∀ j : Fin r', Q'.val ⟨padSiteDims j n_V, padSiteEntry j (V_fam j)⟩ = P.betaVal ⟨n_V, V_fam j⟩) →
          ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
            Price.eval (some (Q.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d) T) =
              Price.eval (some (Q'.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d ∘ f) T)) :
    PinCoreOracle ι V hιO D hD hd P := by
  let eoyDims (o : Fin d) : Fin (d + 1) → ℕ :=
    fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
  let eoyCoord (o : Fin d) : (∀ s : Fin (d + 1), Fin (eoyDims o s)) → K :=
    CoordObj.addCoord (n₁ := fun _ => 1)
      (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
      (fun _ => (1 : K))
      (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
  have heoy_eq : ∀ o : Fin d, (⟨eoyDims o, eoyCoord o⟩ : CoordObj K (d + 1)) =
      CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2) := fun o => by
    have hne_ol : Fin.castAdd 1 o ≠ Fin.last d := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [CoordObj.edge, if_neg hne_ol]
  have heoy_ne : ∀ o : Fin d, (⟨eoyDims o, eoyCoord o⟩ : CoordObj K (d + 1)).NeZero := fun o => by
    rw [heoy_eq o]
    exact ValuedPrice.add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
  have hpadS_eq : ∀ {r : ℕ} (Q : ValuedPrice V D (d + r))
      (k : Fin r) (X : CoordObj K (d + 1)), X.NeZero →
      let padSiteDims : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => X.dims (Fin.castAdd 1 i)) (fun j => if j = k then X.dims (Fin.last d) else 1)
      let padSiteEntry : (∀ s : Fin (d + r), Fin (padSiteDims s)) → K :=
        fun idx =>
          X.entry (Fin.lastCases (motive := fun s => Fin (X.dims s))
            (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
      Q.val ⟨padSiteDims, padSiteEntry⟩ =
      Q.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X) := fun {r} Q k X hX => by
    have ho := ValuedPrice.oIso_relabel_snoc_padSite (V := V) k X
    have hne := ValuedPrice.neZero_of_oRestrict (V := V) (CoordObj.relabel_neZero _ hX) ho.1
    exact (Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) hne ho).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ_ext o U hU
    dsimp only []
    have hpin := h1 (fun n e => Q.val ⟨n, e⟩) ⟨Q, fun _ _ => rfl, hQ_ext⟩ o U.dims U.entry hU
    dsimp only [] at hpin
    let n_V : Fin (d + 1) → ℕ := fun s => U.dims s * eoyDims o s
    let V_ent : (∀ s : Fin (d + 1), Fin (n_V s)) → K := CoordObj.kronCoord U.entry (eoyCoord o)
    let edge01Dims : Fin (d + 2) → ℕ :=
      fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
    let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
      fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
    have hV_eq : (⟨n_V, V_ent⟩ : CoordObj K (d + 1)) =
        CoordObj.kron U (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := by
      rw [← heoy_eq o]
    have hV_ne : (⟨n_V, V_ent⟩ : CoordObj K (d + 1)).NeZero :=
      ValuedPrice.kron_neZero (X := U) (Y := ⟨eoyDims o, eoyCoord o⟩) hU (heoy_ne o)
    have h0 := hpadS_eq Q (0 : Fin 2) ⟨n_V, V_ent⟩ hV_ne
    have h1' := hpadS_eq Q (1 : Fin 2) ⟨n_V, V_ent⟩ hV_ne
    have hedge01_eq : (⟨edge01Dims, edge01Coord⟩ : CoordObj K (d + 2)) =
        CoordObj.edge (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) 2 := by
      have hne01 : Fin.natAdd d (0 : Fin 2) ≠ Fin.natAdd d (1 : Fin 2) := fun h => by
        have := congrArg Fin.val h; simp at this
      rw [CoordObj.edge, if_neg hne01]
    have hdist_eq : Price.dist (some (Q.restrictToF ι hιO hD (by omega)))
          (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) =
        Q.val ⟨edge01Dims, edge01Coord⟩ / Real.log 2 := by
      have hedge := Q.val_edge_eq_dist ι hιO hD (by omega)
        (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) (by omega : 0 < 2)
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [← hedge01_eq] at hedge
      exact (eq_div_iff hlog2).mpr hedge.symm
    change P.betaVal ⟨n_V, V_ent⟩ ≤
      (1 / 2) * Q.val _ + (1 / 2) * Q.val _ - cD D * (Q.val ⟨edge01Dims, edge01Coord⟩ / Real.log 2) ^ 2 at hpin
    rw [h0, h1', hV_eq, ← hdist_eq] at hpin
    exact hpin
  · intro r V_fam hV
    obtain ⟨Q, hQ_ext, hQ_min⟩ := h2 r (fun k => (V_fam k).dims) (fun k => (V_fam k).entry) hV
    exact ⟨Q, hQ_ext, fun k => by rw [← hpadS_eq Q k (V_fam k) (hV k)]; exact hQ_min k⟩
  · intro r o n_U' U_fam hU V_fam P₀ hP₀_ext hP₀_min T hT n hn
    dsimp only []
    let n_V : Fin (d + 1) → ℕ := fun s => n_U' s * eoyDims o s
    let V_fam_raw : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => CoordObj.kronCoord (U_fam k) (eoyCoord o)
    have hV_eq : ∀ k : Fin r, (⟨n_V, V_fam_raw k⟩ : CoordObj K (d + 1)) =
        CoordObj.kron ⟨n_U', U_fam k⟩ (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := fun k => by
      rw [← heoy_eq o]
    have hV_ne : ∀ k : Fin r, (⟨n_V, V_fam_raw k⟩ : CoordObj K (d + 1)).NeZero :=
      fun k => ValuedPrice.kron_neZero (X := ⟨n_U', U_fam k⟩) (Y := ⟨eoyDims o, eoyCoord o⟩) (hU k) (heoy_ne o)
    have hmin_raw : ∀ k : Fin r,
        P₀.val ⟨Fin.addCases (fun i => n_V (Fin.castAdd 1 i)) (fun j => if j = k then n_V (Fin.last d) else 1),
          fun idx => V_fam_raw k (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))⟩ =
        P.betaVal ⟨n_V, V_fam_raw k⟩ := fun k => by
      rw [hpadS_eq P₀ k ⟨n_V, V_fam_raw k⟩ (hV_ne k), hV_eq k]
      exact hP₀_min k
    have hct := h3 r o n_U' U_fam hU P₀ hP₀_ext hmin_raw T hT n hn
    let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
      Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
        (fun _ i => Fin.elim0 i)
        (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
    let starDims : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
    let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
      fun idx =>
        ∏ k : Fin r,
          V_fam_raw k (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
            (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
    obtain ⟨eW, heW⟩ := ValuedPrice.modeEquiv_kronFold_starProd (K := K) V_fam_raw
    have heW' : ∀ idx, (CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam_raw k⟩).entry idx =
        (⟨starDims, starEnt⟩ : CoordObj K (d + r)).entry (fun s => eW s (idx s)) := fun idx => by
      rw [heW idx]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; funext s
      refine Fin.lastCases (motive := fun s =>
          Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (eW (Fin.natAdd d k) (idx (Fin.natAdd d k))))
            (fun i => (ValuedPrice.powEquiv (n_V (Fin.castAdd 1 i)) r)
              (Fin.cast (Fin.addCases_left i) (eW (Fin.castAdd r i) (idx (Fin.castAdd r i)))) k) s =
          Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (eW (Fin.natAdd d k) (idx (Fin.natAdd d k))))
            (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (eW (Fin.castAdd r i) (idx (Fin.castAdd r i)))) k) s)
        (by rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact congrFun (ValuedPrice.powEquiv_toFun_eq_decodePow (n_V (Fin.castAdd 1 i)) r _) k) s
    let W_fold_obj : CoordObj K (d + r) :=
      CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam_raw k⟩
    obtain ⟨eWn, heWn⟩ := ValuedPrice.modeEquiv_kronPow (K := K)
      (A := W_fold_obj) (B := ⟨starDims, starEnt⟩) eW heW' n
    obtain ⟨eWT, heWT⟩ := ValuedPrice.modeEquiv_kron (K := K)
      (A₁ := CoordObj.kronPow W_fold_obj n)
      (B₁ := CoordObj.kronPow ⟨starDims, starEnt⟩ n)
      (A₂ := T) (B₂ := T) eWn heWn (fun _ => Equiv.refl _) (fun _ => rfl)
    have hbeta_eq := ValuedPrice.betaVal_congr_modeEquiv P eWT heWT
    dsimp only [] at hct
    change P₀.val T - _ ≤
      P.betaVal (CoordObj.kron (CoordObj.kronPow ⟨starDims, starEnt⟩ n) T) -
        (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam_raw k⟩ ∧
      P.betaVal (CoordObj.kron (CoordObj.kronPow ⟨starDims, starEnt⟩ n) T) -
        (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam_raw k⟩ ≤
      P₀.val T at hct
    rw [← hbeta_eq] at hct
    have hW_obj_eq : W_fold_obj = CoordObj.kronFold r (fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
          (CoordObj.kron ⟨n_U', U_fam k⟩
            (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)))) := by
      dsimp only [W_fold_obj]; congr 1; funext k; rw [hV_eq k]
    rw [hW_obj_eq] at hct
    have hsum_eq : (∑ k : Fin r, P.betaVal ⟨n_V, V_fam_raw k⟩) =
        ∑ k : Fin r, P.betaVal (CoordObj.kron ⟨n_U', U_fam k⟩
          (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))) :=
      Finset.sum_congr rfl fun k _ => by rw [hV_eq k]
    rw [hsum_eq] at hct
    exact hct
  · intro r r' o hr f n_U' U_fam hU V_fam P₁ hP₁_ext hP₁_min P₂ hP₂_ext hP₂_min T hT
    let n_V : Fin (d + 1) → ℕ := fun s => n_U' s * eoyDims o s
    let V_fam_raw : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => CoordObj.kronCoord (U_fam j) (eoyCoord o)
    have hV_eq : ∀ j : Fin r', (⟨n_V, V_fam_raw j⟩ : CoordObj K (d + 1)) =
        CoordObj.kron ⟨n_U', U_fam j⟩ (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := fun j => by
      rw [← heoy_eq o]
    have hV_ne : ∀ j : Fin r', (⟨n_V, V_fam_raw j⟩ : CoordObj K (d + 1)).NeZero :=
      fun j => ValuedPrice.kron_neZero (X := ⟨n_U', U_fam j⟩) (Y := ⟨eoyDims o, eoyCoord o⟩) (hU j) (heoy_ne o)
    have h1_min : ∀ k : Fin r,
        P₁.val ⟨Fin.addCases (fun i => n_V (Fin.castAdd 1 i)) (fun j => if j = k then n_V (Fin.last d) else 1),
          fun idx => V_fam_raw (f k) (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))⟩ =
        P.betaVal ⟨n_V, V_fam_raw (f k)⟩ := fun k => by
      rw [hpadS_eq P₁ k ⟨n_V, V_fam_raw (f k)⟩ (hV_ne (f k)), hV_eq (f k)]
      exact hP₁_min k
    have h2_min : ∀ j : Fin r',
        P₂.val ⟨Fin.addCases (fun i => n_V (Fin.castAdd 1 i)) (fun i => if i = j then n_V (Fin.last d) else 1),
          fun idx => V_fam_raw j (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast ((Fin.addCases_right j).trans (if_pos rfl)) (idx (Fin.natAdd d j)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r' i))))⟩ =
        P.betaVal ⟨n_V, V_fam_raw j⟩ := fun j => by
      rw [hpadS_eq P₂ j ⟨n_V, V_fam_raw j⟩ (hV_ne j), hV_eq j]
      exact hP₂_min j
    exact h4 hr f o n_U' U_fam hU P₁ P₂ hP₁_ext h1_min hP₂_ext h2_min T hT

private structure PolyCoordObj (K : Type) [CommRing K] (m : ℕ) where
  dims : Fin m → ℕ
  poly : (∀ s : Fin m, Fin (dims s)) → Polynomial K

namespace PolyCoordObj

variable {K : Type} [CommRing K]

private noncomputable def eval {m : ℕ} (P : PolyCoordObj K m) (c : K) : CoordObj K m where
  dims := P.dims
  entry idx := (P.poly idx).eval c

private noncomputable def deg {m : ℕ} (P : PolyCoordObj K m) : ℕ :=
  Finset.univ.sup fun idx => (P.poly idx).natDegree

private noncomputable def coeffAt {m : ℕ} (P : PolyCoordObj K m) (ℓ : Fin (P.deg + 1))
    (idx : ∀ s : Fin m, Fin (P.dims s)) : K :=
  (P.poly idx).coeff ℓ.1

private lemma eval_eq_sum {m : ℕ} (P : PolyCoordObj K m) (c : K)
    (idx : ∀ s : Fin m, Fin (P.dims s)) :
    (P.eval c).entry idx = ∑ ℓ : Fin (P.deg + 1), c ^ ℓ.1 * P.coeffAt ℓ idx := by
  dsimp only [eval, coeffAt]
  have hlt : (P.poly idx).natDegree < P.deg + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun idx => (P.poly idx).natDegree) (Finset.mem_univ idx))
  rw [Polynomial.eval_eq_sum_range' hlt,
    Fin.sum_univ_eq_sum_range (fun k => c ^ k * (P.poly idx).coeff k)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private noncomputable def const {m : ℕ} (X : CoordObj K m) : PolyCoordObj K m where
  dims := X.dims
  poly idx := Polynomial.C (X.entry idx)

private lemma eval_const {m : ℕ} (X : CoordObj K m) (c : K) :
    (const X).eval c = X := by
  dsimp only [const, eval]; congr 1; funext idx; exact Polynomial.eval_C

private noncomputable def kron {m : ℕ} (P Q : PolyCoordObj K m) : PolyCoordObj K m where
  dims s := P.dims s * Q.dims s
  poly idx :=
    P.poly (fun s => (finProdFinEquiv.symm (idx s)).1) *
    Q.poly (fun s => (finProdFinEquiv.symm (idx s)).2)

private lemma eval_kron {m : ℕ} (P Q : PolyCoordObj K m) (c : K) :
    (P.kron Q).eval c = CoordObj.kron (P.eval c) (Q.eval c) := by
  dsimp only [kron, eval, CoordObj.kron, CoordObj.kronCoord]
  congr 1; funext idx; exact Polynomial.eval_mul

private noncomputable def one {m : ℕ} : PolyCoordObj K m := const CoordObj.one

private noncomputable def kronPow {m : ℕ} (P : PolyCoordObj K m) : ℕ → PolyCoordObj K m
  | 0 => one
  | n + 1 => kron (kronPow P n) P

private lemma eval_kronPow {m : ℕ} (P : PolyCoordObj K m) (n : ℕ) (c : K) :
    (P.kronPow n).eval c = CoordObj.kronPow (P.eval c) n := by
  induction n with
  | zero =>
    have hzero : ∀ (d₀ : Fin m → ℕ) (hd : d₀ = fun _ => 1) (e : (∀ s, Fin (d₀ s)) → K),
        (∀ idx, e idx = 1) → ({ dims := fun _ => 1, entry := fun _ => (1 : K) } : CoordObj K m) = ⟨d₀, e⟩ := by
      rintro d₀ rfl e he; congr 1; funext idx; exact (he idx).symm
    have h1 : (P.kronPow 0).eval c = ({ dims := fun _ => 1, entry := fun _ => (1 : K) } : CoordObj K m) := by
      dsimp only [kronPow, one, const, eval, CoordObj.one]; congr 1; funext _; exact Polynomial.eval_C
    rw [h1]
    exact hzero (fun s => P.dims s ^ 0) (funext fun _ => pow_zero _) _ (fun _ => rfl)
  | succ n ihn =>
    change (kron (kronPow P n) P).eval c = CoordObj.kron (CoordObj.kronPow (P.eval c) n) (P.eval c)
    rw [eval_kron, ihn]

private noncomputable def kronFold {m : ℕ} (q : ℕ) (P : Fin q → PolyCoordObj K m) : PolyCoordObj K m :=
  Fin.foldl q (fun acc r => kron acc (P r)) one

private lemma eval_kronFold {m : ℕ} (q : ℕ) (P : Fin q → PolyCoordObj K m) (c : K) :
    (kronFold q P).eval c = CoordObj.kronFold q (fun r => (P r).eval c) := by
  induction q with
  | zero =>
    rw [kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
    exact eval_const CoordObj.one c
  | succ q ihq =>
    rw [kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last, eval_kron]
    exact congrArg (fun X => CoordObj.kron X _) (ihq fun r => P r.castSucc)

private noncomputable def relabel {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) (P : PolyCoordObj K m₁) :
    PolyCoordObj K m₂ where
  dims j := ∏ i : { i : Fin m₁ // f i = j }, P.dims i.1
  poly idx₂ := P.poly ((CoordObj.relabelIdxEquiv f P.dims).symm idx₂)

private lemma eval_relabel {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) (P : PolyCoordObj K m₁) (c : K) :
    (P.relabel f).eval c = CoordObj.relabel f (P.eval c) := rfl

private noncomputable def compAffine {m : ℕ} (P : PolyCoordObj K m) (a b : K) : PolyCoordObj K m where
  dims := P.dims
  poly idx := (P.poly idx).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)

private lemma eval_compAffine {m : ℕ} (P : PolyCoordObj K m) (a b c : K) :
    (P.compAffine a b).eval c = P.eval (a + b * c) := by
  dsimp only [compAffine, eval]; congr 1; funext idx
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Coefficient invariance predicate under a ring automorphism `σ : K →+* K`. -/
private def FixedBy {m : ℕ} (σ : K →+* K) (P : PolyCoordObj K m) : Prop :=
  ∀ idx, (P.poly idx).map σ = P.poly idx

private lemma fixedBy_coeffAt {m : ℕ} {σ : K →+* K} {P : PolyCoordObj K m}
    (hP : P.FixedBy σ) (ℓ : Fin (P.deg + 1)) (idx : ∀ s, Fin (P.dims s)) :
    σ (P.coeffAt ℓ idx) = P.coeffAt ℓ idx := by
  dsimp only [coeffAt]
  rw [← Polynomial.coeff_map, hP idx]

private lemma fixedBy_const {m : ℕ} {σ : K →+* K} {X : CoordObj K m}
    (hX : ∀ idx, σ (X.entry idx) = X.entry idx) : (const X).FixedBy σ := fun idx => by
  dsimp only [const]; rw [Polynomial.map_C, hX idx]

private lemma fixedBy_one {m : ℕ} {σ : K →+* K} : (one (K := K) (m := m)).FixedBy σ :=
  fixedBy_const fun _ => map_one σ

private lemma fixedBy_kron {m : ℕ} {σ : K →+* K} {P Q : PolyCoordObj K m}
    (hP : P.FixedBy σ) (hQ : Q.FixedBy σ) : (P.kron Q).FixedBy σ := fun idx => by
  dsimp only [kron]; rw [Polynomial.map_mul, hP, hQ]

private lemma fixedBy_kronPow {m : ℕ} {σ : K →+* K} {P : PolyCoordObj K m}
    (hP : P.FixedBy σ) (n : ℕ) : (P.kronPow n).FixedBy σ := by
  induction n with
  | zero => exact fixedBy_one
  | succ n ihn => exact fixedBy_kron ihn hP

private lemma fixedBy_kronFold {m : ℕ} {σ : K →+* K} {q : ℕ} {P : Fin q → PolyCoordObj K m}
    (hP : ∀ r, (P r).FixedBy σ) : (kronFold q P).FixedBy σ := by
  induction q with
  | zero => rw [kronFold, Fin.foldl_zero]; exact fixedBy_one
  | succ q ihq => rw [kronFold, Fin.foldl_succ_last]; exact fixedBy_kron (ihq fun r => hP r.castSucc) (hP (Fin.last q))

private lemma fixedBy_relabel {m₁ m₂ : ℕ} {σ : K →+* K} (f : Fin m₁ → Fin m₂)
    {P : PolyCoordObj K m₁} (hP : P.FixedBy σ) : (P.relabel f).FixedBy σ := fun _ => hP _

private lemma fixedBy_compAffine {m : ℕ} {σ : K →+* K} {P : PolyCoordObj K m}
    {a b : K} (hP : P.FixedBy σ) (ha : σ a = a) (hb : σ b = b) : (P.compAffine a b).FixedBy σ := fun idx => by
  dsimp only [compAffine]
  rw [Polynomial.map_comp, hP idx, Polynomial.map_add, Polynomial.map_C, ha,
    Polynomial.map_mul, Polynomial.map_C, hb, Polynomial.map_X]

private lemma exists_coeffAt_ne_zero {m : ℕ} {P : PolyCoordObj K m} {c : K}
    (h : (P.eval c).NeZero) : ∃ ℓ : Fin (P.deg + 1), ∃ idx, P.coeffAt ℓ idx ≠ 0 := by
  obtain ⟨idx, hidx⟩ := h
  rw [P.eval_eq_sum c idx] at hidx
  by_contra hall; push Not at hall
  apply hidx
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [hall ℓ idx, mul_zero]

end PolyCoordObj

/-- Abstract valued-field Laurent context matching `laurent_lift_and_star` without concrete `MvPolynomial`/`FractionRing` unfolding. -/
private structure LaurentCtx (F : Type) [Field F] [Infinite F] (K : Type) [Field K] (ι : F →+* K)
    {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd) where
  ν : K → WithTop ℚ
  tPow : ℚ → K
  varU : Option ℕ → K
  σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K)
  p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ
  ν_zero : ν 0 = ⊤
  ν_eq_top : ∀ x : K, ν x = ⊤ ↔ x = 0
  ν_mul : ∀ x y : K, ν (x * y) = ν x + ν y
  ν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x : K, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q
  ν_ι : ∀ a : F, (0 : WithTop ℚ) ≤ ν (ι a)
  ν_varU : ∀ u : Option ℕ, ν (varU u) = 0
  σ_F : ∀ π (a : F), σ_K π (ι a) = ι a
  σ_tPow : ∀ π (q : ℚ), σ_K π (tPow q) = tPow q
  σ_varU : ∀ π (u : Option ℕ), σ_K π (varU u) = varU (π u)
  σ_ν : ∀ π (x : K), ν (σ_K π x) = ν x
  σ_one : σ_K 1 = RingEquiv.refl K
  σ_mul : ∀ π₁ π₂ (x : K), σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)
  p_perm : ∀ π (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), p n (fun idx => σ_K π (c idx)) = p n c
  σ_fin_supp : ∀ x : K, ∃ S : Finset (Option ℕ), ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x
  p_mono : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
    (∃ idx, c₁ idx ≠ 0) →
    (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
      (∀ s i j, (0 : WithTop ℚ) ≤ ν (M s i j)) ∧
      ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
    p n₁ c₁ ≤ p n₂ c₂
  p_kron : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s * n₂ s) (CoordObj.kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂
  p_add : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s + n₂ s) (CoordObj.addCoord c₁ c₂) =
      H.scale * Real.log (Real.exp (p n₁ c₁ / H.scale) + Real.exp (p n₂ c₂ / H.scale))
  p_diag : ∀ r : ℕ, 0 < r → p (fun _ => r) (CoordObj.diagCoord r) = H.scale * Real.log (r : ℝ)
  p_smul : ∀ (a : K) (r : ℚ), ν a = ↑r →
    ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
    p n (fun idx => a * c idx) = p n c - (r : ℝ)
  p_on_F : ∀ (n : Fin d → ℕ) (c_F : (∀ s, Fin (n s)) → F), (∃ idx, c_F idx ≠ 0) →
    p n (fun idx => ι (c_F idx)) = Price.eval (some H) (coordTensor F n c_F)
  betaP_eq_betaPF : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
    (∃ idx, c idx ≠ 0) →
    sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, (0 : WithTop ℚ) ≤ ν (ξ j i)) ∧
      (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord c n) ξ idx_d ≠ 0) ∧
      r = p (fun i => dims (Fin.castAdd m i) ^ n)
            (CoordObj.closeCoord (CoordObj.kronPowCoord c n) ξ) / (n : ℝ) } =
    sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n) → F),
      let ξ := fun j i => ι (ξ₀ j i)
      (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord c n) ξ idx_d ≠ 0) ∧
      r = p (fun i => dims (Fin.castAdd m i) ^ n)
            (CoordObj.closeCoord (CoordObj.kronPowCoord c n) ξ) / (n : ℝ) }
  star : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
      (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
      (S_var : Finset (Option ℕ)),
    (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
    (∀ ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
    let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    let P (c : K) : ℝ :=
      sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
        (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n) → K),
        (∀ j i, (0 : WithTop ℚ) ≤ ν (ξ j i)) ∧
        (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord (Teval c) n) ξ idx_d ≠ 0) ∧
        r = p (fun i => dims (Fin.castAdd m i) ^ n)
              (CoordObj.closeCoord (CoordObj.kronPowCoord (Teval c) n) ξ) / (n : ℝ) }
    (∀ u₁ u₂ : Option ℕ, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
    (∀ u : Option ℕ, u ∉ S_var →
      (∃ idx, Teval (varU u) idx ≠ 0) ∧
      (∀ c : K, (0 : WithTop ℚ) ≤ ν c → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
      P (varU u) =
        sSup { r : ℝ | ∃ a : F, (∃ idx, Teval (ι a) idx ≠ 0) ∧ r = P (ι a) }) ∧
    (∀ (u : Option ℕ) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
      P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
      P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
    (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : Option ℕ),
      u ∉ S_var →
      (∀ j : Fin k, (0 : WithTop ℚ) ≤ ν (c j)) →
      (∀ j : Fin k, ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
      (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
      (∀ j : Fin k, 0 < r j) →
      0 < r_inf →
      (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
      ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
        (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
      (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ))

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F] {K : Type} [Field K] {ι : F →+* K}
variable {d : ℕ} {hd : 1 < d} {H : ScalePrice F d hd}
variable (L : LaurentCtx F K ι hd H)

private noncomputable def V : VField K where
  ν := L.ν
  tPow := L.tPow
  ν_zero := L.ν_zero
  ν_eq_top_iff := L.ν_eq_top
  ν_mul := L.ν_mul
  ν_add := L.ν_add
  ν_neg := L.ν_neg
  ν_tPow := L.ν_tPow

private noncomputable def pVal : ValuedPrice L.V H.scale d where
  val X := L.p X.dims X.entry
  mono hX hXY := L.p_mono _ _ _ _ hX hXY
  kron_add hX hY := L.p_kron _ _ _ _ hX hY
  direct_add hX hY := L.p_add _ _ _ _ hX hY
  diag_val q hq := L.p_diag q hq
  smul_val := fun a q ha {_X} hX => L.p_smul a q ha _ _ hX

private lemma algebraMap_F_mem_O (a : F) : ι a ∈ L.V.O := L.ν_ι a

private noncomputable def sVar : K := L.varU none
private noncomputable def uVar (n : ℕ) : K := L.varU (some n)
private def liftPerm (π : Equiv.Perm ℕ) : Equiv.Perm (Option ℕ) := Equiv.optionCongr π

private lemma liftPerm_none (π : Equiv.Perm ℕ) : liftPerm π none = none := rfl
private lemma liftPerm_some (π : Equiv.Perm ℕ) (n : ℕ) : liftPerm π (some n) = some (π n) := rfl

private lemma sVar_mem_O : L.sVar ∈ L.V.O := by
  change (0 : WithTop ℚ) ≤ L.ν (L.varU none); rw [L.ν_varU]

private lemma uVar_mem_O (n : ℕ) : L.uVar n ∈ L.V.O := by
  change (0 : WithTop ℚ) ≤ L.ν (L.varU (some n)); rw [L.ν_varU]

/-- Subfield `K_0 = Frac(F(U_0)[t^ℚ]) ⊂ K` of elements not depending on `s = none`. -/
private def K0 : Set (K) :=
  { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → L.σ_K π x = x }

private def O0 : Set (K) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) ≤ L.ν x }
private def J : Set (K) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) < L.ν x }

private lemma K0_zero : (0 : K) ∈ L.K0 := ⟨∅, fun π _ => map_zero (L.σ_K π)⟩
private lemma K0_one : (1 : K) ∈ L.K0 := ⟨∅, fun π _ => map_one (L.σ_K π)⟩
private lemma K0_algebraMap_F (a : F) : ι a ∈ L.K0 := ⟨∅, fun π _ => L.σ_F π a⟩
private lemma K0_tPow (q : ℚ) : L.tPow q ∈ L.K0 := ⟨∅, fun π _ => L.σ_tPow π q⟩
private lemma K0_uVar (n : ℕ) : L.uVar n ∈ L.K0 :=
  ⟨{n}, fun π hπ => by dsimp only [uVar]; rw [L.σ_varU, hπ n (Finset.mem_singleton_self n)]⟩

private lemma K0_add {x y : K} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x + y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_add, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_neg {x : K} (hx : x ∈ L.K0) : -x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_neg, hSx π hπ]⟩

private lemma K0_sub {x y : K} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x - y ∈ L.K0 := by
  rw [sub_eq_add_neg]; exact L.K0_add hx (L.K0_neg hy)

private lemma K0_mul {x y : K} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x * y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_mul, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_inv {x : K} (hx : x ∈ L.K0) : x⁻¹ ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_inv₀, hSx π hπ]⟩

private lemma K0_perm (τ : Equiv.Perm ℕ) {x : K} (hx : x ∈ L.K0) :
    L.σ_K (liftPerm τ) x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx
  refine ⟨Sx.image τ, fun π hπ => ?_⟩
  let ρ : Equiv.Perm (Option ℕ) := (liftPerm τ)⁻¹ * π * liftPerm τ
  have hρ : ∀ n ∈ Sx, ρ (some n) = some n := fun n hn => by
    dsimp only [ρ, Equiv.Perm.mul_apply]
    rw [liftPerm_some, hπ (τ n) (Finset.mem_image_of_mem τ hn)]
    change (liftPerm τ)⁻¹ (liftPerm τ (some n)) = some n
    exact (liftPerm τ).symm_apply_apply (some n)
  have h1 := hSx ρ hρ
  have hcomp : π * liftPerm τ = liftPerm τ * ρ := by
    simp only [ρ, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← L.σ_mul, hcomp, L.σ_mul, h1]


private lemma J_zero : (0 : K) ∈ L.J := ⟨L.K0_zero, by rw [L.ν_zero]; exact WithTop.coe_lt_top 0⟩

private lemma J_add {x y : K} (hx : x ∈ L.J) (hy : y ∈ L.J) : x + y ∈ L.J :=
  ⟨L.K0_add hx.1 hy.1, lt_of_lt_of_le (lt_min hx.2 hy.2) (L.ν_add x y)⟩

private lemma J_neg {x : K} (hx : x ∈ L.J) : -x ∈ L.J :=
  ⟨L.K0_neg hx.1, by rw [L.ν_neg]; exact hx.2⟩

private lemma J_sub {x y : K} (hx : x ∈ L.J) (hy : y ∈ L.J) : x - y ∈ L.J := by
  rw [sub_eq_add_neg]; exact L.J_add hx (L.J_neg hy)

private lemma J_mul_O0 {x y : K} (hx : x ∈ L.J) (hy : y ∈ L.O0) : x * y ∈ L.J := by
  refine ⟨L.K0_mul hx.1 hy.1, ?_⟩
  rw [L.ν_mul]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [L.ν_zero, WithTop.top_add]; exact WithTop.coe_lt_top 0
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [L.ν_zero, WithTop.add_top]; exact WithTop.coe_lt_top 0
    · obtain ⟨qx, hqx⟩ := L.V.ν_eq_coe_of_ne_zero hx0
      obtain ⟨qy, hqy⟩ := L.V.ν_eq_coe_of_ne_zero hy0
      change L.ν x = ↑qx at hqx; change L.ν y = ↑qy at hqy
      rw [hqx, hqy, ← WithTop.coe_add]
      have h1 : (0 : ℚ) < qx := WithTop.coe_lt_coe.mp (hqx ▸ hx.2)
      have h2 : (0 : ℚ) ≤ qy := WithTop.coe_le_coe.mp (hqy ▸ hy.2)
      exact WithTop.coe_lt_coe.mpr (by linarith)

private lemma J_perm (τ : Equiv.Perm ℕ) {x : K} (hx : x ∈ L.J) :
    L.σ_K (liftPerm τ) x ∈ L.J :=
  ⟨L.K0_perm τ hx.1, by rw [L.σ_ν]; exact hx.2⟩


/-- Shift invariance of `betaVal` on `PolyCoordObj` with coefficients in `L.K0`:
for every `w ∈ L.O0`, `betaVal (P.eval (sVar + w)) = betaVal (P.eval sVar)`. -/
private lemma betaVal_shift_invariant {m : ℕ} (P : PolyCoordObj (K) (d + m))
    (hP_ne : ∃ idx, P.poly idx ≠ 0)
    (hP_K0 : ∀ idx (k : ℕ), (P.poly idx).coeff k ∈ L.K0)
    (w : K) (hw : w ∈ L.O0) :
    (P.eval (L.sVar + w)).NeZero ∧
      L.pVal.betaVal (P.eval (L.sVar + w)) = L.pVal.betaVal (P.eval L.sVar) := by
  -- Collect finite `ℕ`-support `S_nat` of all coefficients of `P` and `w`
  have hP_supp : ∀ idx (ℓ : Fin (P.deg + 1)), ∃ S : Finset ℕ,
      ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → L.σ_K π (P.coeffAt ℓ idx) = P.coeffAt ℓ idx :=
    fun idx ℓ => hP_K0 idx ℓ.1
  choose S_coeff hS_coeff using hP_supp
  obtain ⟨Sw, hSw⟩ := hw.1
  let S_nat : Finset ℕ := Sw ∪ Finset.univ.biUnion fun idx => Finset.univ.biUnion fun ℓ => S_coeff idx ℓ
  let S_var : Finset (Option ℕ) := S_nat.image some
  have hnone_not : (none : Option ℕ) ∉ S_var := by simp [S_var]
  have hP_fix : ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → P.FixedBy (L.σ_K π).toRingHom := by
    intro π hπ idx
    ext k
    rw [Polynomial.coeff_map]
    by_cases hk : k ≤ P.deg
    · exact hS_coeff idx ⟨k, Nat.lt_succ_of_le hk⟩ π fun n hn =>
        hπ (some n) (Finset.mem_image_of_mem some (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, hn⟩⟩)))
    · have hle : (P.poly idx).natDegree ≤ P.deg :=
        Finset.le_sup (f := fun idx => (P.poly idx).natDegree) (Finset.mem_univ idx)
      have hgt : (P.poly idx).natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  have hw_fix : ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → L.σ_K π w = w := fun π hπ =>
    hSw π fun n hn => hπ (some n) (Finset.mem_image_of_mem some (Finset.mem_union_left _ hn))
  have hP_nz : ∃ ℓ : Fin (P.deg + 1), ∃ idx, P.coeffAt ℓ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hP_ne
    have hdeg_le : (P.poly idx).natDegree ≤ P.deg :=
      Finset.le_sup (f := fun idx => (P.poly idx).natDegree) (Finset.mem_univ idx)
    exact ⟨⟨(P.poly idx).natDegree, Nat.lt_succ_of_le hdeg_le⟩, idx,
      Polynomial.leadingCoeff_ne_zero.mpr hidx⟩
  -- Apply `L.star` to `P` (at `c = sVar + w`) and to `P₂ = P.compAffine w 1` (at `c = sVar - w`)
  have hstar1 := (L.star m P.dims P.deg P.coeffAt S_var hP_nz
    (fun ℓ idx π hπ => PolyCoordObj.fixedBy_coeffAt (hP_fix π hπ) ℓ idx)).2.1 none hnone_not
  let P₂ := P.compAffine w 1
  have hP₂_eval : ∀ c : K, P₂.eval c = P.eval (w + 1 * c) := fun c => P.eval_compAffine w 1 c
  have hP₂_nz : ∃ ℓ : Fin (P₂.deg + 1), ∃ idx, P₂.coeffAt ℓ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hstar1.1
    have h1 : (P.eval L.sVar).NeZero := ⟨idx, by rw [P.eval_eq_sum]; exact hidx⟩
    have h2 : (P₂.eval (L.sVar - w)).NeZero := by
      rw [hP₂_eval]; simpa [one_mul, add_sub_cancel] using h1
    exact PolyCoordObj.exists_coeffAt_ne_zero h2
  have hP₂_fix : ∀ ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_var, π v = v) → L.σ_K π (P₂.coeffAt ℓ idx) = P₂.coeffAt ℓ idx :=
    fun ℓ idx π hπ => PolyCoordObj.fixedBy_coeffAt (PolyCoordObj.fixedBy_compAffine (hP_fix π hπ) (hw_fix π hπ) (map_one _)) ℓ idx
  have hstar2 := (L.star m P₂.dims P₂.deg P₂.coeffAt S_var hP₂_nz hP₂_fix).2.1 none hnone_not
  have hne_sw : (P.eval (L.sVar + w)).NeZero := by
    obtain ⟨idx, hidx⟩ := hstar2.1
    have h1 : (P₂.eval L.sVar).NeZero := ⟨idx, by rw [P₂.eval_eq_sum]; exact hidx⟩
    rw [hP₂_eval, one_mul, add_comm w L.sVar] at h1; exact h1
  have hne_s : (P.eval L.sVar).NeZero := by
    obtain ⟨idx, hidx⟩ := hstar1.1
    exact ⟨idx, by rw [P.eval_eq_sum]; exact hidx⟩
  have hsw_O : (0 : WithTop ℚ) ≤ L.ν (L.sVar + w) :=
    le_trans (le_min L.sVar_mem_O hw.2) (L.ν_add _ _)
  have hsmw_O : (0 : WithTop ℚ) ≤ L.ν (L.sVar - w) := by
    rw [sub_eq_add_neg]
    exact le_trans (le_min L.sVar_mem_O (by rw [L.ν_neg]; exact hw.2)) (L.ν_add _ _)
  have hle1 : L.pVal.betaVal (P.eval (L.sVar + w)) ≤ L.pVal.betaVal (P.eval L.sVar) := by
    have h1 := hstar1.2.1 (L.sVar + w) hsw_O (by
      obtain ⟨idx, hidx⟩ := hne_sw
      exact ⟨idx, by dsimp only []; rw [← P.eval_eq_sum (L.sVar + w) idx]; exact hidx⟩)
    have heq_f : ∀ c : K, (fun idx => ∑ ℓ : Fin (P.deg + 1), c ^ ℓ.1 * P.coeffAt ℓ idx) = (P.eval c).entry :=
      fun c => funext fun idx => (P.eval_eq_sum c idx).symm
    simp only [heq_f] at h1
    exact h1
  have hle2 : L.pVal.betaVal (P.eval L.sVar) ≤ L.pVal.betaVal (P.eval (L.sVar + w)) := by
    have hP₂_ne : (P₂.eval (L.sVar - w)).NeZero := by
      rw [hP₂_eval, one_mul, add_sub_cancel]; exact hne_s
    have h2 := hstar2.2.1 (L.sVar - w) hsmw_O (by
      obtain ⟨idx, hidx⟩ := hP₂_ne
      exact ⟨idx, by dsimp only []; rw [← P₂.eval_eq_sum (L.sVar - w) idx]; exact hidx⟩)
    have heq_f2 : ∀ c : K, (fun idx => ∑ ℓ : Fin (P₂.deg + 1), c ^ ℓ.1 * P₂.coeffAt ℓ idx) = (P₂.eval c).entry :=
      fun c => funext fun idx => (P₂.eval_eq_sum c idx).symm
    simp only [heq_f2] at h2
    change L.pVal.betaVal (P₂.eval (L.sVar - w)) ≤ L.pVal.betaVal (P₂.eval L.sVar) at h2
    rw [hP₂_eval, hP₂_eval, one_mul, one_mul, add_sub_cancel, add_comm w L.sVar] at h2
    exact h2
  exact ⟨hne_sw, le_antisymm hle1 hle2⟩

/-- Permutation invariance of `L.pVal.betaVal` under `L.σ_K π`. -/
private lemma betaVal_perm {m : ℕ} (π : Equiv.Perm (Option ℕ)) (X : CoordObj (K) (d + m)) :
    L.pVal.betaVal ⟨X.dims, fun idx => L.σ_K π (X.entry idx)⟩ = L.pVal.betaVal X := by
  let X' : CoordObj (K) (d + m) := ⟨X.dims, fun idx => L.σ_K π (X.entry idx)⟩
  have hpow_σ : ∀ (q : ℕ) (idx : ∀ s, Fin (X.dims s ^ q)),
      (CoordObj.kronPow X' q).entry idx = L.σ_K π ((CoordObj.kronPow X q).entry idx) := by
    intro q; induction q with
    | zero => intro _; change (1 : K) = L.σ_K π 1; exact (map_one _).symm
    | succ q ihq =>
      intro idx
      change (CoordObj.kronPow X' q).entry _ * X'.entry _ = L.σ_K π ((CoordObj.kronPow X q).entry _ * X.entry _)
      rw [ihq, map_mul]
  have hset_eq :
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (X'.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ L.V.O) ∧ (CoordObj.close (CoordObj.kronPow X' n) ξ).NeZero ∧
          r = L.pVal.val (CoordObj.close (CoordObj.kronPow X' n) ξ) / (n : ℝ) } =
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ L.V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
          r = L.pVal.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) } := by
    ext r; constructor
    · rintro ⟨n, hn, ξ, hξO, hcl, rfl⟩
      let ξ₀ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K := fun j i => (L.σ_K π).symm (ξ j i)
      have hξ₀O : ∀ j i, ξ₀ j i ∈ L.V.O := fun j i => by
        change (0 : WithTop ℚ) ≤ L.ν ((L.σ_K π).symm (ξ j i))
        have hinv : (L.σ_K π).symm (ξ j i) = L.σ_K π⁻¹ (ξ j i) := by
          apply (L.σ_K π).injective
          rw [RingEquiv.apply_symm_apply, ← L.σ_mul, mul_inv_cancel, L.σ_one]; rfl
        rw [hinv, L.σ_ν]; exact hξO j i
      have hcl_eq : ∀ idx_d, (CoordObj.close (CoordObj.kronPow X' n) ξ).entry idx_d =
          L.σ_K π ((CoordObj.close (CoordObj.kronPow X n) ξ₀).entry idx_d) := fun idx_d => by
        change ∑ idx_m : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n),
            (CoordObj.kronPow X' n).entry _ * ∏ j, ξ j (idx_m j) =
          L.σ_K π (∑ idx_m : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n),
            (CoordObj.kronPow X n).entry _ * ∏ j, ξ₀ j (idx_m j))
        rw [map_sum]; refine Finset.sum_congr rfl fun idx_m _ => ?_
        rw [map_mul, map_prod, hpow_σ n]
        congr 1; refine Finset.prod_congr rfl fun j _ => by simp [ξ₀]
      have hcl₀ : (CoordObj.close (CoordObj.kronPow X n) ξ₀).NeZero := by
        obtain ⟨idx_d, hidx_d⟩ := hcl; rw [hcl_eq] at hidx_d
        exact ⟨idx_d, fun h0 => hidx_d (by rw [h0, map_zero])⟩
      refine ⟨n, hn, ξ₀, hξ₀O, hcl₀, ?_⟩
      congr 1; change L.p _ _ = L.p _ _
      have heq : (CoordObj.close (CoordObj.kronPow X' n) ξ).entry =
          fun idx_d => L.σ_K π ((CoordObj.close (CoordObj.kronPow X n) ξ₀).entry idx_d) := funext hcl_eq
      rw [heq]; exact L.p_perm π _ _
    · rintro ⟨n, hn, ξ₀, hξ₀O, hcl₀, rfl⟩
      let ξ : ∀ j : Fin m, Fin (X'.dims (Fin.natAdd d j) ^ n) → K := fun j i => L.σ_K π (ξ₀ j i)
      have hξO : ∀ j i, ξ j i ∈ L.V.O := fun j i => by
        change (0 : WithTop ℚ) ≤ L.ν (L.σ_K π (ξ₀ j i)); rw [L.σ_ν]; exact hξ₀O j i
      have hcl_eq : ∀ idx_d, (CoordObj.close (CoordObj.kronPow X' n) ξ).entry idx_d =
          L.σ_K π ((CoordObj.close (CoordObj.kronPow X n) ξ₀).entry idx_d) := fun idx_d => by
        change ∑ idx_m : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n),
            (CoordObj.kronPow X' n).entry _ * ∏ j, ξ j (idx_m j) =
          L.σ_K π (∑ idx_m : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n),
            (CoordObj.kronPow X n).entry _ * ∏ j, ξ₀ j (idx_m j))
        rw [map_sum]; refine Finset.sum_congr rfl fun idx_m _ => ?_
        rw [map_mul, map_prod, hpow_σ n]
      have hcl : (CoordObj.close (CoordObj.kronPow X' n) ξ).NeZero := by
        obtain ⟨idx_d, hidx_d⟩ := hcl₀
        exact ⟨idx_d, by rw [hcl_eq]; exact (map_ne_zero (L.σ_K π)).mpr hidx_d⟩
      refine ⟨n, hn, ξ, hξO, hcl, ?_⟩
      congr 1; change L.p _ _ = L.p _ _
      have heq : (CoordObj.close (CoordObj.kronPow X' n) ξ).entry =
          fun idx_d => L.σ_K π ((CoordObj.close (CoordObj.kronPow X n) ξ₀).entry idx_d) := funext hcl_eq
      rw [heq]; exact (L.p_perm π _ _).symm
  exact congrArg sSup hset_eq

/-- For any nonzero `F`-tensor `X : CoordObj F (d + m)`, `L.pVal.betaVal` equals `Price.betaLower (some H)`. -/
private lemma betaVal_F_le_betaLower {m : ℕ} (X : CoordObj F (d + m)) (hX : X.NeZero) :
    L.pVal.betaVal ⟨X.dims, fun idx => ι (X.entry idx)⟩ ≤
      Price.betaLower (some H) (coordTensor F X.dims X.entry) := by
  let X_K : CoordObj (K) (d + m) := ⟨X.dims, fun idx => ι (X.entry idx)⟩
  have hXK : X_K.NeZero := by obtain ⟨idx, hidx⟩ := hX; exact ⟨idx, (map_ne_zero _).mpr hidx⟩
  have hEqF := L.betaP_eq_betaPF m X.dims X_K.entry hXK
  change L.pVal.betaVal X_K = _ at hEqF
  rw [hEqF]
  have hneF : { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ₀ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n_pow) → F),
      let ξ := fun j i => ι (ξ₀ j i)
      (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord X_K.entry n_pow) ξ idx_d ≠ 0) ∧
      r = L.p (fun i => X.dims (Fin.castAdd m i) ^ n_pow)
            (CoordObj.closeCoord (CoordObj.kronPowCoord X_K.entry n_pow) ξ) / (n_pow : ℝ) }.Nonempty := by
    obtain ⟨idx₀, hidx₀⟩ := hX
    let ξ₀ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ 1) → F :=
      fun j i => if i.1 = (idx₀ (Fin.natAdd d j)).1 then 1 else 0
    refine ⟨_, 1, Nat.one_pos, ξ₀, ?_, rfl⟩
    refine ⟨fun i => Fin.cast (pow_one _).symm (idx₀ (Fin.castAdd m i)), ?_⟩
    have h1 : ∀ idx : ∀ s, Fin (X.dims s ^ 1),
        CoordObj.kronPowCoord X_K.entry 1 idx =
          ι (X.entry (fun s => Fin.cast (pow_one _) (idx s))) := fun idx => by
      change (1 : K) * X_K.entry _ = _
      rw [one_mul]; congr 1; funext s; apply Fin.ext
      change (idx s).modNat.1 = (idx s).1
      exact Nat.mod_eq_of_lt (by simpa [pow_one] using (idx s).2)
    dsimp only [CoordObj.closeCoord]
    rw [Finset.sum_eq_single (fun j => Fin.cast (pow_one _).symm (idx₀ (Fin.natAdd d j)))]
    · rw [Finset.prod_eq_one (fun j _ => by simp [ξ₀]), mul_one, h1]
      have heq_idx : (fun s => Fin.cast (pow_one _)
          (Fin.addCases (motive := fun s => Fin (X.dims s ^ 1))
            (fun i => Fin.cast (pow_one _).symm (idx₀ (Fin.castAdd m i)))
            (fun j => Fin.cast (pow_one _).symm (idx₀ (Fin.natAdd d j))) s)) = idx₀ := by
        funext s; refine Fin.addCases
          (motive := fun s => Fin.cast (pow_one _)
            (Fin.addCases (motive := fun s => Fin (X.dims s ^ 1))
              (fun i => Fin.cast (pow_one _).symm (idx₀ (Fin.castAdd m i)))
              (fun j => Fin.cast (pow_one _).symm (idx₀ (Fin.natAdd d j))) s) = idx₀ s)
          (fun i => by simp) (fun j => by simp) s
      rw [heq_idx]; exact (map_ne_zero _).mpr hidx₀
    · intro idx_m _ hne
      have hex : ∃ j : Fin m, (idx_m j).1 ≠ (idx₀ (Fin.natAdd d j)).1 := by
        by_contra hall; push Not at hall
        exact hne (funext fun j => Fin.ext (by simpa using hall j))
      obtain ⟨j, hj⟩ := hex
      have h0 : ι (ξ₀ j (idx_m j)) = 0 := by simp [ξ₀, hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine csSup_le hneF ?_
  rintro r ⟨n, hn, ξ₀, hcl_ne, rfl⟩
  -- For any `F`-extension `P_ext` of `some H` attaining `betaLower`, evaluate on `kronPow`!
  obtain ⟨P_ext, _, hExt, hAtt⟩ := (price_extension_amalgamation.2.1 F hd (some H)
    (coordTensor F X.dims X.entry) ((coordTensor_ne_zero_iff X.dims X.entry).mpr hX)).1
  rw [← hAtt]
  -- Show `L.p _ (closeCoord (kronPowCoord X_K n) (algebraMap F K ∘ ξ₀)) = Price.eval (some H) (coordTensor F _ (closeCoord (kronPowCoord X n) ξ₀))`
  have hpow_F : ∀ q idx, CoordObj.kronPowCoord X_K.entry q idx =
      ι (CoordObj.kronPowCoord X.entry q idx) := by
    intro q; induction q with
    | zero => intro _; exact (map_one _).symm
    | succ q ihq =>
      intro idx; change CoordObj.kronPowCoord X_K.entry q _ * X_K.entry _ =
        ι (CoordObj.kronPowCoord X.entry q _ * X.entry _)
      rw [ihq, map_mul]
  have hcl_F : ∀ idx_d,
      CoordObj.closeCoord (CoordObj.kronPowCoord X_K.entry n) (fun j i => ι (ξ₀ j i)) idx_d =
      ι (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀ idx_d) := fun idx_d => by
    dsimp only [CoordObj.closeCoord]
    rw [map_sum]; refine Finset.sum_congr rfl fun idx_m _ => ?_
    rw [map_mul, map_prod, hpow_F n]
  have hcl_F_ne : ∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀ idx_d ≠ 0 := by
    obtain ⟨idx_d, hidx_d⟩ := hcl_ne; rw [hcl_F] at hidx_d
    exact ⟨idx_d, fun h0 => hidx_d (by rw [h0, map_zero])⟩
  have hp_eq : L.p (fun i => X.dims (Fin.castAdd m i) ^ n)
      (CoordObj.closeCoord (CoordObj.kronPowCoord X_K.entry n) (fun j i => ι (ξ₀ j i))) =
      Price.eval (some H) (coordTensor F (fun i => X.dims (Fin.castAdd m i) ^ n)
        (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀)) := by
    have h1 : CoordObj.closeCoord (CoordObj.kronPowCoord X_K.entry n) (fun j i => ι (ξ₀ j i)) =
        fun idx_d => ι (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀ idx_d) :=
      funext hcl_F
    rw [h1, L.p_on_F _ _ hcl_F_ne]
  rw [hp_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Now bound `Price.eval (some H) (close (kronPow X n) ξ₀) ≤ n * P_ext.eval (coordTensor X)`
  have hcl_obj : MME.TensorObj.Restrict
      (relabelObj F (Fin.castAdd m) (coordTensor F (fun i => X.dims (Fin.castAdd m i) ^ n)
        (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀)))
      (coordTensor F (fun s => X.dims s ^ n) (CoordObj.kronPowCoord X.entry n)) := by
    have hOR := CoordObj.oRestrict_relabel_castAdd_close (O := Set.univ) trivial trivial
      (CoordObj.kronPow X n) ξ₀ (fun _ _ => trivial)
    exact MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.castAdd m) _).1
      ((coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩)
  have hpow_iso : ∀ q, MME.TensorObj.Isomorphic (kronPow (coordTensor F X.dims X.entry) q)
      (coordTensor F (fun s => X.dims s ^ q) (CoordObj.kronPowCoord X.entry q)) := by
    intro q; induction q with
    | zero =>
      have h0 : (fun s => X.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      have heq : coordTensor F (fun s => X.dims s ^ 0) (CoordObj.kronPowCoord X.entry 0) =
          coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
        dsimp only [CoordObj.kronPowCoord]; cases h0; rfl
      rw [heq]; exact ValuedPrice.coordTensor_one_iso
    | succ q ihq =>
      change MME.TensorObj.Isomorphic (MME.TensorObj.kron (kronPow (coordTensor F X.dims X.entry) q)
        (coordTensor F X.dims X.entry)) _
      have h1 := MME.TensorQ.mul_respects_iso ihq
        ⟨MME.TensorObj.Restrict.refl (coordTensor F X.dims X.entry),
         MME.TensorObj.Restrict.refl (coordTensor F X.dims X.entry)⟩
      exact ⟨MME.TensorObj.Restrict.trans h1.1 (ValuedPrice.coordTensor_kron_iso _ _).1,
             MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_kron_iso _ _).2 h1.2⟩
  have hrel_ne : (relabelObj F (Fin.castAdd m) (coordTensor F (fun i => X.dims (Fin.castAdd m i) ^ n)
      (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀))).t ≠ 0 := by
    intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (Fin.castAdd m) (X := ⟨_, _⟩) hcl_F_ne)
    obtain ⟨g, hg⟩ := (coordTensor_relabel_iso (Fin.castAdd m)
      (⟨fun i => X.dims (Fin.castAdd m i) ^ n, CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀⟩ : CoordObj F d)).2
    rw [h0, map_zero] at hg; exact hg.symm
  have hle : Price.eval (some H) (coordTensor F (fun i => X.dims (Fin.castAdd m i) ^ n)
        (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀)) ≤
      (n : ℝ) * P_ext.eval (coordTensor F X.dims X.entry) := by
    calc Price.eval (some H) (coordTensor F _ (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀))
        = P_ext.eval (relabelObj F (Fin.castAdd m) (coordTensor F _ (CoordObj.closeCoord (CoordObj.kronPowCoord X.entry n) ξ₀))) :=
            (hExt _ ((coordTensor_ne_zero_iff _ _).mpr hcl_F_ne)).symm
      _ ≤ P_ext.eval (coordTensor F (fun s => X.dims s ^ n) (CoordObj.kronPowCoord X.entry n)) :=
            (price_basics.1 F (by omega) P_ext).2.2.1 _ _ hcl_obj hrel_ne
      _ = P_ext.eval (kronPow (coordTensor F X.dims X.entry) n) :=
            (price_eval_congr_iso P_ext (hpow_iso n)).symm
      _ = (n : ℝ) * P_ext.eval (coordTensor F X.dims X.entry) :=
            (price_basics.1 F (by omega) P_ext).2.2.2.2.1 _ n ((coordTensor_ne_zero_iff _ _).mpr hX)
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

omit [Infinite F] in
/-- Polynomial difference factorization: `p.eval₂ ι a - p.eval₂ ι b = (a - b) * q`, with `q ∈ O` when `a, b ∈ O`. -/
private lemma poly_eval_sub_factor {R : Type} [CommRing R] (ι : F →+* R) (p : Polynomial F) (a b : R) :
    ∃ q : R, p.eval₂ ι a - p.eval₂ ι b = (a - b) * q ∧
      ∀ (S : Set R), (0 : R) ∈ S → (1 : R) ∈ S → (∀ x y, x ∈ S → y ∈ S → x + y ∈ S) →
        (∀ x y, x ∈ S → y ∈ S → x * y ∈ S) → (∀ c : F, ι c ∈ S) → a ∈ S → b ∈ S → q ∈ S := by
  let q : R := ∑ k ∈ Finset.range (p.natDegree + 1),
    ι (p.coeff k) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)
  refine ⟨q, ?_, ?_⟩
  · have hpow_diff : ∀ k : ℕ, a ^ k - b ^ k = (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep : ∑ j ∈ Finset.range k, a ^ j * b ^ (k - j) =
            b * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have hlt : j < k := Finset.mem_range.mp hj
          have heq : k - j = (k - 1 - j) + 1 := by omega
          rw [heq, pow_succ]; ring
        rw [Nat.add_sub_cancel, hstep]
        have h1 : (a - b) * (b * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) = b * (a ^ k - b ^ k) := by
          rw [ihk]; ring
        rw [h1, Nat.sub_self, pow_zero, mul_one, pow_succ, pow_succ]; ring
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, hpow_diff k]; ring
  · intro S h0 h1 hadd hmul hF ha hb
    have hpowS : ∀ (x : R), x ∈ S → ∀ n : ℕ, x ^ n ∈ S := fun x hx n => by
      induction n with
      | zero => simpa using h1
      | succ n ihn => rw [pow_succ]; exact hmul _ _ ihn hx
    have hsumS : ∀ {α : Type} (t : Finset α) (f : α → R), (∀ i ∈ t, f i ∈ S) → ∑ i ∈ t, f i ∈ S := by
      intro α t f hf; induction t using Finset.induction_on with
      | empty => simpa using h0
      | insert i t hi iht => rw [Finset.sum_insert hi]; exact hadd _ _ (hf i (Finset.mem_insert_self _ _)) (iht fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact hsumS _ _ fun k _ => hmul _ _ (hF _) (hsumS _ _ fun j _ => hmul _ _ (hpowS a ha j) (hpowS b hb _))

omit [Infinite F] in
private lemma relabelObj_map_restrict {a b : ℕ} (g : Fin a → Fin b) {X Y : MME.TensorObj F a}
    (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj F g X) (relabelObj F g Y) := by
  obtain ⟨φ, hφ⟩ := h
  let _ := X.acg; let _ := X.mod; let _ := Y.acg; let _ := Y.mod
  refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin a // g i = j } => φ i.1), ?_⟩
  show PiTensorProduct.map _ (PiTensorProduct.lift (relabelMultilinear F g Y) Y.t) =
    PiTensorProduct.lift (relabelMultilinear F g X) X.t
  rw [← hφ]
  have heq_lin : (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin a // g i = j } => φ i.1))).comp
      (PiTensorProduct.lift (relabelMultilinear F g Y)) =
    (PiTensorProduct.lift (relabelMultilinear F g X)).comp (PiTensorProduct.map φ) := by
    apply PiTensorProduct.ext; ext v
    simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
  exact LinearMap.congr_fun heq_lin Y.t

private abbrev JSub : Type := { z : K // z ∈ L.J }
private noncomputable def z0 : L.JSub := ⟨0, L.J_zero⟩

@[reducible] private noncomputable def pinEoy {K : Type} [Field K] (hd' : 1 < d) : CoordObj K (d + 1) :=
  CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 ⟨0, lt_trans Nat.zero_lt_one hd'⟩) (Fin.last d) 2)

private noncomputable def pinUK (ι : F →+* K) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (c : K) : CoordObj (K) (d + 1) :=
  ⟨n_U, fun idx => (U_poly idx).eval₂ ι c⟩

private noncomputable def pinUp (ι : F →+* K) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) : PolyCoordObj (K) (d + 1) :=
  ⟨n_U, fun idx => (U_poly idx).map ι⟩

private noncomputable def pinVp (ι : F →+* K) (hd' : 1 < d) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (M : ℕ) : PolyCoordObj (K) (d + 1) :=
  PolyCoordObj.kron ((pinUp ι n_U U_poly).kronPow M) (PolyCoordObj.const (pinEoy (K := K) hd'))

private noncomputable def pinVK (ι : F →+* K) (hd' : 1 < d) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (M : ℕ) (c : K) : CoordObj (K) (d + 1) :=
  (pinVp ι hd' n_U U_poly M).eval c

omit [Field F] [Infinite F] in
private lemma pinEoy_neZero (hd' : 1 < d) : (pinEoy (K := K) hd').NeZero :=
  ValuedPrice.add_neZero_left ⟨fun _ => 0, one_ne_zero⟩

omit [Infinite F] in
private lemma pinUp_eval (ι : F →+* K) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (c : K) :
    (pinUp ι n_U U_poly).eval c = pinUK ι n_U U_poly c := by
  dsimp only [pinUp, PolyCoordObj.eval, pinUK]; congr 1; funext idx
  exact (Polynomial.eval₂_eq_eval_map ι).symm

omit [Infinite F] in
private lemma pinVK_eq (ι : F →+* K) (hd' : 1 < d) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (M : ℕ) (c : K) :
    pinVK ι hd' n_U U_poly M c = CoordObj.kron (CoordObj.kronPow (pinUK ι n_U U_poly c) M) (pinEoy (K := K) hd') := by
  dsimp only [pinVK, pinVp]
  rw [PolyCoordObj.eval_kron, PolyCoordObj.eval_kronPow, pinUp_eval ι, PolyCoordObj.eval_const]

private lemma pinVp_fixed (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (M : ℕ) (π : Equiv.Perm (Option ℕ)) :
    (pinVp ι hd n_U U_poly M).FixedBy (L.σ_K π).toRingHom := by
  let o : Fin d := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  have hU_fix : (pinUp ι n_U U_poly).FixedBy (L.σ_K π).toRingHom := fun idx => by
    dsimp only [pinUp]; rw [Polynomial.map_map]; congr 1; ext a; exact L.σ_F π a
  have hE_fix : (PolyCoordObj.const (pinEoy (K := K) hd)).FixedBy (L.σ_K π).toRingHom :=
    PolyCoordObj.fixedBy_const fun idx => by
      have hne_oy : (Fin.castAdd 1 o : Fin (d + 1)) ≠ Fin.last d := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hE_01 : (pinEoy (K := K) hd).entry idx = 0 ∨ (pinEoy (K := K) hd).entry idx = 1 := by
        dsimp only [pinEoy, CoordObj.add, CoordObj.addCoord, CoordObj.one]
        split_ifs
        · exact Or.inr rfl
        · have hed : ∀ g : (∀ s : Fin (d + 1), Fin ((CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2).dims s)),
              (CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2).entry g =
              if (g (Fin.castAdd 1 o)).1 = (g (Fin.last d)).1 then 1 else 0 := by
            unfold CoordObj.edge; rw [if_neg hne_oy]; intro g; rfl
          rw [hed]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
        · exact Or.inl rfl
      rcases hE_01 with h0 | h1
      · rw [h0, map_zero]
      · rw [h1, map_one]
  exact PolyCoordObj.fixedBy_kron (PolyCoordObj.fixedBy_kronPow hU_fix M) hE_fix

omit [Infinite F] in
private lemma pinVp_neZero (ι : F →+* K) (hd' : 1 < d) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
    (hU_ne : ∃ idx, U_poly idx ≠ 0) (M : ℕ) :
    (∃ idx, (pinUp ι n_U U_poly).poly idx ≠ 0) ∧ (∃ idx, (pinVp ι hd' n_U U_poly M).poly idx ≠ 0) := by
  have hU_p_ne : ∃ idx, (pinUp ι n_U U_poly).poly idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hU_ne
    refine ⟨idx, fun h0 => hidx ?_⟩
    exact Polynomial.map_injective ι (RingHom.injective _) (by simpa [pinUp] using h0)
  refine ⟨hU_p_ne, ?_⟩
  obtain ⟨idxU, hidxU⟩ := hU_p_ne
  have hpow : ∀ q : ℕ, ∃ idx, ((pinUp ι n_U U_poly).kronPow q).poly idx ≠ 0 := by
    intro q; induction q with
    | zero =>
      exact ⟨fun _ => ⟨0, by simp [PolyCoordObj.kronPow, PolyCoordObj.one, PolyCoordObj.const, CoordObj.one]⟩,
        by simp [PolyCoordObj.kronPow, PolyCoordObj.one, PolyCoordObj.const, CoordObj.one]⟩
    | succ q ihq =>
      obtain ⟨i1, hi1⟩ := ihq
      exact ⟨fun s => finProdFinEquiv (i1 s, idxU s), by
        dsimp only [PolyCoordObj.kronPow, PolyCoordObj.kron]
        simp only [Equiv.symm_apply_apply]; exact mul_ne_zero hi1 hidxU⟩
  obtain ⟨iM, hiM⟩ := hpow M
  obtain ⟨iE, hiE⟩ := pinEoy_neZero (K := K) hd'
  exact ⟨fun s => finProdFinEquiv (iM s, iE s), by
    change ((pinUp ι n_U U_poly).kronPow M).poly (fun s => (finProdFinEquiv.symm (finProdFinEquiv (iM s, iE s))).1) *
      Polynomial.C ((pinEoy (K := K) hd').entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (iM s, iE s))).2)) ≠ 0
    simp only [Equiv.symm_apply_apply]; exact mul_ne_zero hiM (Polynomial.C_ne_zero.mpr hiE)⟩

private lemma pin_hb_le (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
    (hU_ne : ∃ idx, U_poly idx ≠ 0) (M : ℕ) (hM : 0 < M) (B : ℝ)
    (hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
      Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B) :
    L.pVal.betaVal (pinVK ι hd n_U U_poly M L.sVar) ≤ (M : ℝ) * B + H.scale * Real.log 3 := by
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let o : Fin d := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  let V_p := pinVp ι hd n_U U_poly M
  let V_K := pinVK ι hd n_U U_poly M
  let U_K := pinUK ι n_U U_poly
  have hV_p_ne := (pinVp_neZero ι hd n_U U_poly hU_ne M).2
  have hV_nz : ∃ ℓ : Fin (V_p.deg + 1), ∃ idx, V_p.coeffAt ℓ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hV_p_ne
    exact ⟨⟨(V_p.poly idx).natDegree, Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (V_p.poly i).natDegree) (Finset.mem_univ idx))⟩,
      idx, Polynomial.leadingCoeff_ne_zero.mpr hidx⟩
  have hstar := (L.star 1 V_p.dims V_p.deg V_p.coeffAt ∅ hV_nz
    (fun ℓ idx π _ => PolyCoordObj.fixedBy_coeffAt (L.pinVp_fixed n_U U_poly M π) ℓ idx)).2.1 none (Finset.notMem_empty _)
  have heq_f' : ∀ (c : K) idx, ∑ ℓ : Fin (V_p.deg + 1), c ^ ℓ.1 * V_p.coeffAt ℓ idx = (V_K c).entry idx :=
    fun c idx => (V_p.eval_eq_sum c idx).symm
  have hb_sup := hstar.2.2
  simp only [heq_f'] at hb_sup
  have hb_eq : L.pVal.betaVal (V_K L.sVar) = sSup { r : ℝ | ∃ a : F, (V_K (ι a)).NeZero ∧
      r = L.pVal.betaVal (V_K (ι a)) } := hb_sup
  rw [hb_eq]
  by_cases hne : { r : ℝ | ∃ a : F, (V_K (ι a)).NeZero ∧
      r = L.pVal.betaVal (V_K (ι a)) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨a, ha_ne, rfl⟩
    let U_Fa : CoordObj F (d + 1) := ⟨n_U, fun idx => (U_poly idx).eval a⟩
    let E_F : CoordObj F (d + 1) := CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)
    let V_Fa : CoordObj F (d + 1) := CoordObj.kron (CoordObj.kronPow U_Fa M) E_F
    have hVK_eq_F : V_K (ι a) =
        ⟨V_Fa.dims, fun idx => ι (V_Fa.entry idx)⟩ := by
      dsimp only [V_K]; rw [pinVK_eq ι hd]
      have hUF : U_K (ι a) = ⟨U_Fa.dims, fun idx => ι (U_Fa.entry idx)⟩ := by
        dsimp only [U_K, pinUK, U_Fa]; congr 1; funext idx
        exact Polynomial.eval₂_at_apply ι a
      have hpowF : ∀ q, CoordObj.kronPow (U_K (ι a)) q =
          ⟨(CoordObj.kronPow U_Fa q).dims, fun idx => ι ((CoordObj.kronPow U_Fa q).entry idx)⟩ := by
        intro q; induction q with
        | zero => dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord]; congr 1; funext _; exact (map_one _).symm
        | succ q ihq =>
          change CoordObj.kron (CoordObj.kronPow (U_K (ι a)) q) (U_K (ι a)) = _
          rw [ihq, hUF]; dsimp only [CoordObj.kron, CoordObj.kronCoord]; congr 1; funext idx; exact (map_mul _ _ _).symm
      have hEF : pinEoy (K := K) hd = ⟨E_F.dims, fun idx => ι (E_F.entry idx)⟩ := by
        have hne_oy : (Fin.castAdd 1 o : Fin (d + 1)) ≠ Fin.last d := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hEd : CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2 =
            ⟨(CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).dims,
              fun idx => ι ((CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).entry idx)⟩ := by
          rw [CoordObj.edge, if_neg hne_oy, CoordObj.edge, if_neg hne_oy]
          dsimp only []; congr 1; funext idx; split_ifs <;> simp
        dsimp only [pinEoy, E_F]; rw [hEd]
        dsimp only [CoordObj.add, CoordObj.addCoord, CoordObj.one]
        congr 1; funext idx; split_ifs <;> simp
      rw [hpowF M, hEF]; dsimp only [V_Fa, CoordObj.kron, CoordObj.kronCoord]
      congr 1; funext idx; exact (map_mul _ _ _).symm
    have hVFa_ne : V_Fa.NeZero := by
      rw [hVK_eq_F] at ha_ne; obtain ⟨idx, hidx⟩ := ha_ne
      exact ⟨idx, fun h0 => hidx (by dsimp only []; rw [h0, map_zero])⟩
    have hUFa_ne : U_Fa.NeZero := by
      have hpow_ne : (CoordObj.kronPow U_Fa M).NeZero := by
        obtain ⟨idx, hidx⟩ := hVFa_ne
        exact ⟨fun s => (finProdFinEquiv.symm (idx s)).1, left_ne_zero_of_mul hidx⟩
      have haux : ∀ q : ℕ, 0 < q → (CoordObj.kronPow U_Fa q).NeZero → U_Fa.NeZero := by
        intro q hq h; cases q with
        | zero => omega
        | succ q' => obtain ⟨idx, hidx⟩ := h; exact ⟨fun s => (finProdFinEquiv.symm (idx s)).2, right_ne_zero_of_mul hidx⟩
      exact haux M hM hpow_ne
    have h1 : L.pVal.betaVal (V_K (ι a)) ≤
        Price.betaLower (some H) (coordTensor F V_Fa.dims V_Fa.entry) := by
      rw [hVK_eq_F]; exact L.betaVal_F_le_betaLower V_Fa hVFa_ne
    obtain ⟨P_a, hPa_scale, hPa_ext, hPa_att⟩ := (price_extension_amalgamation.2.1 F hd (some H)
      (coordTensor F U_Fa.dims U_Fa.entry) ((coordTensor_ne_zero_iff _ _).mpr hUFa_ne)).1
    have hPa_U_le : P_a.eval (coordTensor F U_Fa.dims U_Fa.entry) ≤ B := by
      rw [hPa_att]; exact hB a ((coordTensor_ne_zero_iff _ _).mpr hUFa_ne)
    rcases hPa_eq : P_a with _ | H_a
    · rw [hPa_eq] at hPa_scale; simp [Price.scale] at hPa_scale; linarith
    · subst hPa_eq
      have hHa_scale : H_a.scale = D := hPa_scale
      have hVFa_iso : MME.TensorObj.Isomorphic (coordTensor F V_Fa.dims V_Fa.entry)
          (MME.TensorObj.kron (kronPow (coordTensor F U_Fa.dims U_Fa.entry) M)
            (MME.TensorObj.add MME.TensorObj.oneObj (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2))) := by
        have hpow_iso : ∀ q, MME.TensorObj.Isomorphic (kronPow (coordTensor F U_Fa.dims U_Fa.entry) q)
            (coordTensor F (CoordObj.kronPow U_Fa q).dims (CoordObj.kronPow U_Fa q).entry) := by
          intro q; induction q with
          | zero =>
            have h0 : (fun s => U_Fa.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
            have heq : coordTensor F (CoordObj.kronPow U_Fa 0).dims (CoordObj.kronPow U_Fa 0).entry =
                coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
              dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord]; cases h0; rfl
            rw [heq]; exact ValuedPrice.coordTensor_one_iso
          | succ q ihq =>
            have h1 := MME.TensorQ.mul_respects_iso ihq
              ⟨MME.TensorObj.Restrict.refl (coordTensor F U_Fa.dims U_Fa.entry),
               MME.TensorObj.Restrict.refl (coordTensor F U_Fa.dims U_Fa.entry)⟩
            exact ⟨MME.TensorObj.Restrict.trans h1.1 (ValuedPrice.coordTensor_kron_iso _ _).1,
                   MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_kron_iso _ _).2 h1.2⟩
        have hE_iso : MME.TensorObj.Isomorphic
            (MME.TensorObj.add MME.TensorObj.oneObj (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2))
            (coordTensor F E_F.dims E_F.entry) :=
          MME.TensorQ.add_respects_iso ValuedPrice.coordTensor_one_iso (edgeObj_iso_coordTensor _ _ 2) |>
            fun h => ⟨MME.TensorObj.Restrict.trans h.1 (ValuedPrice.coordTensor_add_iso (by omega) _ _).1,
                      MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_add_iso (by omega) _ _).2 h.2⟩
        have htot := MME.TensorQ.mul_respects_iso (hpow_iso M) hE_iso
        exact ⟨MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_kron_iso _ _).2 htot.2,
               MME.TensorObj.Restrict.trans htot.1 (ValuedPrice.coordTensor_kron_iso _ _).1⟩
      have h2 := (price_extension_amalgamation.2.1 F hd (some H)
        (coordTensor F V_Fa.dims V_Fa.entry) ((coordTensor_ne_zero_iff _ _).mpr hVFa_ne)).2 (some H_a) hPa_ext
      rw [price_eval_congr_iso (some H_a) hVFa_iso] at h2
      have hpow_ne : (kronPow (coordTensor F U_Fa.dims U_Fa.entry) M).t ≠ 0 :=
        kronPow_t_ne_zero (by omega) ((coordTensor_ne_zero_iff _ _).mpr hUFa_ne) M
      have hed_ne : (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2).t ≠ 0 := by
        intro h0; have h1 := edgeObj_iso_coordTensor (F := F) (Fin.castAdd 1 o) (Fin.last d) 2
        obtain ⟨g, hg⟩ := h1.2; rw [h0, map_zero] at hg
        exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) _ _ (by omega : 0 < 2)) hg.symm
      have hadd_ne : (MME.TensorObj.add MME.TensorObj.oneObj
          (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2)).t ≠ 0 :=
        add_t_ne_zero_left (by omega) (oneObj_t_ne_zero (by omega))
      rw [(price_basics.1 F (by omega) (some H_a)).2.2.2.1 _ _ hpow_ne hadd_ne,
        (price_basics.1 F (by omega) (some H_a)).2.2.2.2.1 _ M ((coordTensor_ne_zero_iff _ _).mpr hUFa_ne),
        price_basics.2.1 F (by omega) H_a _ _ (oneObj_t_ne_zero (by omega)) hed_ne,
        hHa_scale] at h2
      have hone_v : Price.eval (some H_a) MME.TensorObj.oneObj = 0 := by
        have := (price_basics.1 F (by omega) (some H_a)).2.2.2.2.2.1 1 Nat.one_pos
        have hd1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F (d + 1) 1) MME.TensorObj.oneObj := by
          have hEq : MME.TensorObj.diagObj F (d + 1) 1 = coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
            dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
            congr 1; symm
            rw [Finset.sum_eq_single (fun _ : Fin (d + 1) => (0 : Fin 1))]
            · simp
            · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hEq]; exact ⟨ValuedPrice.coordTensor_one_iso.2, ValuedPrice.coordTensor_one_iso.1⟩
        rw [← price_eval_congr_iso (some H_a) hd1, this]; simp
      have hed_v : Price.eval (some H_a) (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2) ≤ D * Real.log 2 := by
        have h1 := (price_basics.2.2.1 F (by omega) (some H_a)).2.2.2.2.2 (Fin.castAdd 1 o) (Fin.last d) 2 (by omega)
        have hle_sc := (price_basics.2.2.1 F (by omega) (some H_a)).2.2.2.2.1 (Fin.castAdd 1 o) (Fin.last d)
        rw [show Price.scale (some H_a) = D from hHa_scale] at hle_sc
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [h1]; norm_num; exact mul_le_mul_of_nonneg_right hle_sc (le_of_lt hlog2)
      have hlog_le : D * Real.log (Real.exp (Price.eval (some H_a) MME.TensorObj.oneObj / D) +
          Real.exp (Price.eval (some H_a) (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2) / D)) ≤
          D * Real.log 3 := by
        rw [hone_v, zero_div, Real.exp_zero]
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (le_of_lt hD)
        have hexp2 : Real.exp (Price.eval (some H_a) (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2) / D) ≤ 2 := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr ((div_le_iff₀ hD).mpr (by linarith))
        linarith
      have hM_mul : (M : ℝ) * Price.eval (some H_a) (coordTensor F U_Fa.dims U_Fa.entry) ≤ (M : ℝ) * B :=
        mul_le_mul_of_nonneg_left hPa_U_le (Nat.cast_nonneg M)
      linarith
  · exfalso; obtain ⟨idx, hidx⟩ := hU_ne
    obtain ⟨a, ha⟩ : ∃ a : F, (U_poly idx).eval a ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : (Set.univ : Set F) ⊆ (U_poly idx).roots.toFinset := fun a _ =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hidx).mpr (hall a))
      exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
    apply hne; refine ⟨L.pVal.betaVal (V_K (ι a)), a, ?_, rfl⟩
    dsimp only [V_K]; rw [pinVK_eq ι hd]
    have hU_a : (U_K (ι a)).NeZero := by
      refine ⟨idx, ?_⟩
      change (U_poly idx).eval₂ ι (ι a) ≠ 0
      rw [Polynomial.eval₂_at_apply]
      exact (map_ne_zero _).mpr ha
    exact ValuedPrice.kron_neZero (ValuedPrice.kronPow_neZero hU_a M) (pinEoy_neZero hd)

/-- Packaged intermediate data for Lemma 4.2(2) so each property is proved in a small modular lemma. -/
private structure PinningBase (L : LaurentCtx F K ι hd H) (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (M : ℕ) (B : ℝ) where
  X₀ : SpectralSpace F
  x : L.JSub → X₀.carrier
  b : ℝ
  P_min : ∀ {r : ℕ}, (Fin r → L.JSub) → ValuedPrice L.V H.scale (d + r)
  P_sys : ∀ {r : ℕ} (hr : 1 < r), (Fin r → L.JSub) → Price F r hr
  hb_def : b = L.pVal.betaVal (pinVK ι hd n_U U_poly M L.sVar)
  hU_z_ne : ∀ z : L.JSub, (pinUK ι n_U U_poly (L.sVar + z.1)).NeZero
  hV_z_eq_b : ∀ z : L.JSub, (pinVK ι hd n_U U_poly M (L.sVar + z.1)).NeZero ∧
    L.pVal.betaVal (pinVK ι hd n_U U_poly M (L.sVar + z.1)) = b
  hb_le : b ≤ (M : ℝ) * B + H.scale * Real.log 3
  hP_min_ext : ∀ {r : ℕ} (zs : Fin r → L.JSub), L.pVal.Extends (P_min zs)
  hP_min_val : ∀ {r : ℕ} (zs : Fin r → L.JSub) (k : Fin r),
    (P_min zs).val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
      (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) = b
  hP_sys_scale : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub), (P_sys hr zs).scale ≤ H.scale
  hP_sys_eval : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (P_sys hr zs).eval T =
      Price.eval (some ((P_min zs).restrictToF ι L.algebraMap_F_mem_O H.scale_pos (by omega)))
        (relabelObj F (Fin.natAdd d) T)
  hx_price : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X₀.price hr (x ∘ zs)).eval T = (P_sys hr zs).eval T
  hCT_bound : ∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
    ∃ (T_K : CoordObj (K) (d + r)) (_ : T_K.NeZero) (C_T : ℝ),
      (∀ idx, T_K.entry idx ∈ Set.range ι) ∧
      ∀ (zs : Fin r → L.JSub) (n : ℕ), 0 < n →
        let W_all := CoordObj.kronFold r fun k =>
          CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))
        (X₀.price hr (x ∘ zs)).eval T - C_T / (n : ℝ) ≤
          L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T_K) - (n : ℝ) * (r : ℝ) * b ∧
        L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T_K) - (n : ℝ) * (r : ℝ) * b ≤
          (X₀.price hr (x ∘ zs)).eval T

private lemma build_pinningBase [hPC : PinCoreOracle ι L.V L.algebraMap_F_mem_O H.scale H.scale_pos hd L.pVal]
    (hBusProp : BusPropType F)
    (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
    (hU_ne : ∃ idx, U_poly idx ≠ 0) (M : ℕ) (hM : 0 < M) (B : ℝ)
    (hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
      Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B) :
    Nonempty (PinningBase L n_U U_poly M B) := by
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let o : Fin d := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  have hU_p_K0 : ∀ idx k, ((pinUp ι n_U U_poly).poly idx).coeff k ∈ L.K0 := fun idx k => by
    dsimp only [pinUp]; rw [Polynomial.coeff_map]; exact L.K0_algebraMap_F _
  have hV_p_K0 : ∀ idx k, ((pinVp ι hd n_U U_poly M).poly idx).coeff k ∈ L.K0 := fun idx k =>
    ⟨∅, fun π _ => by
      have h := congrArg (fun q => q.coeff k) (L.pinVp_fixed n_U U_poly M π idx)
      rwa [Polynomial.coeff_map] at h⟩
  have ⟨hU_p_ne, hV_p_ne⟩ := pinVp_neZero ι hd n_U U_poly hU_ne M
  let b : ℝ := L.pVal.betaVal (pinVK ι hd n_U U_poly M L.sVar)
  have hU_z_ne : ∀ z : L.JSub, (pinUK ι n_U U_poly (L.sVar + z.1)).NeZero := fun z => by
    have h := (L.betaVal_shift_invariant (pinUp ι n_U U_poly) hU_p_ne hU_p_K0 z.1 ⟨z.2.1, le_of_lt z.2.2⟩).1
    rwa [pinUp_eval ι] at h
  have hV_z_eq_b : ∀ z : L.JSub, (pinVK ι hd n_U U_poly M (L.sVar + z.1)).NeZero ∧
      L.pVal.betaVal (pinVK ι hd n_U U_poly M (L.sVar + z.1)) = b := fun z =>
    L.betaVal_shift_invariant (pinVp ι hd n_U U_poly M) hV_p_ne hV_p_K0 z.1 ⟨z.2.1, le_of_lt z.2.2⟩
  have hb_le : b ≤ (M : ℝ) * B + D * Real.log 3 := L.pin_hb_le n_U U_poly hU_ne M hM B hB
  have hsim : ∀ {r : ℕ} (zs : Fin r → L.JSub),
      ∃ P₀ : ValuedPrice L.V D (d + r), L.pVal.Extends P₀ ∧
        ∀ k : Fin r,
          P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
            (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) = b := fun {r} zs => by
    obtain ⟨P₀, hExt, hMin⟩ := hPC.sim_minimizer r
      (fun k => pinVK ι hd n_U U_poly M (L.sVar + (zs k).1)) (fun k => (hV_z_eq_b (zs k)).1)
    exact ⟨P₀, hExt, fun k => (hMin k).trans (hV_z_eq_b (zs k)).2⟩
  let P_min {r : ℕ} (zs : Fin r → L.JSub) : ValuedPrice L.V D (d + r) := (hsim zs).choose
  have hP_min_ext : ∀ {r : ℕ} (zs : Fin r → L.JSub), L.pVal.Extends (P_min zs) := fun zs => (hsim zs).choose_spec.1
  have hP_min_val : ∀ {r : ℕ} (zs : Fin r → L.JSub) (k : Fin r),
      (P_min zs).val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
        (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) = b := fun zs => (hsim zs).choose_spec.2
  have hP_sys_ex : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub),
      ∃ P' : Price F r hr, P'.scale ≤ D ∧
        ∀ T : MME.TensorObj F r, T.t ≠ 0 →
          P'.eval T = Price.eval (some ((P_min zs).restrictToF ι L.algebraMap_F_mem_O hD (by omega)))
            (relabelObj F (Fin.natAdd d) T) := fun {r} hr zs =>
    price_basics.2.2.2.1 F (by omega : 1 < d + r) hr (Fin.natAdd d)
      (some ((P_min zs).restrictToF ι L.algebraMap_F_mem_O hD (by omega)))
  let P_sys : ∀ {r : ℕ} (hr : 1 < r), (Fin r → L.JSub) → Price F r hr := fun hr zs => (hP_sys_ex hr zs).choose
  have hP_sys_scale : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub), (P_sys hr zs).scale ≤ D :=
    fun hr zs => (hP_sys_ex hr zs).choose_spec.1
  have hP_sys_eval : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
      (P_sys hr zs).eval T =
        Price.eval (some ((P_min zs).restrictToF ι L.algebraMap_F_mem_O hD (by omega)))
          (relabelObj F (Fin.natAdd d) T) := fun hr zs => (hP_sys_ex hr zs).choose_spec.2
  have hP_compat : ∀ {r r' : ℕ} (hr : 1 < r) (hr' : 1 < r') (f : Fin r → Fin r') (zs : Fin r' → L.JSub)
      (T : MME.TensorObj F r), T.t ≠ 0 →
      (P_sys hr (zs ∘ f)).eval T = (P_sys hr' zs).eval (relabelObj F f T) := by
    intro r r' hr hr' f zs T hT
    rw [hP_sys_eval hr (zs ∘ f) T hT]
    have hrel_ne : (relabelObj F f T).t ≠ 0 := by
      obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
      have hcT : ∃ idx, cT idx ≠ 0 := (coordTensor_ne_zero_iff nT cT).mp (by
        intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
      intro h0
      apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (X := ⟨nT, cT⟩) f hcT)
      obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso f ⟨nT, cT⟩).2
        (relabelObj_map_restrict f hT_iso.2)
      rw [h0, map_zero] at hψ; exact hψ.symm
    rw [hP_sys_eval hr' zs (relabelObj F f T) hrel_ne]
    have hcomp_iso : MME.TensorObj.Isomorphic
        (relabelObj F (Fin.natAdd d) (relabelObj F f T)) (relabelObj F (Fin.natAdd d ∘ f) T) := by
      obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
      have h1 : MME.TensorObj.Isomorphic (relabelObj F (Fin.natAdd d) (relabelObj F f T))
          (coordTensor F (CoordObj.relabel (Fin.natAdd d) (CoordObj.relabel f ⟨nT, cT⟩)).dims
            (CoordObj.relabel (Fin.natAdd d) (CoordObj.relabel f ⟨nT, cT⟩)).entry) :=
        ⟨MME.TensorObj.Restrict.trans (relabelObj_map_restrict _ (relabelObj_map_restrict _ hT_iso.1))
            (MME.TensorObj.Restrict.trans (relabelObj_map_restrict _ (coordTensor_relabel_iso f ⟨nT, cT⟩).1) (coordTensor_relabel_iso _ _).1),
         MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ _).2
            (MME.TensorObj.Restrict.trans (relabelObj_map_restrict _ (coordTensor_relabel_iso f ⟨nT, cT⟩).2) (relabelObj_map_restrict _ (relabelObj_map_restrict _ hT_iso.2)))⟩
      have ho := CoordObj.oIso_relabel_comp (K := F) (O := Set.univ) trivial trivial f (Fin.natAdd d) ⟨nT, cT⟩
      have h2 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel (Fin.natAdd d) (CoordObj.relabel f ⟨nT, cT⟩)).dims
            (CoordObj.relabel (Fin.natAdd d) (CoordObj.relabel f ⟨nT, cT⟩)).entry)
          (coordTensor F (CoordObj.relabel (Fin.natAdd d ∘ f) ⟨nT, cT⟩).dims
            (CoordObj.relabel (Fin.natAdd d ∘ f) ⟨nT, cT⟩).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      have h3 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel (Fin.natAdd d ∘ f) ⟨nT, cT⟩).dims
            (CoordObj.relabel (Fin.natAdd d ∘ f) ⟨nT, cT⟩).entry)
          (relabelObj F (Fin.natAdd d ∘ f) T) :=
        ⟨MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ _).2 (relabelObj_map_restrict _ hT_iso.2),
         MME.TensorObj.Restrict.trans (relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ _).1⟩
      exact ⟨MME.TensorObj.Restrict.trans h1.1 (MME.TensorObj.Restrict.trans h2.1 h3.1),
             MME.TensorObj.Restrict.trans h3.2 (MME.TensorObj.Restrict.trans h2.2 h1.2)⟩
    rw [price_eval_congr_iso _ hcomp_iso]
    have hU_eq : ∀ z : L.JSub,
        (⟨fun s => n_U s ^ M, (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + z.1)) M).entry⟩ : CoordObj K (d + 1)) =
        CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + z.1)) M := fun _ => rfl
    exact hPC.compat o hr f (n_U := fun s => n_U s ^ M)
      (fun j => (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs j).1)) M).entry)
      (fun j => ValuedPrice.kronPow_neZero (hU_z_ne (zs j)) M)
      (P_min (zs ∘ f)) (hP_min_ext _)
      (fun k => by
        dsimp only []
        rw [hU_eq (zs (f k)), show CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2) = pinEoy (K := K) hd from rfl, ← pinVK_eq ι hd]
        exact (hP_min_val (zs ∘ f) k).trans (hV_z_eq_b (zs (f k))).2.symm)
      (P_min zs) (hP_min_ext _)
      (fun j => by
        dsimp only []
        rw [hU_eq (zs j), show CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2) = pinEoy (K := K) hd from rfl, ← pinVK_eq ι hd]
        exact (hP_min_val zs j).trans (hV_z_eq_b (zs j)).2.symm)
      T hT
  obtain ⟨X₀, x, hx_price⟩ := hBusProp.2.2.2.2.1 L.JSub (fun hr zs => P_sys hr zs) hP_compat
  have hCT_bound : ∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
      ∃ (T_K : CoordObj (K) (d + r)) (_ : T_K.NeZero) (C_T : ℝ),
        (∀ idx, T_K.entry idx ∈ Set.range ι) ∧
        ∀ (zs : Fin r → L.JSub) (n : ℕ), 0 < n →
          let W_all := CoordObj.kronFold r fun k =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))
          (X₀.price hr (x ∘ zs)).eval T - C_T / (n : ℝ) ≤
            L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T_K) - (n : ℝ) * (r : ℝ) * b ∧
          L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T_K) - (n : ℝ) * (r : ℝ) * b ≤
            (X₀.price hr (x ∘ zs)).eval T := by
    intro r hr T hT
    obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
    have hcT : ∃ idx, cT idx ≠ 0 := (coordTensor_ne_zero_iff nT cT).mp (by
      intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
    let T_c : CoordObj F r := ⟨nT, cT⟩
    let T_K : CoordObj (K) (d + r) := CoordObj.relabel (Fin.natAdd d) ⟨nT, fun idx => ι (cT idx)⟩
    have hTK : T_K.NeZero := CoordObj.relabel_neZero _ (by obtain ⟨idx, h⟩ := hcT; exact ⟨idx, (map_ne_zero _).mpr h⟩)
    let C_T : ℝ := (∑ k : Fin r, (Real.log (T_K.dims (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD D)
    refine ⟨T_K, hTK, C_T, fun idx => ⟨cT _, rfl⟩, fun zs n hn => ?_⟩
    have hval_eq : (X₀.price hr (x ∘ zs)).eval T = (P_min zs).val T_K := by
      rw [hx_price hr zs T hT, hP_sys_eval hr zs T hT]
      have hiso : MME.TensorObj.Isomorphic (relabelObj F (Fin.natAdd d) T)
          (coordTensor F (CoordObj.relabel (Fin.natAdd d) T_c).dims (CoordObj.relabel (Fin.natAdd d) T_c).entry) :=
        ⟨MME.TensorObj.Restrict.trans (relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ T_c).1,
         MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ T_c).2 (relabelObj_map_restrict _ hT_iso.2)⟩
      rw [price_eval_congr_iso _ hiso,
        (P_min zs).restrictToF_eval_coord ι L.algebraMap_F_mem_O hD (by omega) _ _
          (CoordObj.relabel_neZero (X := T_c) (Fin.natAdd d) hcT)]
    rw [hval_eq]
    have hV_item : ∀ k : Fin r,
        CoordObj.kron (⟨fun s => n_U s ^ M, (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs k).1)) M).entry⟩ : CoordObj K (d + 1))
          (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) =
        pinVK ι hd n_U U_poly M (L.sVar + (zs k).1) := fun k => (pinVK_eq ι hd n_U U_poly M (L.sVar + (zs k).1)).symm
    have hct := hPC.ct_over_n o (n_U := fun s => n_U s ^ M)
      (fun k => (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs k).1)) M).entry)
      (fun k => ValuedPrice.kronPow_neZero (hU_z_ne (zs k)) M)
      (P_min zs) (hP_min_ext zs)
      (fun k => by dsimp only []; rw [hV_item k]; exact (hP_min_val zs k).trans (hV_z_eq_b (zs k)).2.symm)
      T_K hTK n hn
    have hV_sum : (∑ k : Fin r, L.pVal.betaVal (CoordObj.kron
        (⟨fun s => n_U s ^ M, (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs k).1)) M).entry⟩ : CoordObj K (d + 1))
        (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)))) = (r : ℝ) * b := by
      calc _ = ∑ k : Fin r, b := Finset.sum_congr rfl fun k _ => by rw [hV_item k]; exact (hV_z_eq_b (zs k)).2
        _ = (r : ℝ) * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hW_eq : (CoordObj.kronFold r fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
        (CoordObj.kron (⟨fun s => n_U s ^ M, (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs k).1)) M).entry⟩ : CoordObj K (d + 1))
          (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)))) =
        (CoordObj.kronFold r fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
          (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) := by
      congr 1; funext k; rw [hV_item k]
    rcases hct with ⟨h1, h2⟩
    dsimp only [] at h1 h2
    rw [hW_eq, hV_sum, ← mul_assoc] at h1 h2
    exact ⟨h1, h2⟩
  exact ⟨{
    X₀ := X₀, x := x, b := b, P_min := P_min, P_sys := P_sys, hb_def := rfl
    hU_z_ne := hU_z_ne, hV_z_eq_b := hV_z_eq_b, hb_le := hb_le
    hP_min_ext := hP_min_ext, hP_min_val := hP_min_val, hP_sys_scale := hP_sys_scale,
    hP_sys_eval := hP_sys_eval, hx_price := hx_price, hCT_bound := hCT_bound }⟩

private lemma pinning_shift_inv {n_U : Fin (d + 1) → ℕ}
    {U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F} {M : ℕ} {B : ℝ}
    (PD : PinningBase L n_U U_poly M B)
    (w : L.JSub) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (PD.X₀.price hr (fun k => PD.x ⟨(zs k).1 + w.1, L.J_add (zs k).2 w.2⟩)).eval T =
      (PD.X₀.price hr (PD.x ∘ zs)).eval T := by
  obtain ⟨T_K, hTK, C_T, hTK_F, hCT⟩ := PD.hCT_bound hr T hT
  let zs_w : Fin r → L.JSub := fun k => ⟨(zs k).1 + w.1, L.J_add (zs k).2 w.2⟩
  have hbeta_eq : ∀ n : ℕ, 0 < n →
      L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs_w k).1))) n) T_K) =
      L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) n) T_K) := fun n _ => by
    let P_n : PolyCoordObj (K) (d + r) :=
      PolyCoordObj.kron (PolyCoordObj.kronPow (PolyCoordObj.kronFold r fun k =>
        PolyCoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k))
          ((pinVp ι hd n_U U_poly M).compAffine (zs k).1 1)) n) (PolyCoordObj.const T_K)
    have hPn_eval : ∀ c : K, P_n.eval c =
        CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
          CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M ((zs k).1 + c))) n) T_K := fun c => by
      dsimp only [P_n]
      rw [PolyCoordObj.eval_kron, PolyCoordObj.eval_kronPow, PolyCoordObj.eval_kronFold, PolyCoordObj.eval_const]
      congr 1; congr 1; congr 1; funext k
      rw [PolyCoordObj.eval_relabel, PolyCoordObj.eval_compAffine, one_mul]; rfl
    have hPn_K0 : ∀ idx q, (P_n.poly idx).coeff q ∈ L.K0 := by
      choose S_z hS_z using fun k => (zs k).2.1
      let S_all : Finset ℕ := Finset.univ.biUnion S_z
      intro idx q
      refine ⟨S_all, fun π hπ => ?_⟩
      have hfix : P_n.FixedBy (L.σ_K π).toRingHom :=
        PolyCoordObj.fixedBy_kron (PolyCoordObj.fixedBy_kronPow (PolyCoordObj.fixedBy_kronFold fun k =>
          PolyCoordObj.fixedBy_relabel _ (PolyCoordObj.fixedBy_compAffine (L.pinVp_fixed n_U U_poly M π)
            (hS_z k π fun m hm => hπ m (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hm⟩)) (map_one _))) n)
          (PolyCoordObj.fixedBy_const fun idx' => by
            obtain ⟨a, ha⟩ := hTK_F idx'; rw [← ha]; exact L.σ_F π a)
      have h := congrArg (fun p => p.coeff q) (hfix idx)
      rwa [Polynomial.coeff_map] at h
    have hPn_ne : ∃ idx, P_n.poly idx ≠ 0 := by
      have hne : (P_n.eval L.sVar).NeZero := by
        rw [hPn_eval]
        refine ValuedPrice.kron_neZero (ValuedPrice.kronPow_neZero (ValuedPrice.kronFold_neZero fun k =>
          CoordObj.relabel_neZero _ (by rw [add_comm (zs k).1 L.sVar]; exact (PD.hV_z_eq_b (zs k)).1)) n) hTK
      obtain ⟨idx, hidx⟩ := hne
      exact ⟨idx, fun h0 => hidx (by change (P_n.poly idx).eval L.sVar = 0; rw [h0, Polynomial.eval_zero])⟩
    have hsh := (L.betaVal_shift_invariant P_n hPn_ne hPn_K0 w.1 ⟨w.2.1, le_of_lt w.2.2⟩).2
    rw [hPn_eval, hPn_eval] at hsh
    have harg1 : ∀ k, (zs k).1 + (L.sVar + w.1) = L.sVar + (zs_w k).1 := fun k => by dsimp only [zs_w]; ring
    have harg2 : ∀ k, (zs k).1 + L.sVar = L.sVar + (zs k).1 := fun k => add_comm _ _
    simpa only [harg1, harg2] using hsh
  have hdiff : ∀ ε : ℝ, 0 < ε → |(PD.X₀.price hr (PD.x ∘ zs_w)).eval T - (PD.X₀.price hr (PD.x ∘ zs)).eval T| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (|C_T| / ε)
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hCT1 := hCT zs_w n hn
    have hCT2 := hCT zs n hn
    dsimp only at hCT1 hCT2
    rw [hbeta_eq n hn] at hCT1
    have hCN : C_T / (n : ℝ) ≤ ε := by
      have h1 : |C_T| / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      exact (div_le_iff₀ hn_pos).mpr (by linarith [le_abs_self C_T])
    rw [abs_le]; constructor <;> linarith
  have h0 : |(PD.X₀.price hr (PD.x ∘ zs_w)).eval T - (PD.X₀.price hr (PD.x ∘ zs)).eval T| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [hdiff ε hε]) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private lemma pinning_perm_inv {n_U : Fin (d + 1) → ℕ}
    {U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F} {M : ℕ} {B : ℝ}
    (PD : PinningBase L n_U U_poly M B)
    (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (PD.X₀.price hr (fun k => PD.x ⟨L.σ_K (liftPerm π) (zs k).1, L.J_perm π (zs k).2⟩)).eval T =
      (PD.X₀.price hr (PD.x ∘ zs)).eval T := by
  obtain ⟨T_K, _, C_T, hTK_F, hCT⟩ := PD.hCT_bound hr T hT
  let zs_π : Fin r → L.JSub := fun k => ⟨L.σ_K (liftPerm π) (zs k).1, L.J_perm π (zs k).2⟩
  have hbeta_eq : ∀ n : ℕ, 0 < n →
      L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs_π k).1))) n) T_K) =
      L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) n) T_K) := fun n _ => by
    let W_z := CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
      CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))) n) T_K
    let W_π := CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun k =>
      CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs_π k).1))) n) T_K
    have hV_π : ∀ (k : Fin r), pinVK ι hd n_U U_poly M (L.sVar + (zs_π k).1) =
        ⟨(pinVK ι hd n_U U_poly M (L.sVar + (zs k).1)).dims,
          fun idx => L.σ_K (liftPerm π) ((pinVK ι hd n_U U_poly M (L.sVar + (zs k).1)).entry idx)⟩ := fun k => by
      dsimp only [pinVK, PolyCoordObj.eval]
      congr 1; funext idx
      have hfix := L.pinVp_fixed n_U U_poly M (liftPerm π) idx
      have hs : L.σ_K (liftPerm π) L.sVar = L.sVar := by dsimp only [sVar]; rw [L.σ_varU, liftPerm_none]
      calc ((pinVp ι hd n_U U_poly M).poly idx).eval (L.sVar + (zs_π k).1)
          = (((pinVp ι hd n_U U_poly M).poly idx).map (L.σ_K (liftPerm π)).toRingHom).eval
              (L.σ_K (liftPerm π) (L.sVar + (zs k).1)) := by rw [hfix, map_add, hs]
        _ = L.σ_K (liftPerm π) (((pinVp ι hd n_U U_poly M).poly idx).eval (L.sVar + (zs k).1)) :=
            Polynomial.eval_map_apply (L.σ_K (liftPerm π)).toRingHom (L.sVar + (zs k).1)
    have hW_eq : W_π = ⟨W_z.dims, fun idx => L.σ_K (liftPerm π) (W_z.entry idx)⟩ := by
      have hkron_map : ∀ {m : ℕ} (A B : CoordObj (K) m),
          CoordObj.kron ⟨A.dims, fun idx => L.σ_K (liftPerm π) (A.entry idx)⟩
            ⟨B.dims, fun idx => L.σ_K (liftPerm π) (B.entry idx)⟩ =
          ⟨(CoordObj.kron A B).dims, fun idx => L.σ_K (liftPerm π) ((CoordObj.kron A B).entry idx)⟩ := fun A B => by
        dsimp only [CoordObj.kron, CoordObj.kronCoord]; congr 1; funext idx; exact (map_mul _ _ _).symm
      have hpow_map : ∀ {m : ℕ} (A : CoordObj (K) m) (q : ℕ),
          CoordObj.kronPow ⟨A.dims, fun idx => L.σ_K (liftPerm π) (A.entry idx)⟩ q =
          ⟨(CoordObj.kronPow A q).dims, fun idx => L.σ_K (liftPerm π) ((CoordObj.kronPow A q).entry idx)⟩ := by
        intro m A q; induction q with
        | zero => dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord]; congr 1; funext _; exact (map_one _).symm
        | succ q ihq => change CoordObj.kron (CoordObj.kronPow _ q) _ = _; rw [ihq, hkron_map]; rfl
      have hfold_map : ∀ {m q : ℕ} (A : Fin q → CoordObj (K) m),
          CoordObj.kronFold q (fun k => ⟨(A k).dims, fun idx => L.σ_K (liftPerm π) ((A k).entry idx)⟩) =
          ⟨(CoordObj.kronFold q A).dims, fun idx => L.σ_K (liftPerm π) ((CoordObj.kronFold q A).entry idx)⟩ := by
        intro m q A; induction q with
        | zero =>
          rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
          dsimp only [CoordObj.one]; congr 1; funext _; exact (map_one _).symm
        | succ q ihq =>
          rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
          have h1 := ihq (fun k => A k.castSucc)
          rw [show Fin.foldl q (fun acc r => CoordObj.kron acc ⟨(A r.castSucc).dims, fun idx => L.σ_K (liftPerm π) ((A r.castSucc).entry idx)⟩) CoordObj.one =
            CoordObj.kronFold q (fun k => ⟨(A k.castSucc).dims, fun idx => L.σ_K (liftPerm π) ((A k.castSucc).entry idx)⟩) from rfl,
            h1, hkron_map]
      have hT_map : T_K = ⟨T_K.dims, fun idx => L.σ_K (liftPerm π) (T_K.entry idx)⟩ := by
        cases T_K with
        | mk dims entry =>
          congr 1; funext idx
          obtain ⟨a, ha⟩ := hTK_F idx; dsimp only [] at ha ⊢; rw [← ha, L.σ_F]
      dsimp only [W_π, W_z]
      have hstep : (fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs_π k).1))) =
          fun k => ⟨(CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))).dims,
            fun idx => L.σ_K (liftPerm π) ((CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (pinVK ι hd n_U U_poly M (L.sVar + (zs k).1))).entry idx)⟩ :=
        funext fun k => by rw [hV_π k]
      rw [hstep, hfold_map, hpow_map]
      conv_lhs => rw [hT_map]
      rw [hkron_map]
    change L.pVal.betaVal W_π = L.pVal.betaVal W_z
    rw [hW_eq]; exact L.betaVal_perm (liftPerm π) W_z
  have hdiff : ∀ ε : ℝ, 0 < ε → |(PD.X₀.price hr (PD.x ∘ zs_π)).eval T - (PD.X₀.price hr (PD.x ∘ zs)).eval T| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (|C_T| / ε)
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hCT1 := hCT zs_π n hn
    have hCT2 := hCT zs n hn
    dsimp only at hCT1 hCT2
    rw [hbeta_eq n hn] at hCT1
    have hCN : C_T / (n : ℝ) ≤ ε := by
      have h1 : |C_T| / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      exact (div_le_iff₀ hn_pos).mpr (by linarith [le_abs_self C_T])
    rw [abs_le]; constructor <;> linarith
  have h0 : |(PD.X₀.price hr (PD.x ∘ zs_π)).eval T - (PD.X₀.price hr (PD.x ∘ zs)).eval T| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [hdiff ε hε]) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private lemma pinning_star_ineq {n_U : Fin (d + 1) → ℕ}
    {U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F} {M : ℕ} {B : ℝ}
    (PD : PinningBase L n_U U_poly M B)
    {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r) (hT : T.t ≠ 0)
    (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ)
    (_hab_J : ∀ i, a i ∈ L.J ∧ b_dir i ∈ L.J)
    (hab_supp : ∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i)
    (hr_inf : 0 < r_inf)
    (_hr_inf_lt : ∀ i, (r_inf : WithTop ℚ) < L.ν (b_dir i))
    (u : ℕ) (hu_not : u ∉ S_var)
    (hu_J : ∀ i, a i + b_dir i * L.uVar u ∈ L.J)
    (hinf_J : ∀ i, a i + b_dir i * (L.tPow (-r_inf) * L.uVar u) ∈ L.J) :
    let evalAt (c : K) (hc : ∀ i, a i + b_dir i * c ∈ L.J) : ℝ :=
      (PD.X₀.price hr (fun i => PD.x ⟨a i + b_dir i * c, hc i⟩)).eval T
    (∀ c : K, c ∈ L.O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ L.J,
      evalAt c hc_J ≤ evalAt (L.uVar u) hu_J) ∧
    evalAt (L.uVar u) hu_J ≤ evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J ∧
    (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
      (∀ j, c j ∈ L.O0) →
      (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
      (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
      (∀ j, 0 < r_j j) →
      ∀ hc_j : ∀ j i, a i + b_dir i * (c j + L.tPow (r_j j) * L.uVar u) ∈ L.J,
        ∑ j : Fin k, (evalAt (L.uVar u) hu_J - evalAt (c j + L.tPow (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
          (evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J - evalAt (L.uVar u) hu_J) / (r_inf : ℝ)) := by
  intro evalAt
  obtain ⟨T_K, hTK, C_T, hTK_F, hCT⟩ := PD.hCT_bound hr T hT
  let S_opt : Finset (Option ℕ) := insert none (S_var.image some)
  have hu_opt : some u ∉ S_opt := by
    simp only [S_opt, Finset.mem_insert, Finset.mem_image, reduceCtorEq, Option.some.injEq, false_or]
    rintro ⟨m, hm, rfl⟩; exact hu_not hm
  let P_n (n : ℕ) : PolyCoordObj (K) (d + r) :=
    PolyCoordObj.kron (PolyCoordObj.kronPow (PolyCoordObj.kronFold r fun i =>
      PolyCoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d i))
        ((pinVp ι hd n_U U_poly M).compAffine (L.sVar + a i) (b_dir i))) n) (PolyCoordObj.const T_K)
  have hPn_eval : ∀ (n : ℕ) (c : K), (P_n n).eval c =
      CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun i =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d i))
          (pinVK ι hd n_U U_poly M (L.sVar + (a i + b_dir i * c)))) n) T_K := fun n c => by
    dsimp only [P_n]
    rw [PolyCoordObj.eval_kron, PolyCoordObj.eval_kronPow, PolyCoordObj.eval_kronFold, PolyCoordObj.eval_const]
    congr 1; congr 1; congr 1; funext i
    rw [PolyCoordObj.eval_relabel, PolyCoordObj.eval_compAffine, add_assoc]; rfl
  have hPn_fix : ∀ (n : ℕ) ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_opt, π v = v) →
      L.σ_K π ((P_n n).coeffAt ℓ idx) = (P_n n).coeffAt ℓ idx := fun n ℓ idx π hπ => by
    have hs : L.σ_K π L.sVar = L.sVar := by
      dsimp only [sVar]; rw [L.σ_varU, hπ none (Finset.mem_insert_self _ _)]
    have hab' : ∀ i, L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i =>
      hab_supp i π fun m hm => hπ (some m) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hm))
    exact PolyCoordObj.fixedBy_coeffAt (PolyCoordObj.fixedBy_kron (PolyCoordObj.fixedBy_kronPow (PolyCoordObj.fixedBy_kronFold fun i =>
      PolyCoordObj.fixedBy_relabel _ (PolyCoordObj.fixedBy_compAffine (L.pinVp_fixed n_U U_poly M π)
        (by change L.σ_K π (L.sVar + a i) = L.sVar + a i; rw [map_add, hs, (hab' i).1]) (hab' i).2)) n)
      (PolyCoordObj.fixedBy_const fun idx' => by
        obtain ⟨a₀, ha₀⟩ := hTK_F idx'; rw [← ha₀]; exact L.σ_F π a₀)) ℓ idx
  have hPn_nz : ∀ n : ℕ, ∃ ℓ : Fin ((P_n n).deg + 1), ∃ idx, (P_n n).coeffAt ℓ idx ≠ 0 := fun n =>
    PolyCoordObj.exists_coeffAt_ne_zero (c := L.uVar u) (by
      rw [hPn_eval]
      exact ValuedPrice.kron_neZero (ValuedPrice.kronPow_neZero (ValuedPrice.kronFold_neZero fun i =>
        CoordObj.relabel_neZero _ (PD.hV_z_eq_b ⟨_, hu_J i⟩).1) n) hTK)
  have hheq : ∀ (n : ℕ) (c : K),
      (fun idx => ∑ ℓ : Fin ((P_n n).deg + 1), c ^ ℓ.1 * (P_n n).coeffAt ℓ idx) = ((P_n n).eval c).entry :=
    fun n c => funext fun idx => ((P_n n).eval_eq_sum c idx).symm
  refine ⟨?_, ?_, ?_⟩
  · intro c hcO hc_J
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|C_T| / ε)
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstar_n := (L.star r (P_n n).dims (P_n n).deg (P_n n).coeffAt S_opt (hPn_nz n) (hPn_fix n)).2.1 (some u) hu_opt
    have hle_n := hstar_n.2.1 c hcO.2 (by
      have hne : ((P_n n).eval c).NeZero := by
        rw [hPn_eval]
        exact ValuedPrice.kron_neZero (ValuedPrice.kronPow_neZero (ValuedPrice.kronFold_neZero fun i =>
          CoordObj.relabel_neZero _ (PD.hV_z_eq_b ⟨_, hc_J i⟩).1) n) hTK
      obtain ⟨idx, hidx⟩ := hne
      exact ⟨idx, by dsimp only []; rw [← (P_n n).eval_eq_sum c idx]; exact hidx⟩)
    simp only [hheq] at hle_n
    change L.pVal.betaVal ((P_n n).eval c) ≤ L.pVal.betaVal ((P_n n).eval (L.uVar u)) at hle_n
    rw [hPn_eval, hPn_eval] at hle_n
    have h1 := hCT (fun i => ⟨a i + b_dir i * c, hc_J i⟩) n hn
    have h2 := hCT (fun i => ⟨a i + b_dir i * L.uVar u, hu_J i⟩) n hn
    change evalAt c hc_J - C_T / (n : ℝ) ≤ _ ∧ _ ≤ evalAt c hc_J at h1
    change evalAt (L.uVar u) hu_J - C_T / (n : ℝ) ≤ _ ∧ _ ≤ evalAt (L.uVar u) hu_J at h2
    have hCN : C_T / (n : ℝ) ≤ ε := by
      have hlt : |C_T| / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hmul := (div_lt_iff₀ hε).mp hlt
      exact (div_le_iff₀ hn_pos).mpr (by linarith [le_abs_self C_T])
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|C_T| / ε)
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstar_n := (L.star r (P_n n).dims (P_n n).deg (P_n n).coeffAt S_opt (hPn_nz n) (hPn_fix n)).2.2.1
      (some u) r_inf hu_opt hr_inf
    have hle_n := hstar_n.2.1
    simp only [hheq] at hle_n
    change L.pVal.betaVal ((P_n n).eval (L.uVar u)) ≤ L.pVal.betaVal ((P_n n).eval (L.tPow (-r_inf) * L.uVar u)) at hle_n
    rw [hPn_eval, hPn_eval] at hle_n
    have h1 := hCT (fun i => ⟨a i + b_dir i * L.uVar u, hu_J i⟩) n hn
    have h2 := hCT (fun i => ⟨a i + b_dir i * (L.tPow (-r_inf) * L.uVar u), hinf_J i⟩) n hn
    change evalAt (L.uVar u) hu_J - C_T / (n : ℝ) ≤ _ ∧ _ ≤ evalAt (L.uVar u) hu_J at h1
    change evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J - C_T / (n : ℝ) ≤ _ ∧ _ ≤ evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J at h2
    have hCN : C_T / (n : ℝ) ≤ ε := by
      have hlt : |C_T| / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hmul := (div_lt_iff₀ hε).mp hlt
      exact (div_le_iff₀ hn_pos).mpr (by linarith [le_abs_self C_T])
    linarith
  · intro k c r_j hc_O hc_supp hc_sep hr_j hc_j
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K_wt : ℝ := (∑ j : Fin k, (1 : ℝ) / (r_j j : ℝ)) + 1 / (r_inf : ℝ)
    have hK_nn : 0 ≤ K_wt := by
      dsimp only [K_wt]
      have h1 : 0 ≤ ∑ j : Fin k, (1 : ℝ) / (r_j j : ℝ) :=
        Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (by exact_mod_cast le_of_lt (hr_j j))
      have h2 : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((|C_T| * K_wt + 1) / ε)
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstar_n := ((L.star r (P_n n).dims (P_n n).deg (P_n n).coeffAt S_opt (hPn_nz n) (hPn_fix n)).2.2.2
      k c r_j r_inf (some u) hu_opt (fun j => (hc_O j).2)
      (fun j π hπ => hc_supp j π fun m hm => hπ (some m) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hm)))
      hc_sep hr_j hr_inf).2.1
    simp only [hheq] at hstar_n
    change ∑ j : Fin k, (L.pVal.betaVal ((P_n n).eval (L.uVar u)) -
        L.pVal.betaVal ((P_n n).eval (c j + L.tPow (r_j j) * L.uVar u))) / (r_j j : ℝ) ≤
      (L.pVal.betaVal ((P_n n).eval (L.tPow (-r_inf) * L.uVar u)) -
        L.pVal.betaVal ((P_n n).eval (L.uVar u))) / (r_inf : ℝ) at hstar_n
    simp only [hPn_eval] at hstar_n
    let β_fn (z_c : K) : ℝ :=
      L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun i =>
        CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d i))
          (pinVK ι hd n_U U_poly M (L.sVar + (a i + b_dir i * z_c)))) n) T_K) - (n : ℝ) * (r : ℝ) * PD.b
    have hbu := hCT (fun i => ⟨a i + b_dir i * L.uVar u, hu_J i⟩) n hn
    have hbinf := hCT (fun i => ⟨a i + b_dir i * (L.tPow (-r_inf) * L.uVar u), hinf_J i⟩) n hn
    change evalAt (L.uVar u) hu_J - C_T / (n : ℝ) ≤ β_fn (L.uVar u) ∧
      β_fn (L.uVar u) ≤ evalAt (L.uVar u) hu_J at hbu
    change evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J - C_T / (n : ℝ) ≤ β_fn (L.tPow (-r_inf) * L.uVar u) ∧
      β_fn (L.tPow (-r_inf) * L.uVar u) ≤ evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J at hbinf
    have hbj : ∀ j : Fin k, evalAt (c j + L.tPow (r_j j) * L.uVar u) (hc_j j) - C_T / (n : ℝ) ≤
          β_fn (c j + L.tPow (r_j j) * L.uVar u) ∧
        β_fn (c j + L.tPow (r_j j) * L.uVar u) ≤ evalAt (c j + L.tPow (r_j j) * L.uVar u) (hc_j j) :=
      fun j => hCT (fun i => ⟨a i + b_dir i * (c j + L.tPow (r_j j) * L.uVar u), hc_j j i⟩) n hn
    have hstar_shift : ∑ j : Fin k, (β_fn (L.uVar u) - β_fn (c j + L.tPow (r_j j) * L.uVar u)) / (r_j j : ℝ) ≤
        (β_fn (L.tPow (-r_inf) * L.uVar u) - β_fn (L.uVar u)) / (r_inf : ℝ) := by
      have heq1 : ∀ x y : K, β_fn x - β_fn y =
          L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun i =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d i))
              (pinVK ι hd n_U U_poly M (L.sVar + (a i + b_dir i * x)))) n) T_K) -
          L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (CoordObj.kronFold r fun i =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d i))
              (pinVK ι hd n_U U_poly M (L.sVar + (a i + b_dir i * y)))) n) T_K) :=
        fun x y => by dsimp only [β_fn]; ring
      simp only [heq1]; exact hstar_n
    have hL_diff : ∑ j : Fin k, (evalAt (L.uVar u) hu_J - evalAt (c j + L.tPow (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
        (∑ j : Fin k, (β_fn (L.uVar u) - β_fn (c j + L.tPow (r_j j) * L.uVar u)) / (r_j j : ℝ)) +
          (C_T / (n : ℝ)) * ∑ j : Fin k, (1 : ℝ) / (r_j j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hrj : (0 : ℝ) < (r_j j : ℝ) := by exact_mod_cast hr_j j
      rw [mul_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [hbu.1, (hbj j).2]) (le_of_lt hrj)
    have hR_diff : (β_fn (L.tPow (-r_inf) * L.uVar u) - β_fn (L.uVar u)) / (r_inf : ℝ) ≤
        (evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J - evalAt (L.uVar u) hu_J) / (r_inf : ℝ) +
          (C_T / (n : ℝ)) * (1 / (r_inf : ℝ)) := by
      have hrinf : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
      rw [mul_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [hbinf.2, hbu.1]) (le_of_lt hrinf)
    have herr : (C_T / (n : ℝ)) * K_wt ≤ ε := by
      have hlt : (|C_T| * K_wt + 1) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hmul := (div_lt_iff₀ hε).mp hlt
      have hle1 : C_T * K_wt ≤ |C_T| * K_wt := mul_le_mul_of_nonneg_right (le_abs_self C_T) hK_nn
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    dsimp only [K_wt] at herr; linarith



/-- Pure-real tail for `pinning_cont_at_infty` (extracted to stay well below 150k heartbeats). -/
private lemma pinning_cont_real_tail {D M_r b Q_r qz u_z u_0 v_0 dist_val ε C_U thr : ℝ}
    (hD : 0 < D) (hM_pos : 0 < M_r) (hε : 0 < ε) (hdist_nn : 0 ≤ dist_val)
    (hCU : C_U = D * Real.log Q_r - (b - D * Real.log 3) / M_r)
    (hthr : thr = (2 * cD D * ε ^ 2) / (M_r * D))
    (hqz_gt : C_U - D * Real.log thr < qz)
    (huz_ge : (b - D * Real.log 3) / M_r ≤ u_z)
    (hmono_u : u_0 ≤ D * Real.log (Real.exp (u_z / D) + Real.exp ((D * Real.log Q_r - qz) / D)))
    (hsp_diff : v_0 - b = M_r * (u_0 - u_z))
    (hpin : b ≤ (1 / 2) * b + (1 / 2) * v_0 - cD D * dist_val ^ 2) :
    dist_val ≤ ε := by
  have hc_pos : 0 < cD D := cD_pos hD
  have hthr_pos : 0 < thr := by rw [hthr]; positivity
  have hdiff_u : u_0 ≤ u_z + D * Real.log (1 + Real.exp ((C_U - qz) / D)) := by
    have hfact : Real.exp (u_z / D) + Real.exp ((D * Real.log Q_r - qz) / D) =
        Real.exp (u_z / D) * (1 + Real.exp ((D * Real.log Q_r - u_z - qz) / D)) := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfact, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp,
      mul_add, mul_div_cancel₀ _ (ne_of_gt hD)] at hmono_u
    have hexp_le : Real.exp ((D * Real.log Q_r - u_z - qz) / D) ≤
        Real.exp ((C_U - qz) / D) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hCU, huz_ge]) (le_of_lt hD))
    have hlog_le : D * Real.log (1 + Real.exp ((D * Real.log Q_r - u_z - qz) / D)) ≤
        D * Real.log (1 + Real.exp ((C_U - qz) / D)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith only [hexp_le])) (le_of_lt hD)
    linarith only [hmono_u, hlog_le]
  have hlog1 : Real.log (1 + Real.exp ((C_U - qz) / D)) ≤ Real.exp ((C_U - qz) / D) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp ((C_U - qz) / D))
    linarith only [this]
  have hV_diff : v_0 - b ≤ M_r * D * Real.exp ((C_U - qz) / D) := by
    have h1 : u_0 - u_z ≤ D * Real.exp ((C_U - qz) / D) := by
      have hDlog := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hD)
      linarith only [hdiff_u, hDlog]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_pos)
    linarith only [hsp_diff, h2]
  have hsq_le : cD D * dist_val ^ 2 ≤ (1 / 2) * (M_r * D) * Real.exp ((C_U - qz) / D) := by
    linarith only [hpin, hV_diff]
  have hexp_thr : Real.exp ((C_U - qz) / D) ≤ thr := by
    rw [← Real.exp_log hthr_pos]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hD).mpr (by linarith only [hqz_gt]))
  have h1 : (1 / 2) * (M_r * D) * Real.exp ((C_U - qz) / D) ≤ (1 / 2) * (M_r * D) * thr :=
    mul_le_mul_of_nonneg_left hexp_thr (by positivity)
  have h2 : (1 / 2) * (M_r * D) * thr = cD D * ε ^ 2 := by
    rw [hthr]; field_simp [ne_of_gt hM_pos, ne_of_gt hD]
  have hsq_c : cD D * dist_val ^ 2 ≤ cD D * ε ^ 2 := by linarith only [hsq_le, h1, h2]
  have hsq_eps : dist_val ^ 2 ≤ ε ^ 2 := le_of_mul_le_mul_left hsq_c hc_pos
  have habs : |dist_val| ≤ |ε| := sq_le_sq.mp hsq_eps
  rwa [abs_of_nonneg hdist_nn, abs_of_pos hε] at habs

private lemma pinning_cont_at_infty [hPC : PinCoreOracle ι L.V L.algebraMap_F_mem_O H.scale H.scale_pos hd L.pVal]
    {n_U : Fin (d + 1) → ℕ}
    {U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F} {M : ℕ} (hM : 0 < M) {B : ℝ}
    (PD : PinningBase L n_U U_poly M B) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℚ, ∀ z : L.JSub, (R : WithTop ℚ) ≤ L.ν z.1 → dist (PD.x L.z0) (PD.x z) ≤ ε := by
  intro ε hε
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let o : Fin d := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  let Q_tot : ℕ := ∏ s : Fin (d + 1), n_U s
  have hQ_pos : 0 < Q_tot := by
    obtain ⟨idx, _⟩ := PD.hU_z_ne L.z0
    exact Finset.prod_pos fun s _ => Fin.pos (idx s)
  let C_U : ℝ := D * Real.log (Q_tot : ℝ) - (PD.b - D * Real.log 3) / (M : ℝ)
  have hc_pos : 0 < cD D := cD_pos hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let thr : ℝ := (2 * cD D * ε ^ 2) / ((M : ℝ) * D)
  have hthr_pos : 0 < thr := by positivity
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max 1 (C_U - D * Real.log thr))
  refine ⟨(R_nat : ℚ), fun z hz => ?_⟩
  by_cases hz0 : z.1 = 0
  · have hzeq : z = L.z0 := Subtype.ext hz0
    rw [hzeq, dist_self]; exact le_of_lt hε
  · obtain ⟨qz, hqz⟩ := L.V.ν_eq_coe_of_ne_zero hz0
    change L.ν z.1 = ↑qz at hqz
    have hqz_ge : (R_nat : ℚ) ≤ qz := WithTop.coe_le_coe.mp (hqz ▸ hz)
    let zs : Fin 2 → L.JSub := ![L.z0, z]
    let P₀ := PD.P_min zs
    let P₀_F := P₀.restrictToF ι L.algebraMap_F_mem_O hD (by omega)
    have hdist_eq : dist (PD.x L.z0) (PD.x z) = Price.dist (some P₀_F) (Fin.natAdd d 0) (Fin.natAdd d 1) := by
      have h1 : dist (PD.x L.z0) (PD.x z) = (PD.X₀.price (by omega : 1 < 2) (PD.x ∘ zs)).dist 0 1 :=
        (PD.X₀.price_edge (by omega : 1 < 2) (PD.x ∘ zs) 0 1).symm
      have h2 : (PD.X₀.price (by omega : 1 < 2) (PD.x ∘ zs)).dist 0 1 = (PD.P_sys (by omega) zs).dist 0 1 := by
        dsimp only [Price.dist]; congr 1
        refine PD.hx_price (by omega) zs (edgeObj F 2 0 1 2) ?_
        intro h0; have hiso := edgeObj_iso_coordTensor (F := F) (0 : Fin 2) 1 2
        obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
        exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) (0 : Fin 2) 1 (by omega : 0 < 2)) hg.symm
      have h3 := price_relabel_dist (some P₀_F) (Fin.natAdd d) (PD.P_sys (by omega) zs)
        (PD.hP_sys_eval (by omega) zs) 0 1
      rw [h1, h2, h3]
    let emb0 : Fin (d + 1) → Fin (d + 2) := Fin.snoc (Fin.castAdd 2) (Fin.natAdd d 0)
    let emb1 : Fin (d + 1) → Fin (d + 2) := Fin.snoc (Fin.castAdd 2) (Fin.natAdd d 1)
    have hpin := hPC.pinning_ineq P₀ (PD.hP_min_ext zs) o
      (CoordObj.kronPow (pinUK ι n_U U_poly L.sVar) M) (ValuedPrice.kronPow_neZero (by simpa [z0] using PD.hU_z_ne L.z0) M)
    have hV0_min : P₀.val (CoordObj.relabel emb0 (pinVK ι hd n_U U_poly M L.sVar)) = PD.b := by
      simpa [P₀, zs, z0, emb0] using PD.hP_min_val zs 0
    have hVz_min : P₀.val (CoordObj.relabel emb1 (pinVK ι hd n_U U_poly M (L.sVar + z.1))) = PD.b := by
      simpa [P₀, zs, emb1] using PD.hP_min_val zs 1
    have hsplit : ∀ (w : L.JSub),
        P₀.val (CoordObj.relabel emb1 (pinVK ι hd n_U U_poly M (L.sVar + w.1))) =
          (M : ℝ) * P₀.val (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + w.1))) +
            fD D (Price.dist (some P₀_F) (Fin.castAdd 2 o) (Fin.natAdd d 1)) := fun w => by
      rw [pinVK_eq ι hd, P₀.val_congr_oIso (CoordObj.relabel_neZero _ (ValuedPrice.kron_neZero
            (ValuedPrice.kronPow_neZero (PD.hU_z_ne w) M) (pinEoy_neZero hd)))
          (ValuedPrice.kron_neZero (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne w) M))
            (CoordObj.relabel_neZero _ (pinEoy_neZero hd)))
          (CoordObj.oIso_relabel_kron L.V.zero_mem_O L.V.one_mem_O emb1 _ _),
        P₀.kron_add (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne w) M))
          (CoordObj.relabel_neZero _ (pinEoy_neZero hd)),
        ValuedPrice.val_relabel_add_edge_gen ι L.algebraMap_F_mem_O hD hd L.pVal
          (by omega) P₀ (Fin.castAdd 2) (PD.hP_min_ext zs) o (Fin.natAdd d 1)]
      have hpow_rel : ∀ q, CoordObj.OIso L.V.O (CoordObj.relabel emb1 (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + w.1)) q))
          (CoordObj.kronPow (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + w.1))) q) := by
        intro q; induction q with
        | zero =>
          have h0 : ∀ {k'} (Z : CoordObj (K) k'), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
            dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
            have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
            cases hd0; rfl
          rw [h0, h0]
          exact ValuedPrice.oIso_symm (V := L.V) (CoordObj.oIso_of_modeEquivs L.V.zero_mem_O L.V.one_mem_O
            (fun _ => Equiv.mk (fun _ => ⟨0, by simp⟩) (fun _ => 0)
              (fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm)
              (fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega)))
            (fun _ => rfl))
        | succ q ihq =>
          change CoordObj.OIso L.V.O (CoordObj.relabel emb1 (CoordObj.kron (CoordObj.kronPow _ q) _))
            (CoordObj.kron (CoordObj.kronPow _ q) _)
          exact ValuedPrice.oIso_trans (V := L.V)
            (CoordObj.oIso_relabel_kron L.V.zero_mem_O L.V.one_mem_O emb1 _ _)
            (ValuedPrice.oIso_kron (V := L.V) ihq (ValuedPrice.oIso_refl (V := L.V) _))
      rw [P₀.val_congr_oIso (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne w) M))
          (ValuedPrice.kronPow_neZero (CoordObj.relabel_neZero _ (PD.hU_z_ne w)) M) (hpow_rel M),
        P₀.val_kronPow (CoordObj.relabel_neZero _ (PD.hU_z_ne w)) M]
    have hfac := fun idx => poly_eval_sub_factor ι (U_poly idx) L.sVar (L.sVar + z.1)
    choose q_idx hq_eq hq_O using hfac
    let Q_Δ : CoordObj (K) (d + 1) := ⟨n_U, q_idx⟩
    have hQ_O : ∀ idx, Q_Δ.entry idx ∈ L.V.O := fun idx =>
      hq_O idx L.V.O L.V.zero_mem_O L.V.one_mem_O (fun _ _ ha hb => L.V.add_mem_O ha hb)
        (fun _ _ ha hb => L.V.mul_mem_O ha hb) L.algebraMap_F_mem_O L.sVar_mem_O
        (L.V.add_mem_O L.sVar_mem_O (le_of_lt z.2.2))
    have hsub_eq : CoordObj.relabel emb1 (pinUK ι n_U U_poly L.sVar) =
        CoordObj.entryAdd (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + z.1))).entry
          (CoordObj.smul (-z.1) (CoordObj.relabel emb1 Q_Δ)).entry := by
      dsimp only [CoordObj.relabel, CoordObj.entryAdd, CoordObj.smul, pinUK, Q_Δ]
      congr 1; funext idx
      have h1 := hq_eq ((CoordObj.relabelIdxEquiv emb1 n_U).symm idx)
      have hsz : L.sVar - (L.sVar + z.1) = -z.1 := by ring
      rw [hsz] at h1; linear_combination h1
    have hprod_dims : (∏ s : Fin (d + 2), (CoordObj.relabel emb1 Q_Δ).dims s) = Q_tot := by
      change (∏ s : Fin (d + 2), ∏ i : { i : Fin (d + 1) // emb1 i = s }, n_U i.1) = ∏ i : Fin (d + 1), n_U i
      rw [← Finset.prod_fiberwise_of_maps_to (g := emb1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun s _ => ?_
      exact (Finset.prod_subtype (Finset.univ.filter fun i => emb1 i = s) (fun i => by simp) (fun i => n_U i)).symm
    have hR_le : CoordObj.ORestrict L.V.O (CoordObj.relabel emb1 (pinUK ι n_U U_poly L.sVar))
        (CoordObj.add (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + z.1))) (CoordObj.smul (-z.1) (CoordObj.diag Q_tot))) := by
      rw [hsub_eq]
      have h1 := CoordObj.oRestrict_entryAdd_add L.V.zero_mem_O L.V.one_mem_O (by omega)
        (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + z.1))).entry
        (CoordObj.smul (-z.1) (CoordObj.relabel emb1 Q_Δ)).entry
      have h2 : CoordObj.ORestrict L.V.O (CoordObj.relabel emb1 Q_Δ) (CoordObj.diag Q_tot) := by
        rw [← hprod_dims]
        exact CoordObj.oRestrict_le_diag_of_O L.V.zero_mem_O L.V.one_mem_O (by omega) (fun idx => hQ_O _)
      have h3 := CoordObj.oRestrict_add L.V.zero_mem_O
        (CoordObj.oRestrict_refl L.V.zero_mem_O L.V.one_mem_O (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + z.1))))
        (ValuedPrice.oRestrict_smul (V := L.V) (a := -z.1) h2)
      exact CoordObj.oRestrict_trans L.V.zero_mem_O (fun _ ha _ hb => L.V.add_mem_O ha hb)
        (fun _ ha _ hb => L.V.mul_mem_O ha hb) h1 h3
    have hmono_u := P₀.mono (CoordObj.relabel_neZero emb1 (by simpa [z0] using PD.hU_z_ne L.z0)) hR_le
    have hν_negz : L.V.ν (-z.1) = ↑qz := by change L.ν (-z.1) = ↑qz; rw [L.ν_neg]; exact hqz
    rw [P₀.direct_add (CoordObj.relabel_neZero emb1 (PD.hU_z_ne z))
        (ValuedPrice.smul_neZero (neg_ne_zero.mpr hz0) (ValuedPrice.diag_neZero hQ_pos)),
      P₀.smul_val (-z.1) qz hν_negz (ValuedPrice.diag_neZero hQ_pos),
      P₀.diag_val Q_tot hQ_pos] at hmono_u
    let u_z := P₀.val (CoordObj.relabel emb1 (pinUK ι n_U U_poly (L.sVar + z.1)))
    have hfD_le3 : fD D (Price.dist (some P₀_F) (Fin.castAdd 2 o) (Fin.natAdd d 1)) ≤ D * Real.log 3 := by
      dsimp only [fD]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (le_of_lt hD)
      have hd_le := (price_basics.2.2.1 F (by omega) (some P₀_F)).2.2.2.2.1 (Fin.castAdd 2 o) (Fin.natAdd d 1)
      change Price.dist (some P₀_F) _ _ ≤ D at hd_le
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : Real.exp (Price.dist (some P₀_F) (Fin.castAdd 2 o) (Fin.natAdd d 1) * Real.log 2 / D) ≤ 2 := by
        conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr ((div_le_iff₀ hD).mpr (by nlinarith))
      linarith
    have huz_ge : (PD.b - D * Real.log 3) / (M : ℝ) ≤ u_z := by
      have hsp := hsplit z; rw [hVz_min] at hsp
      exact (div_le_iff₀ hM_pos).mpr (by linarith)

    have hsp0 := hsplit L.z0
    have hspz := hsplit z
    simp only [z0, add_zero] at hsp0
    rw [hVz_min] at hspz
    have hsp_diff : P₀.val (CoordObj.relabel emb1 (pinVK ι hd n_U U_poly M L.sVar)) - PD.b =
        (M : ℝ) * (P₀.val (CoordObj.relabel emb1 (pinUK ι n_U U_poly L.sVar)) - u_z) := by
      linarith only [hsp0, hspz]
    have hpin' : PD.b ≤ (1 / 2) * PD.b + (1 / 2) * P₀.val (CoordObj.relabel emb1 (pinVK ι hd n_U U_poly M L.sVar)) -
        cD D * (dist (PD.x L.z0) (PD.x z)) ^ 2 := by
      dsimp only at hpin
      change L.pVal.betaVal (CoordObj.kron (CoordObj.kronPow (pinUK ι n_U U_poly L.sVar) M) (pinEoy (K := K) hd)) ≤ _ at hpin
      rw [← pinVK_eq ι hd, ← PD.hb_def, hV0_min, ← hdist_eq] at hpin
      exact hpin
    have hqz_gt : C_U - D * Real.log thr < (qz : ℝ) := by
      have hqR : (R_nat : ℝ) ≤ (qz : ℝ) := by exact_mod_cast hqz_ge
      have hR_gt : C_U - D * Real.log thr < (R_nat : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR_nat
      linarith only [hqR, hR_gt]
    exact pinning_cont_real_tail hD hM_pos hε dist_nonneg rfl rfl hqz_gt huz_ge hmono_u hsp_diff hpin'

private lemma pinning_collapse_step3 {n_U : Fin (d + 1) → ℕ}
    {U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F} {M : ℕ} (hM : 0 < M) {B : ℝ}
    (PD : PinningBase L n_U U_poly M B)
    (hfreeze : ∀ z : L.JSub, PD.x z = PD.x L.z0)
    (a : ℕ) (ha : 0 < a) (zs : Fin a → L.JSub) :
    L.pVal.betaVal (CoordObj.kronFold a fun q => pinUK ι n_U U_poly (L.sVar + (zs q).1)) ≤
      (a : ℝ) * (B + H.scale * Real.log 3 / (M : ℝ)) := by
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let o : Fin d := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  let zs' : Fin (a + 1) → L.JSub := Fin.snoc zs L.z0
  let P₀ := PD.P_min zs'
  let P₀_F := P₀.restrictToF ι L.algebraMap_F_mem_O hD (by omega)
  let y_last : Fin (d + (a + 1)) := Fin.natAdd d (Fin.last a)
  let emb_y : Fin (d + (a + 1)) → (Fin (d + 1) → Fin (d + (a + 1))) := fun y => Fin.snoc (Fin.castAdd (a + 1)) y
  have hdist0 : ∀ q : Fin a, Price.dist (some P₀_F) y_last (Fin.natAdd d q.castSucc) = 0 := fun q => by
    have h1 : dist (PD.x (zs' (Fin.last a))) (PD.x (zs' q.castSucc)) =
        (PD.X₀.price (by omega : 1 < a + 1) (PD.x ∘ zs')).dist (Fin.last a) q.castSucc :=
      (PD.X₀.price_edge (by omega : 1 < a + 1) (PD.x ∘ zs') (Fin.last a) q.castSucc).symm
    have h2 : (PD.X₀.price (by omega : 1 < a + 1) (PD.x ∘ zs')).dist (Fin.last a) q.castSucc =
        (PD.P_sys (by omega) zs').dist (Fin.last a) q.castSucc := by
      dsimp only [Price.dist]; congr 1
      refine PD.hx_price (by omega) zs' (edgeObj F (a + 1) (Fin.last a) q.castSucc 2) ?_
      intro h0; have hiso := edgeObj_iso_coordTensor (F := F) (Fin.last a) q.castSucc 2
      obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
      exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) _ _ (by omega : 0 < 2)) hg.symm
    have h3 := price_relabel_dist (some P₀_F) (Fin.natAdd d) (PD.P_sys (by omega) zs')
      (PD.hP_sys_eval (by omega) zs') (Fin.last a) q.castSucc
    rw [← h3, ← h2, ← h1, hfreeze (zs' (Fin.last a)), hfreeze (zs' q.castSucc), dist_self]
  have hUq_le : ∀ q : Fin a,
      P₀.val (CoordObj.relabel (emb_y y_last) (pinUK ι n_U U_poly (L.sVar + (zs q).1))) ≤
        B + D * Real.log 3 / (M : ℝ) := fun q => by
    let y_q : Fin (d + (a + 1)) := Fin.natAdd d q.castSucc
    have hne_y : y_last ≠ y_q := fun h => by
      have := congrArg Fin.val h; simp [y_last, y_q] at this; omega
    have hdim1 : (CoordObj.relabel (emb_y y_q) (pinUK ι n_U U_poly (L.sVar + (zs q).1))).dims y_last = 1 := by
      change ∏ s : { s : Fin (d + 1) // emb_y y_q s = y_last }, n_U s.1 = 1
      have hemp : IsEmpty { s : Fin (d + 1) // emb_y y_q s = y_last } :=
        ⟨fun ⟨s, hs⟩ => by
          refine Fin.lastCases (fun h => ?_) (fun i h => ?_) s hs
          · simp only [emb_y, Fin.snoc_last] at h; exact hne_y h.symm
          · simp only [emb_y, Fin.snoc_castSucc] at h
            have := congrArg Fin.val h; simp [y_last] at this; omega⟩
      exact Fintype.prod_empty _
    have hswap_emb : (Equiv.swap y_last y_q : Fin (d + (a + 1)) → Fin (d + (a + 1))) ∘ emb_y y_q = emb_y y_last :=
      funext fun s => by
        refine Fin.lastCases ?_ (fun i => ?_) s
        · simp only [Function.comp_apply, emb_y, Fin.snoc_last]; exact Equiv.swap_apply_right y_last y_q
        · simp only [Function.comp_apply, emb_y, Fin.snoc_castSucc]
          have h1 : Fin.castAdd (a + 1) i ≠ y_last := fun h => by
            have := congrArg Fin.val h; simp [y_last] at this; omega
          have h2 : Fin.castAdd (a + 1) i ≠ y_q := fun h => by
            have := congrArg Fin.val h; simp [y_q] at this; omega
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hcomp := CoordObj.oIso_relabel_comp L.V.zero_mem_O L.V.one_mem_O (emb_y y_q) (Equiv.swap y_last y_q)
      (pinUK ι n_U U_poly (L.sVar + (zs q).1))
    rw [hswap_emb] at hcomp
    have hmove := CoordObj.oRestrict_move_one_leg L.V.zero_mem_O L.V.one_mem_O hne_y
      (CoordObj.relabel (emb_y y_q) (pinUK ι n_U U_poly (L.sVar + (zs q).1))) hdim1
    have hR := CoordObj.oRestrict_trans L.V.zero_mem_O (fun _ ha _ hb => L.V.add_mem_O ha hb)
      (fun _ ha _ hb => L.V.mul_mem_O ha hb) hcomp.2 hmove
    have hdim_pos : 0 < (CoordObj.relabel (emb_y y_q) (pinUK ι n_U U_poly (L.sVar + (zs q).1))).dims y_q := by
      obtain ⟨idx, _⟩ := CoordObj.relabel_neZero (emb_y y_q) (PD.hU_z_ne (zs q)); exact Fin.pos (idx y_q)
    have hle_move := P₀.mono (CoordObj.relabel_neZero (emb_y y_last) (PD.hU_z_ne (zs q))) hR
    rw [P₀.kron_add (CoordObj.relabel_neZero (emb_y y_q) (PD.hU_z_ne (zs q)))
        (ValuedPrice.edge_neZero y_last y_q hdim_pos),
      P₀.val_edge_eq_dist ι L.algebraMap_F_mem_O hD (by omega) y_last y_q hdim_pos,
      hdist0 q, zero_mul, add_zero] at hle_move
    have hVq : P₀.val (CoordObj.relabel (emb_y y_q) (pinVK ι hd n_U U_poly M (L.sVar + (zs q).1))) = PD.b := by
      have hzs_q : zs' q.castSucc = zs q := by simp [zs']
      simpa only [P₀, emb_y, y_q, hzs_q] using PD.hP_min_val zs' q.castSucc
    have hpow_rel : ∀ t, CoordObj.OIso L.V.O (CoordObj.relabel (emb_y y_q) (CoordObj.kronPow (pinUK ι n_U U_poly (L.sVar + (zs q).1)) t))
        (CoordObj.kronPow (CoordObj.relabel (emb_y y_q) (pinUK ι n_U U_poly (L.sVar + (zs q).1))) t) := by
      intro t; induction t with
      | zero =>
        have h0 : ∀ {k'} (Z : CoordObj (K) k'), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
          dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
          have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
          cases hd0; rfl
        rw [h0, h0]
        exact ValuedPrice.oIso_symm (V := L.V) (CoordObj.oIso_of_modeEquivs L.V.zero_mem_O L.V.one_mem_O
          (fun _ => Equiv.mk (fun _ => ⟨0, by simp⟩) (fun _ => 0)
            (fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm)
            (fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega)))
          (fun _ => rfl))
      | succ t iht =>
        change CoordObj.OIso L.V.O (CoordObj.relabel (emb_y y_q) (CoordObj.kron (CoordObj.kronPow _ t) _))
          (CoordObj.kron (CoordObj.kronPow _ t) _)
        exact ValuedPrice.oIso_trans (V := L.V)
          (CoordObj.oIso_relabel_kron L.V.zero_mem_O L.V.one_mem_O (emb_y y_q) _ _)
          (ValuedPrice.oIso_kron (V := L.V) iht (ValuedPrice.oIso_refl (V := L.V) _))
    rw [pinVK_eq ι hd, P₀.val_congr_oIso (CoordObj.relabel_neZero _ (ValuedPrice.kron_neZero
          (ValuedPrice.kronPow_neZero (PD.hU_z_ne (zs q)) M) (pinEoy_neZero hd)))
        (ValuedPrice.kron_neZero (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne (zs q)) M))
          (CoordObj.relabel_neZero _ (pinEoy_neZero hd)))
        (CoordObj.oIso_relabel_kron L.V.zero_mem_O L.V.one_mem_O (emb_y y_q) _ _),
      P₀.kron_add (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne (zs q)) M))
        (CoordObj.relabel_neZero _ (pinEoy_neZero hd)),
      P₀.val_congr_oIso (CoordObj.relabel_neZero _ (ValuedPrice.kronPow_neZero (PD.hU_z_ne (zs q)) M))
        (ValuedPrice.kronPow_neZero (CoordObj.relabel_neZero _ (PD.hU_z_ne (zs q))) M) (hpow_rel M),
      P₀.val_kronPow (CoordObj.relabel_neZero _ (PD.hU_z_ne (zs q))) M,
      ValuedPrice.val_relabel_add_edge_gen ι L.algebraMap_F_mem_O hD hd L.pVal
        (by omega) P₀ (Fin.castAdd (a + 1)) (PD.hP_min_ext zs') o y_q] at hVq
    have hfD_nn : 0 ≤ fD D (Price.dist (some P₀_F) (Fin.castAdd (a + 1) o) y_q) := by
      dsimp only [fD]
      exact mul_nonneg (le_of_lt hD) (Real.log_nonneg (by linarith [Real.exp_pos (Price.dist (some P₀_F) (Fin.castAdd (a + 1) o) y_q * Real.log 2 / D)]))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have h1 : (M : ℝ) * P₀.val (CoordObj.relabel (emb_y y_q) (pinUK ι n_U U_poly (L.sVar + (zs q).1))) ≤
        (M : ℝ) * B + D * Real.log 3 := by linarith [PD.hb_le]
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hM_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hM_pos)] at h2
    linarith
  have hy_fresh : ∀ i : Fin d, Fin.castAdd (a + 1) i ≠ y_last := fun i h => by
    have := congrArg Fin.val h; simp [y_last] at this; omega
  have hbeta_le := L.pVal.betaVal_le_val_relabel_snoc_gen P₀ (Fin.castAdd (a + 1))
    (Fin.castAdd_injective d (a + 1)) (PD.hP_min_ext zs') y_last hy_fresh
    (CoordObj.kronFold a fun q => pinUK ι n_U U_poly (L.sVar + (zs q).1))
    (ValuedPrice.kronFold_neZero fun q => PD.hU_z_ne (zs q))
  have hfold_rel : ∀ {t : ℕ} (g : Fin t → CoordObj (K) (d + 1)),
      CoordObj.OIso L.V.O (CoordObj.relabel (emb_y y_last) (CoordObj.kronFold t g))
        (CoordObj.kronFold t fun q => CoordObj.relabel (emb_y y_last) (g q)) := by
    intro t g; induction t with
    | zero =>
      rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
      exact ValuedPrice.oIso_symm (V := L.V) (CoordObj.oIso_of_modeEquivs L.V.zero_mem_O L.V.one_mem_O
        (fun _ => Equiv.mk (fun _ => ⟨0, by simp⟩) (fun _ => 0)
          (fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm)
          (fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega)))
        (fun _ => rfl))
    | succ t iht =>
      rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
      exact ValuedPrice.oIso_trans (V := L.V)
        (CoordObj.oIso_relabel_kron L.V.zero_mem_O L.V.one_mem_O (emb_y y_last) _ _)
        (ValuedPrice.oIso_kron (V := L.V) (iht fun q => g q.castSucc) (ValuedPrice.oIso_refl (V := L.V) _))
  rw [P₀.val_congr_oIso (CoordObj.relabel_neZero _ (ValuedPrice.kronFold_neZero fun q => PD.hU_z_ne (zs q)))
      (ValuedPrice.kronFold_neZero fun q => CoordObj.relabel_neZero _ (PD.hU_z_ne (zs q))) (hfold_rel _),
    P₀.val_kronFold fun q => CoordObj.relabel_neZero _ (PD.hU_z_ne (zs q))] at hbeta_le
  calc L.pVal.betaVal (CoordObj.kronFold a fun q => pinUK ι n_U U_poly (L.sVar + (zs q).1))
      ≤ ∑ q : Fin a, P₀.val (CoordObj.relabel (emb_y y_last) (pinUK ι n_U U_poly (L.sVar + (zs q).1))) := hbeta_le
    _ ≤ ∑ _q : Fin a, (B + D * Real.log 3 / (M : ℝ)) := Finset.sum_le_sum fun q _ => hUq_le q
    _ = (a : ℝ) * (B + D * Real.log 3 / (M : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Complete Lemma 4.2(2) (Pinning sites `x_z`)** packaged for Theorem 4.1 Steps 1–3! -/
private theorem exists_pinning_sites
    [hPC : PinCoreOracle ι L.V L.algebraMap_F_mem_O H.scale H.scale_pos hd L.pVal]
    (hBusProp : BusPropType F)
    (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
    (hU_ne : ∃ idx, U_poly idx ≠ 0)
    (M : ℕ) (hM : 0 < M)
    (B : ℝ)
    (hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
      Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B) :
    ∃ (X₀ : SpectralSpace F) (x : L.JSub → X₀.carrier),
      (∀ (w : L.JSub) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
        (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, L.J_add (zs k).2 w.2⟩)).eval T =
          (X₀.price hr (x ∘ zs)).eval T) ∧
      (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
        (X₀.price hr (fun k => x ⟨L.σ_K (liftPerm π) (zs k).1, L.J_perm π (zs k).2⟩)).eval T =
          (X₀.price hr (x ∘ zs)).eval T) ∧
      (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
        ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
          (∀ i, a i ∈ L.J ∧ b_dir i ∈ L.J) →
          (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
            L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i) →
          0 < r_inf →
          (∀ i, (r_inf : WithTop ℚ) < L.ν (b_dir i)) →
          let evalAt (c : K) (hc : ∀ i, a i + b_dir i * c ∈ L.J) : ℝ :=
            (X₀.price hr (fun i => x ⟨a i + b_dir i * c, hc i⟩)).eval T
          ∀ (u : ℕ), u ∉ S_var →
            ∀ (hu_J : ∀ i, a i + b_dir i * L.uVar u ∈ L.J)
              (hinf_J : ∀ i, a i + b_dir i * (L.tPow (-r_inf) * L.uVar u) ∈ L.J),
              (∀ c : K, c ∈ L.O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ L.J,
                evalAt c hc_J ≤ evalAt (L.uVar u) hu_J) ∧
              evalAt (L.uVar u) hu_J ≤ evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J ∧
              (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                (∀ j, c j ∈ L.O0) →
                (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
                (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
                (∀ j, 0 < r_j j) →
                ∀ hc_j : ∀ j i, a i + b_dir i * (c j + L.tPow (r_j j) * L.uVar u) ∈ L.J,
                  ∑ j : Fin k, (evalAt (L.uVar u) hu_J - evalAt (c j + L.tPow (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                    (evalAt (L.tPow (-r_inf) * L.uVar u) hinf_J - evalAt (L.uVar u) hu_J) / (r_inf : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℚ, ∀ z : L.JSub, (R : WithTop ℚ) ≤ L.ν z.1 → dist (x L.z0) (x z) ≤ ε) ∧
      ((∀ z : L.JSub, x z = x L.z0) →
        ∀ (a : ℕ), 0 < a → ∀ (zs : Fin a → L.JSub),
          L.pVal.betaVal (CoordObj.kronFold a fun q => pinUK ι n_U U_poly (L.sVar + (zs q).1)) ≤
            (a : ℝ) * (B + H.scale * Real.log 3 / (M : ℝ))) ∧
      (∀ z₁ z₂ : L.JSub, dist (x z₁) (x z₂) ≤ H.scale) := by
  obtain ⟨PD⟩ := L.build_pinningBase hBusProp n_U U_poly hU_ne M hM B hB
  have hdist_le : ∀ z₁ z₂ : L.JSub, dist (PD.x z₁) (PD.x z₂) ≤ H.scale := fun z₁ z₂ => by
    let zs : Fin 2 → L.JSub := ![z₁, z₂]
    have h1 : dist (PD.x z₁) (PD.x z₂) = (PD.X₀.price (by omega : 1 < 2) (PD.x ∘ zs)).dist 0 1 :=
      (PD.X₀.price_edge (by omega : 1 < 2) (PD.x ∘ zs) 0 1).symm
    have h2 : (PD.X₀.price (by omega : 1 < 2) (PD.x ∘ zs)).dist 0 1 = (PD.P_sys (by omega) zs).dist 0 1 := by
      dsimp only [Price.dist]; congr 1
      refine PD.hx_price (by omega) zs (edgeObj F 2 0 1 2) ?_
      intro h0; have hiso := edgeObj_iso_coordTensor (F := F) (0 : Fin 2) 1 2
      obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
      exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) (0 : Fin 2) 1 (by omega : 0 < 2)) hg.symm
    rw [h1, h2]
    exact le_trans ((price_basics.2.2.1 F (by omega) (PD.P_sys (by omega) zs)).2.2.2.2.1 0 1)
      (PD.hP_sys_scale (by omega) zs)
  exact ⟨PD.X₀, PD.x,
    fun w {_r} hr zs T hT => L.pinning_shift_inv PD w hr zs T hT,
    fun π {_r} hr zs T hT => L.pinning_perm_inv PD π hr zs T hT,
    fun {_r} hr T hT a b_dir S_var r_inf hab_J hab_supp hr_inf hr_inf_lt u hu_not hu_J hinf_J =>
      L.pinning_star_ineq PD hr T hT a b_dir S_var r_inf hab_J hab_supp hr_inf hr_inf_lt u hu_not hu_J hinf_J,
    L.pinning_cont_at_infty hM PD,
    fun hfreeze a ha zs => L.pinning_collapse_step3 hM PD hfreeze a ha zs,
    hdist_le⟩

end LaurentCtx


/-- Equality between `CoordObj.kronFold` on uniform-dimension tensors and `Nat.rec`-based `kronFoldCoord`. -/
private lemma kronFold_eq_kronFoldCoord {K : Type} [CommSemiring K] {k : ℕ} {n : Fin k → ℕ} :
    ∀ (a : ℕ) (f : Fin a → ((∀ s : Fin k, Fin (n s)) → K)),
      CoordObj.kronFold a (fun q => (⟨n, f q⟩ : CoordObj K k)) =
        ⟨fun s => n s ^ a,
          Nat.rec (motive := fun m => (Fin m → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ m)) → K))
            (fun _ _ => 1)
            (fun _ ih g => CoordObj.kronCoord (ih (fun q => g q.castSucc)) (g (Fin.last _))) a f⟩
  | 0, f => by
    have hdims : (fun s : Fin k => n s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
    rw [CoordObj.kronFold, Fin.foldl_zero]
    dsimp only [CoordObj.one]
    cases hdims; rfl
  | a + 1, f => by
    rw [CoordObj.kronFold, Fin.foldl_succ_last]
    have ih := kronFold_eq_kronFoldCoord a (fun q => f q.castSucc)
    change CoordObj.kron (CoordObj.kronFold a (fun q => (⟨n, f q.castSucc⟩ : CoordObj K k))) ⟨n, f (Fin.last a)⟩ = _
    rw [ih]
    rfl


end SimpleOmega94.FrozenPinningSites

open SimpleOmega94 in
theorem solution :
    ∀ (F : Type) [Field F] [Infinite F]
      (K : Type) [Field K]
      (ι : F →+* K)
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd)
      (ν : K → WithTop ℚ)
      (tPow : ℚ → K)
      (varU : Option ℕ → K)
      (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
      (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
      let D : ℝ := H.scale
      let uVar (n : ℕ) : K := varU (some n)
      let kronCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s * n₂ s)) → K :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → K) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → K :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → K)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let kronFoldCoord {k : ℕ} {n : Fin k → ℕ} :
          ∀ a : ℕ, (Fin a → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ a)) → K) :=
        Nat.rec (motive := fun a => (Fin a → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ a)) → K))
          (fun _ _ => 1)
          (fun _ ih f => kronCoord (ih (fun q => f q.castSucc)) (f (Fin.last _)))
      let addCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, Nat.sub_lt_left_of_lt_add (h2 s) (idx s).2⟩)
          else 0
      let diagCoord {k : ℕ} (q : ℕ) : (∀ _ : Fin k, Fin q) → K :=
        fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0
      let closeCoord {d' m : ℕ} {dims : Fin (d' + m) → ℕ}
          (c : (∀ s : Fin (d' + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d' r)) → K) :
          (∀ i : Fin d', Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d' r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
      let IsValPrice {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ) : Prop :=
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          q n₁ c₁ ≤ q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = q n₁ c₁ + q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
            D * Real.log (Real.exp (q n₁ c₁ / D) + Real.exp (q n₂ c₂ / D))) ∧
        (∀ r : ℕ, 0 < r → q (fun _ => r) (diagCoord r) = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          q n (fun idx => a * c idx) = q n c - (r : ℝ))
      let ExtendsVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p₀ n c
      let betaVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p₀ (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      let betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
          let ξ := fun j i => ι (ξ₀ j i)
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      let K0 : Set K :=
        { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
      let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
      let J : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) < ν x }
      -- Laurent lift properties from `laurent_lift_and_star`
      ∀ (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ a : F, (0 : WithTop ℚ) ≤ ν (ι a)) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (ι a) = ι a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
            p n (fun idx => σ_K π (c idx)) = p n c) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hp : IsValPrice p ∧
          (∀ (n : Fin d → ℕ) (c_F : (∀ s, Fin (n s)) → F), (∃ idx, c_F idx ≠ 0) →
            p n (fun idx => ι (c_F idx)) = Price.eval (some H) (coordTensor F n c_F)))
        (_hbetaF : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) → betaVal p dims c = betaPF dims c)
        (_hstar_laurent :
          ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
            (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
            (S_var : Finset (Option ℕ)),
            (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
            (∀ ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
            let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
              fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
            let P (c : K) : ℝ := betaVal p dims (Teval c)
            (∀ u₁ u₂ : Option ℕ, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
            (∀ u : Option ℕ, u ∉ S_var →
              (∃ idx, Teval (varU u) idx ≠ 0) ∧
              (∀ c : K, c ∈ O → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
              P (varU u) =
                sSup { r : ℝ | ∃ a : F,
                  (∃ idx, Teval (ι a) idx ≠ 0) ∧
                  r = P (ι a) }) ∧
            (∀ (u : Option ℕ) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
              (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
              P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
              P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
            (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : Option ℕ),
              u ∉ S_var →
              (∀ j : Fin k, c j ∈ O) →
              (∀ j : Fin k, ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
              (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
              (∀ j : Fin k, 0 < r j) →
              0 < r_inf →
              (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
              ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
                (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
              (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ)))
        -- Convexity/embedding properties from `busemann_convexity`
        (_hBusProp :
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z z' : Fin d') (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d' k : ℕ} (hd' : 1 < d')
              (w : Fin k → ℝ) (H₀ : Price F (d' + 1) (by omega))
              (H_e : Fin k → Price F (d' + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d', X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d',
              let a' : Fin (d' + 1) := Fin.castAdd 1 a
              let b' : Fin (d' + 1) := Fin.castAdd 1 b
              let y : Fin (d' + 1) := Fin.last d'
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d' + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d' m : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z : Fin m → Fin d') (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
            (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
            (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
              P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
            (∀ x : Fin m → Bool, 0 ≤ μ x) →
            (∑ x : Fin m → Bool, μ x) = 1 →
            (∀ r : Fin m,
              (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
            ∀ T : MME.TensorObj F m, T.t ≠ 0 →
              P.eval (relabelObj F z T) ≤
                ∑ x : Fin m → Bool,
                  μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
          (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
          (∀ (S₀ : Type)
              (P : ∀ {d' : ℕ} (hd' : 1 < d'), (Fin d' → S₀) → Price F d' hd'),
            (∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
                (x : Fin d₂ → S₀) (T : MME.TensorObj F d₁),
              T.t ≠ 0 → (P hd₁ (x ∘ f)).eval T = (P hd₂ x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι₀ : S₀ → X.carrier),
              ∀ {d' : ℕ} (hd' : 1 < d') (x : Fin d' → S₀) (T : MME.TensorObj F d'),
                T.t ≠ 0 → (X.price hd' (ι₀ ∘ x)).eval T = (P hd' x).eval T) ∧
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd'),
            ∃ (X : SpectralSpace F) (ι₀ : Fin d' → X.carrier),
              (∀ T : MME.TensorObj F d', T.t ≠ 0 → (X.price hd' ι₀).eval T = P.eval T) ∧
              (∀ i j : Fin d', dist (ι₀ i) (ι₀ j) = P.dist i j))),
        -- Pinning-core properties from `frozen_pinning_core`
        let cD : ℝ := (Real.log 2) ^ 2 / (40 * D)
        let padSiteDims {r : ℕ} (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry {r : ℕ} (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        let eoyDims (o : Fin d) : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord (o : Fin d) : (∀ s : Fin (d + 1), Fin (eoyDims o s)) → K :=
          addCoord (k := d + 1) (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        ∀ (_hPinCore :
            (∀ (q : ∀ (n : Fin (d + 2) → ℕ), ((∀ s : Fin (d + 2), Fin (n s)) → K) → ℝ),
              IsValPrice q → ExtendsVal p q →
              ∀ (o : Fin d) (n_U : Fin (d + 1) → ℕ) (U : (∀ s : Fin (d + 1), Fin (n_U s)) → K),
                (∃ idx, U idx ≠ 0) →
                let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
                let V : (∀ s : Fin (d + 1), Fin (n_V s)) → K := kronCoord U (eoyCoord o)
                let edge01Dims : Fin (d + 2) → ℕ :=
                  fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
                let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
                  fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
                betaVal p n_V V ≤
                  (1 / 2) * q (padSiteDims (r := 2) 0 n_V) (padSiteEntry (r := 2) 0 V) +
                  (1 / 2) * q (padSiteDims (r := 2) 1 n_V) (padSiteEntry (r := 2) 1 V) -
                  cD * (q edge01Dims edge01Coord / Real.log 2) ^ 2) ∧
            (∀ (r : ℕ) (n_V : Fin r → Fin (d + 1) → ℕ)
                (V_fam : ∀ k : Fin r, (∀ s : Fin (d + 1), Fin (n_V k s)) → K),
              (∀ k, ∃ idx, V_fam k idx ≠ 0) →
              ∃ q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ,
                IsValPrice q ∧ ExtendsVal p q ∧
                ∀ k : Fin r, q (padSiteDims k (n_V k)) (padSiteEntry k (V_fam k)) = betaVal p (n_V k) (V_fam k)) ∧
            (∀ (r : ℕ) (o : Fin d) (n_U : Fin (d + 1) → ℕ)
                (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
              (∀ k, ∃ idx, U_fam k idx ≠ 0) →
              let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
              let V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => kronCoord (U_fam k) (eoyCoord o)
              let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
                Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
                  (fun _ i => Fin.elim0 i)
                  (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
              let starDims : Fin (d + r) → ℕ :=
                Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
              let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
                fun idx =>
                  ∏ k : Fin r,
                    V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
                      (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
                      (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
              ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ),
                IsValPrice q → ExtendsVal p q →
                (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam k)) = betaVal p n_V (V_fam k)) →
                ∀ (n_T : Fin (d + r) → ℕ) (T : (∀ s : Fin (d + r), Fin (n_T s)) → K),
                  (∃ idx, T idx ≠ 0) →
                  ∀ (n : ℕ), 0 < n →
                    let C_T : ℝ := (∑ k : Fin r, (Real.log (n_T (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD)
                    let WT_dims : Fin (d + r) → ℕ := fun s => starDims s ^ n * n_T s
                    let WT_ent : (∀ s : Fin (d + r), Fin (WT_dims s)) → K :=
                      kronCoord (kronPowCoord starEnt n) T
                    q n_T T - C_T / (n : ℝ) ≤
                      betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ∧
                    betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ≤
                      q n_T T) ∧
            (∀ {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r') (o : Fin d)
                (n_U : Fin (d + 1) → ℕ) (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
              (∀ j, ∃ idx, U_fam j idx ≠ 0) →
              let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
              let V_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => kronCoord (U_fam j) (eoyCoord o)
              ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ)
                (q' : ∀ (n : Fin (d + r') → ℕ), ((∀ s : Fin (d + r'), Fin (n s)) → K) → ℝ),
                IsValPrice q → ExtendsVal p q →
                (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam (f k))) = betaVal p n_V (V_fam (f k))) →
                IsValPrice q' → ExtendsVal p q' →
                (∀ j : Fin r', q' (padSiteDims j n_V) (padSiteEntry j (V_fam j)) = betaVal p n_V (V_fam j)) →
                ∀ (Q_F : Price F (d + r) (by omega)) (Q'_F : Price F (d + r') (by omega)),
                  (∀ (n : Fin (d + r) → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                    Q_F.eval (coordTensor F n c) = q n (fun idx => ι (c idx))) →
                  (∀ (n : Fin (d + r') → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                    Q'_F.eval (coordTensor F n c) = q' n (fun idx => ι (c idx))) →
                  ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
                    Q_F.eval (relabelObj F (Fin.natAdd d) T) =
                      Q'_F.eval (relabelObj F (Fin.natAdd d ∘ f) T)))
          (n_U : Fin (d + 1) → ℕ)
          (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
          (_hU_ne : ∃ idx, U_poly idx ≠ 0)
          (M : ℕ) (_hM : 0 < M)
          (B : ℝ)
          (_hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
            Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B),
          ∃ (X₀ : SpectralSpace F) (x : { z : K // z ∈ J } → X₀.carrier),
            (∀ (w : { z : K // z ∈ J }) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ J }) (hz_add : ∀ k, (zs k).1 + w.1 ∈ J)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, hz_add k⟩)).eval T =
                (X₀.price hr (x ∘ zs)).eval T) ∧
            (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ J }) (hz_perm : ∀ k, σ_K (Equiv.optionCongr π) (zs k).1 ∈ J)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X₀.price hr (fun k => x ⟨σ_K (Equiv.optionCongr π) (zs k).1, hz_perm k⟩)).eval T =
                (X₀.price hr (x ∘ zs)).eval T) ∧
            (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
              ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
                (∀ i, a i ∈ J ∧ b_dir i ∈ J) →
                (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                  σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
                0 < r_inf →
                (∀ i, (r_inf : WithTop ℚ) < ν (b_dir i)) →
                let evalAt (c : K) (hc : ∀ i, a i + b_dir i * c ∈ J) : ℝ :=
                  (X₀.price hr (fun i => x ⟨a i + b_dir i * c, hc i⟩)).eval T
                ∀ (u : ℕ), u ∉ S_var →
                  ∀ (hu_J : ∀ i, a i + b_dir i * uVar u ∈ J)
                    (hinf_J : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ J),
                    (∀ c : K, c ∈ O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ J,
                      evalAt c hc_J ≤ evalAt (uVar u) hu_J) ∧
                    evalAt (uVar u) hu_J ≤ evalAt (tPow (-r_inf) * uVar u) hinf_J ∧
                    (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                      (∀ j, c j ∈ O0) →
                      (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                      (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                      (∀ j, 0 < r_j j) →
                      ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ J,
                        ∑ j : Fin k, (evalAt (uVar u) hu_J - evalAt (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                          (evalAt (tPow (-r_inf) * uVar u) hinf_J - evalAt (uVar u) hu_J) / (r_inf : ℝ))) ∧
            (∀ (h0J : (0 : K) ∈ J) (ε : ℝ), 0 < ε →
              ∃ R_val : ℚ, ∀ z : { z : K // z ∈ J }, (R_val : WithTop ℚ) ≤ ν z.1 →
                dist (x ⟨0, h0J⟩) (x z) ≤ ε) ∧
            (∀ z₁ z₂ : { z : K // z ∈ J }, dist (x z₁) (x z₂) ≤ H.scale) ∧
            ((∀ (h0J : (0 : K) ∈ J) (z : { z : K // z ∈ J }), x z = x ⟨0, h0J⟩) →
              ∀ (a : ℕ), 0 < a → ∀ (zs : Fin a → { z : K // z ∈ J }),
                betaVal p (fun s => n_U s ^ a)
                  (kronFoldCoord a (fun q idx => (U_poly idx).eval₂ ι (varU none + (zs q).1))) ≤
                  (a : ℝ) * (B + H.scale * Real.log 3 / (M : ℝ))) := by

  intro F _ _ K _ ι d hd H ν tPow varU σ_K p D uVar kronCoord kronPowCoord kronFoldCoord addCoord diagCoord closeCoord
    padRightDims padRightEntry O IsValPrice ExtendsVal betaVal betaPF K0 O0 J
    hν hσ hp hbetaF hstar_laurent hBusProp
    cD_thm padSiteDims padSiteEntry eoyDims eoyCoord hPinCore
    n_U U_poly hU_ne M hM B hB
  let L : SimpleOmega94.FrozenPinningSites.LaurentCtx F K ι hd H := {
    ν := ν, tPow := tPow, varU := varU, σ_K := σ_K, p := p
    ν_zero := hν.1, ν_eq_top := hν.2.1, ν_mul := hν.2.2.1
    ν_add := hν.2.2.2.1, ν_neg := hν.2.2.2.2.1, ν_tPow := hν.2.2.2.2.2.1
    ν_ι := hν.2.2.2.2.2.2.1, ν_varU := hν.2.2.2.2.2.2.2
    σ_F := hσ.1, σ_tPow := hσ.2.1, σ_varU := hσ.2.2.1, σ_ν := hσ.2.2.2.1
    σ_one := hσ.2.2.2.2.1, σ_mul := hσ.2.2.2.2.2.1, p_perm := hσ.2.2.2.2.2.2.1
    σ_fin_supp := hσ.2.2.2.2.2.2.2
    p_mono := hp.1.1, p_kron := hp.1.2.1, p_add := hp.1.2.2.1
    p_diag := hp.1.2.2.2.1, p_smul := hp.1.2.2.2.2, p_on_F := hp.2
    betaP_eq_betaPF := hbetaF, star := hstar_laurent }
  let toVP {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ)
      (hq : IsValPrice q) : SimpleOmega94.FrozenPinningSites.ValuedPrice L.V D k :=
    { val := fun X => q X.dims X.entry
      mono := fun hX hR => hq.1 _ _ _ _ hX hR
      kron_add := fun hX hY => hq.2.1 _ _ _ _ hX hY
      direct_add := fun hX hY => hq.2.2.1 _ _ _ _ hX hY
      diag_val := fun r hr => hq.2.2.2.1 r hr
      smul_val := fun a r hr {_} hX => hq.2.2.2.2 a r hr _ _ hX }
  have fromVP : ∀ {k : ℕ} (Q : SimpleOmega94.FrozenPinningSites.ValuedPrice L.V D k),
      IsValPrice (fun n e => Q.val ⟨n, e⟩) := fun Q =>
    ⟨fun _ _ _ _ hX hR => Q.mono hX hR,
     fun n₁ n₂ c₁ c₂ hX hY => Q.kron_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun n₁ n₂ c₁ c₂ hX hY => Q.direct_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun r hr => Q.diag_val r hr,
     fun a r hr n c hX => Q.smul_val a r hr (X := ⟨n, c⟩) hX⟩
  have hpadR_eq : ∀ {d' m : ℕ} (Q : SimpleOmega94.FrozenPinningSites.ValuedPrice L.V D (d' + m))
      (X : SimpleOmega94.FrozenPinningSites.CoordObj K d'), X.NeZero →
      Q.val ⟨padRightDims X.dims, padRightEntry X.entry⟩ =
      Q.val (SimpleOmega94.FrozenPinningSites.CoordObj.relabel (Fin.castAdd m) X) := fun {d' m} Q X hX => by
    have ho := SimpleOmega94.FrozenPinningSites.ValuedPrice.oIso_relabel_castAdd_padRight (V := L.V) (m := m) X
    have hne : (⟨padRightDims X.dims, padRightEntry X.entry⟩ :
        SimpleOmega94.FrozenPinningSites.CoordObj K (d' + m)).NeZero :=
      SimpleOmega94.FrozenPinningSites.ValuedPrice.neZero_of_oRestrict (V := L.V)
        (SimpleOmega94.FrozenPinningSites.CoordObj.relabel_neZero (Fin.castAdd m) hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenPinningSites.CoordObj.relabel_neZero (Fin.castAdd m) hX) hne ho).symm
  have hExt_to_raw : ∀ {m : ℕ} (Q : SimpleOmega94.FrozenPinningSites.ValuedPrice L.V D (d + m)),
      L.pVal.Extends Q → ExtendsVal p (fun n e => Q.val ⟨n, e⟩) := fun Q hExt n c hc => by
    dsimp only; rw [hpadR_eq Q ⟨n, c⟩ hc]; exact hExt ⟨n, c⟩ hc
  have hPC : SimpleOmega94.FrozenPinningSites.PinCoreOracle
      ι L.V L.algebraMap_F_mem_O H.scale H.scale_pos hd L.pVal :=
    SimpleOmega94.FrozenPinningSites.mkPinCoreOracle ι L.V L.algebraMap_F_mem_O H.scale H.scale_pos hd L.pVal
      (fun q ⟨Q, hQq, hQ_ext⟩ o n_U' U hU => by
        have hq_eq : q = fun n c => Q.val ⟨n, c⟩ := funext fun n => funext fun c => (hQq n c).symm
        rw [hq_eq]
        exact hPinCore.1 (fun n e => Q.val ⟨n, e⟩) (fromVP Q) (hExt_to_raw Q hQ_ext) o n_U' U hU)
      (fun r n_V V_fam hV => by
        obtain ⟨q, hq, hExt, hMin⟩ := hPinCore.2.1 r n_V V_fam hV
        refine ⟨toVP q hq, fun X hX => ?_, hMin⟩
        rw [← hpadR_eq (toVP q hq) X hX]; exact hExt X.dims X.entry hX)
      (fun r o n_U' U_fam hU Q hQ_ext hQ_min T hT n hn =>
        hPinCore.2.2.1 r o n_U' U_fam hU (fun n e => Q.val ⟨n, e⟩) (fromVP Q)
          (hExt_to_raw Q hQ_ext) hQ_min T.dims T.entry hT n hn)
      (fun {r r'} hr f o n_U' U_fam hU Q Q' hQ_ext hQ_min hQ'_ext hQ'_min T hT =>
        hPinCore.2.2.2 hr f o n_U' U_fam hU
          (fun n e => Q.val ⟨n, e⟩) (fun n e => Q'.val ⟨n, e⟩)
          (fromVP Q) (hExt_to_raw Q hQ_ext) hQ_min
          (fromVP Q') (hExt_to_raw Q' hQ'_ext) hQ'_min
          (some (Q.restrictToF ι L.algebraMap_F_mem_O H.scale_pos (by omega)))
          (some (Q'.restrictToF ι L.algebraMap_F_mem_O H.scale_pos (by omega)))
          (fun n c hc => Q.restrictToF_eval_coord ι L.algebraMap_F_mem_O H.scale_pos (by omega) n c hc)
          (fun n c hc => Q'.restrictToF_eval_coord ι L.algebraMap_F_mem_O H.scale_pos (by omega) n c hc)
          T hT)
  obtain ⟨X₀, x, hshift, hperm, hstar, hcont, hcoll, hdist_le⟩ :=
    L.exists_pinning_sites hBusProp n_U U_poly hU_ne M hM B hB
  refine ⟨X₀, x, ?_, ?_, ?_, ?_, hdist_le, ?_⟩
  · intro w r hr zs hz_add T hT
    exact hshift w hr zs T hT
  · intro π r hr zs hz_perm T hT
    exact hperm π hr zs T hT
  · intro r hr T hT a b_dir S_var r_inf hab hfix hr_inf hb_gt evalAt u hu hu_J hinf_J
    exact hstar hr T hT a b_dir S_var r_inf hab hfix hr_inf hb_gt u hu hu_J hinf_J
  · intro h0J ε hε
    exact hcont ε hε
  · intro hfreeze a ha zs
    have hbd := hcoll (hfreeze L.J_zero) a ha zs
    have heq := SimpleOmega94.FrozenPinningSites.kronFold_eq_kronFoldCoord a
      (fun q idx => (U_poly idx).eval₂ ι (varU none + (zs q).1))
    change L.pVal.betaVal (SimpleOmega94.FrozenPinningSites.CoordObj.kronFold a
      (fun q => ⟨n_U, fun idx => (U_poly idx).eval₂ ι (varU none + (zs q).1)⟩)) ≤ _ at hbd
    rw [heq] at hbd
    exact hbd
