-- Prove2me | solution 1 for SimpleOmega94.frozen_tree_zoom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:01:21.547413+00:00
-- url     : https://prove2.me/submissions/fddb3898-0dcd-43c1-9784-d1fb48a16902

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Theorems.hex_78.hex_39.Thm_SimpleOmega94_spectral_space_squared_midpoint
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenTreeZoom

/-! ## Section 1: Tensor / coordinate bridges -/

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

/-- Move-one-leg lemma: `relabel (swap a b) X ≤_O X ⊗ edge a b q`. -/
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

private lemma ν_eq_coe_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ q : ℚ, V.ν a = ↑q := by
  have hne : V.ν a ≠ ⊤ := fun h => ha ((V.ν_eq_top_iff a).mp h)
  cases h : V.ν a with
  | top => exact absurd h hne
  | coe q => exact ⟨q, rfl⟩

end VField

namespace ValuedPrice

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

namespace CoordObj

variable {K : Type} {d : ℕ}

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

private abbrev FieldE (F : Type) [Field F] := FractionRing (MvPolynomial (Option ℕ) F)
private abbrev RingR (F : Type) [Field F] := AddMonoidAlgebra (FieldE F) ℚ
private abbrev FieldK (F : Type) [Field F] := FractionRing (RingR F)

private noncomputable def tPowK (F : Type) [Field F] (q : ℚ) : FieldK F :=
  algebraMap (RingR F) (FieldK F) (AddMonoidAlgebra.single q (1 : FieldE F))

private noncomputable def varUK (F : Type) [Field F] (u : Option ℕ) : FieldK F :=
  algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X u))

/-- Two ring endomorphisms of `FieldK F` agreeing on `F`, `varUK`, and `tPowK` are equal. -/
private lemma ringHom_FieldK_ext {F : Type} [Field F] (φ₁ φ₂ : FieldK F →+* FieldK F)
    (hF : ∀ a : F, φ₁ (algebraMap F (FieldK F) a) = φ₂ (algebraMap F (FieldK F) a))
    (hU : ∀ u : Option ℕ, φ₁ (varUK F u) = φ₂ (varUK F u))
    (hT : ∀ q : ℚ, φ₁ (tPowK F q) = φ₂ (tPowK F q)) : φ₁ = φ₂ := by
  have hPoly : φ₁.comp (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F)) =
      φ₂.comp (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change φ₁ (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.C a)) =
        φ₂ (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.C a))
      have hC : algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.C a) =
          algebraMap F (FieldK F) a := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [hC]; exact hF a
    · intro u
      change φ₁ (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.X u)) =
        φ₂ (algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.X u))
      have hX : algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) (MvPolynomial.X u) = varUK F u := by
        dsimp only [varUK]; rw [← IsScalarTower.algebraMap_apply]
      rw [hX]; exact hU u
  have hE : φ₁.comp (algebraMap (FieldE F) (FieldK F)) = φ₂.comp (algebraMap (FieldE F) (FieldK F)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Option ℕ) F))
    exact RingHom.ext fun p => by
      change φ₁ (algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) p)) =
        φ₂ (algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) p))
      have hcomp : algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) p) =
          algebraMap (MvPolynomial (Option ℕ) F) (FieldK F) p :=
        (IsScalarTower.algebraMap_apply (MvPolynomial (Option ℕ) F) (FieldE F) (FieldK F) p).symm
      rw [hcomp]; exact RingHom.congr_fun hPoly p
  have hR : φ₁.comp (algebraMap (RingR F) (FieldK F)) = φ₂.comp (algebraMap (RingR F) (FieldK F)) := by
    refine RingHom.ext fun a => ?_
    change φ₁ (algebraMap (RingR F) (FieldK F) a) = φ₂ (algebraMap (RingR F) (FieldK F) a)
    have ha_sum : a = ∑ q ∈ a.coeff.support, AddMonoidAlgebra.single q (a.coeff q) := by
      have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → RingR F) (j : ℚ),
          (∑ q ∈ s, f q).coeff j = ∑ q ∈ s, (f q).coeff j := by
        intro α s f j; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          have hadd := congrArg (fun g => g j) (AddMonoidAlgebra.coeff_add (f i) (∑ q ∈ s, f q))
          change (f i + ∑ q ∈ s, f q).coeff j = (f i).coeff j + (∑ q ∈ s, f q).coeff j at hadd
          rw [hadd, ih]
      apply AddMonoidAlgebra.coeff_injective; ext j
      rw [hcoeff_sum]
      by_cases hj : j ∈ a.coeff.support
      · rw [Finset.sum_eq_single j]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro q _ hqj; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqj.symm]
        · intro h; exact absurd hj h
      · rw [Finsupp.notMem_support_iff.mp hj]
        symm; refine Finset.sum_eq_zero fun q hq => ?_
        have hqj : q ≠ j := fun h => hj (h ▸ hq)
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqj.symm]
    rw [ha_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsingle : AddMonoidAlgebra.single q (a.coeff q) =
        algebraMap (FieldE F) (RingR F) (a.coeff q) * AddMonoidAlgebra.single q (1 : FieldE F) := by
      change AddMonoidAlgebra.single q (a.coeff q) =
        AddMonoidAlgebra.single (0 : ℚ) (a.coeff q) * AddMonoidAlgebra.single q (1 : FieldE F)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hsingle, map_mul, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply (FieldE F) (RingR F) (FieldK F)]
    have h1 := RingHom.congr_fun hE (a.coeff q)
    have h2 := hT q
    change φ₁ (algebraMap (FieldE F) (FieldK F) (a.coeff q)) =
      φ₂ (algebraMap (FieldE F) (FieldK F) (a.coeff q)) at h1
    dsimp only [tPowK] at h2
    rw [h1, h2]
  exact IsLocalization.ringHom_ext (nonZeroDivisors (RingR F)) hR

/-- Additive group automorphism `q ↦ q / n` on `ℚ` for `n > 0`. -/
private def divNAddEquiv (n : ℕ) (hn : 0 < n) : ℚ ≃+ ℚ where
  toFun q := q / (n : ℚ)
  invFun q := (n : ℚ) * q
  left_inv q := mul_div_cancel₀ q (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)
  right_inv q := mul_div_cancel_left₀ q (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)
  map_add' q₁ q₂ := add_div q₁ q₂ (n : ℚ)

/-- Exponent-scaling ring automorphism `t^q ↦ t^{q/n}` on `RingR F`. -/
private noncomputable def thetaR (F : Type) [Field F] (n : ℕ) (hn : 0 < n) :
    RingR F ≃+* RingR F where
  toFun a := AddMonoidAlgebra.coeffEquiv.symm (a.coeff.equivMapDomain (divNAddEquiv n hn).toEquiv)
  invFun a := AddMonoidAlgebra.coeffEquiv.symm (a.coeff.equivMapDomain (divNAddEquiv n hn).symm.toEquiv)
  left_inv a := AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q => by
    change a.coeff ((divNAddEquiv n hn).symm ((divNAddEquiv n hn).symm.symm q)) = a.coeff q
    rw [AddEquiv.symm_symm, AddEquiv.symm_apply_apply])
  right_inv a := AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q => by
    change a.coeff ((divNAddEquiv n hn).symm.symm ((divNAddEquiv n hn).symm q)) = a.coeff q
    rw [AddEquiv.symm_symm, AddEquiv.apply_symm_apply])
  map_add' a b := AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q => by
    change (a + b).coeff ((divNAddEquiv n hn).symm q) =
      a.coeff ((divNAddEquiv n hn).symm q) + b.coeff ((divNAddEquiv n hn).symm q)
    exact congrArg (fun f => f ((divNAddEquiv n hn).symm q)) (AddMonoidAlgebra.coeff_add a b))
  map_mul' a b := AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q => by
    let e := divNAddEquiv n hn
    have hcoeff : ∀ x : RingR F, ∀ r : ℚ,
        (AddMonoidAlgebra.coeffEquiv.symm (x.coeff.equivMapDomain e.toEquiv)).coeff r =
          x.coeff (e.symm r) := fun _ _ => rfl
    change (a * b).coeff (e.symm q) =
      ((AddMonoidAlgebra.coeffEquiv.symm (a.coeff.equivMapDomain e.toEquiv)) *
        (AddMonoidAlgebra.coeffEquiv.symm (b.coeff.equivMapDomain e.toEquiv))).coeff q
    rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    have hsupp : ∀ x : RingR F,
        (AddMonoidAlgebra.coeffEquiv.symm (x.coeff.equivMapDomain e.toEquiv)).coeff.support =
          x.coeff.support.map e.toEquiv.toEmbedding := fun x => by
      ext j
      simp only [Finsupp.mem_support_iff, hcoeff, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨e.symm j, h, e.apply_symm_apply j⟩
      · rintro ⟨i, hi, rfl⟩; simpa [e] using hi
    rw [Finsupp.sum, Finsupp.sum, hsupp a, Finset.sum_map]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finsupp.sum, Finsupp.sum, hsupp b, Finset.sum_map]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    simp only [Equiv.coe_toEmbedding]
    have hm₁ : e.toEquiv m₁ = e m₁ := rfl
    have hm₂ : e.toEquiv m₂ = e m₂ := rfl
    rw [hm₁, hm₂, hcoeff a (e m₁), hcoeff b (e m₂), e.symm_apply_apply m₁, e.symm_apply_apply m₂]
    have hiff : m₁ + m₂ = e.symm q ↔ e m₁ + e m₂ = q := by
      rw [← map_add e]; exact ⟨fun h => by rw [h, e.apply_symm_apply], fun h => by rw [← h, e.symm_apply_apply]⟩
    by_cases h : m₁ + m₂ = e.symm q
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))])

private lemma thetaR_coeff {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (a : RingR F) (q : ℚ) :
    (thetaR F n hn a).coeff q = a.coeff ((n : ℚ) * q) := rfl

private lemma thetaR_single {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (q : ℚ) (e : FieldE F) :
    thetaR F n hn (AddMonoidAlgebra.single q e) = AddMonoidAlgebra.single (q / (n : ℚ)) e := by
  apply AddMonoidAlgebra.coeff_injective; ext j
  rw [thetaR_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  have hiff : (n : ℚ) * j = q ↔ j = q / (n : ℚ) := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · intro h; rw [← h, mul_div_cancel_left₀ _ hn0]
    · intro h; rw [h, mul_div_cancel₀ _ hn0]
  by_cases hj : j = q / (n : ℚ)
  · rw [hiff.mpr hj, Finsupp.single_eq_same, hj, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (fun h => hj (hiff.mp h)), Finsupp.single_eq_of_ne hj]

/-- Exponent-scaling automorphism `θ_n : FieldK F ≃+* FieldK F` (`t^q ↦ t^{q/n}`, fixing `FieldE F`). -/
private noncomputable def thetaK (F : Type) [Field F] (n : ℕ) (hn : 0 < n) :
    FieldK F ≃+* FieldK F :=
  IsFractionRing.ringEquivOfRingEquiv (thetaR F n hn)

private lemma thetaK_algebraMap_R {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (a : RingR F) :
    thetaK F n hn (algebraMap (RingR F) (FieldK F) a) =
      algebraMap (RingR F) (FieldK F) (thetaR F n hn a) := by
  unfold thetaK IsFractionRing.ringEquivOfRingEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq _ a

private lemma thetaK_tPow {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (q : ℚ) :
    thetaK F n hn (tPowK F q) = tPowK F (q / (n : ℚ)) := by
  dsimp only [tPowK]; rw [thetaK_algebraMap_R, thetaR_single]

private lemma thetaK_algebraMap_E {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (e : FieldE F) :
    thetaK F n hn (algebraMap (FieldE F) (FieldK F) e) = algebraMap (FieldE F) (FieldK F) e := by
  rw [IsScalarTower.algebraMap_apply (FieldE F) (RingR F) (FieldK F)]
  change thetaK F n hn (algebraMap (RingR F) (FieldK F) (AddMonoidAlgebra.single (0 : ℚ) e)) =
    algebraMap (RingR F) (FieldK F) (AddMonoidAlgebra.single (0 : ℚ) e)
  rw [thetaK_algebraMap_R, thetaR_single, zero_div]

private lemma thetaK_algebraMap_F {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (a : F) :
    thetaK F n hn (algebraMap F (FieldK F) a) = algebraMap F (FieldK F) a := by
  rw [IsScalarTower.algebraMap_apply F (FieldE F) (FieldK F), thetaK_algebraMap_E]

private lemma thetaK_varU {F : Type} [Field F] (n : ℕ) (hn : 0 < n) (u : Option ℕ) :
    thetaK F n hn (varUK F u) = varUK F u :=
  thetaK_algebraMap_E n hn _

/-- Lightweight Laurent valuation & symmetry context for Theorem 4.1 Step 1 (zoom-in). -/
private structure LaurentCtx (F : Type) [Field F] [Infinite F] where
  D : ℝ
  hD : 0 < D
  ν : FieldK F → WithTop ℚ
  σ_K : Equiv.Perm (Option ℕ) → (FieldK F ≃+* FieldK F)
  ν_zero : ν 0 = ⊤
  ν_eq_top : ∀ x, ν x = ⊤ ↔ x = 0
  ν_R : ∀ a : RingR F, ν (algebraMap (RingR F) (FieldK F) a) = a.coeff.support.min
  ν_mul : ∀ x y, ν (x * y) = ν x + ν y
  ν_add : ∀ x y, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPowK F q) = ↑q
  ν_E : ∀ e : FieldE F, e ≠ 0 → ν (algebraMap (FieldE F) (FieldK F) e) = 0
  ν_varU : ∀ u : Option ℕ, ν (varUK F u) = 0
  σ_F : ∀ π (a : F), σ_K π (algebraMap F (FieldK F) a) = algebraMap F (FieldK F) a
  σ_tPow : ∀ π (q : ℚ), σ_K π (tPowK F q) = tPowK F q
  σ_varU : ∀ π (u : Option ℕ), σ_K π (varUK F u) = varUK F (π u)
  σ_ν : ∀ π x, ν (σ_K π x) = ν x
  σ_one : σ_K 1 = RingEquiv.refl (FieldK F)
  σ_mul : ∀ π₁ π₂ x, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)
  σ_fin_supp : ∀ x : FieldK F, ∃ S : Finset (Option ℕ),
    ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F]
variable (L : LaurentCtx F)

private noncomputable def V : VField (FieldK F) where
  ν := L.ν
  tPow := tPowK F
  ν_zero := L.ν_zero
  ν_eq_top_iff := L.ν_eq_top
  ν_mul := L.ν_mul
  ν_add := L.ν_add
  ν_neg := L.ν_neg
  ν_tPow := L.ν_tPow

private noncomputable def uVar (_L : LaurentCtx F) (n : ℕ) : FieldK F := varUK F (some n)
private def liftPerm (π : Equiv.Perm ℕ) : Equiv.Perm (Option ℕ) := Equiv.optionCongr π

private lemma liftPerm_none (π : Equiv.Perm ℕ) : liftPerm π none = none := rfl
private lemma liftPerm_some (π : Equiv.Perm ℕ) (n : ℕ) : liftPerm π (some n) = some (π n) := rfl

private lemma uVar_mem_O (n : ℕ) : L.uVar n ∈ L.V.O := by
  change (0 : WithTop ℚ) ≤ L.ν (varUK F (some n)); rw [L.ν_varU]

private lemma σ_K_comm_thetaK (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Option ℕ)) (x : FieldK F) :
    L.σ_K π (thetaK F n hn x) = thetaK F n hn (L.σ_K π x) := by
  have heq : (L.σ_K π).toRingHom.comp (thetaK F n hn).toRingHom =
      (thetaK F n hn).toRingHom.comp (L.σ_K π).toRingHom := by
    apply ringHom_FieldK_ext
    · intro a; change L.σ_K π (thetaK F n hn _) = thetaK F n hn (L.σ_K π _)
      rw [thetaK_algebraMap_F, L.σ_F, thetaK_algebraMap_F]
    · intro u; change L.σ_K π (thetaK F n hn _) = thetaK F n hn (L.σ_K π _)
      rw [thetaK_varU, L.σ_varU, thetaK_varU]
    · intro q; change L.σ_K π (thetaK F n hn _) = thetaK F n hn (L.σ_K π _)
      rw [thetaK_tPow, L.σ_tPow, L.σ_tPow, thetaK_tPow]
  exact RingHom.congr_fun heq x

private lemma ν_thetaK (n : ℕ) (hn : 0 < n) (x : FieldK F) (q : ℚ) (hx : L.ν x = ↑q) :
    L.ν (thetaK F n hn x) = ↑(q / (n : ℚ)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hR_val : ∀ a : RingR F, ∀ q₀ : ℚ, L.ν (algebraMap (RingR F) (FieldK F) a) = ↑q₀ →
      L.ν (algebraMap (RingR F) (FieldK F) (thetaR F n hn a)) = ↑(q₀ / (n : ℚ)) := by
    intro a q₀ ha
    rw [L.ν_R] at ha ⊢
    have hmem : q₀ ∈ a.coeff.support := Finset.mem_of_min ha
    have hle : ∀ j ∈ a.coeff.support, q₀ ≤ j := fun j hj => Finset.min_le_of_eq hj ha
    have hsupp : (thetaR F n hn a).coeff.support = a.coeff.support.image (fun j => j / (n : ℚ)) := by
      ext j; simp only [Finsupp.mem_support_iff, thetaR_coeff, Finset.mem_image]
      constructor
      · intro h; exact ⟨(n : ℚ) * j, h, mul_div_cancel_left₀ j (ne_of_gt hn_pos)⟩
      · rintro ⟨i, hi, rfl⟩; rwa [mul_div_cancel₀ i (ne_of_gt hn_pos)]
    rw [hsupp]
    apply le_antisymm
    · exact Finset.min_le (Finset.mem_image.mpr ⟨q₀, hmem, rfl⟩)
    · rw [Finset.le_min_iff]
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right (hle i hi) (le_of_lt hn_pos))
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (RingR F) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbx : algebraMap (RingR F) (FieldK F) b * x = algebraMap (RingR F) (FieldK F) a := by
    rw [← hdiv, mul_div_cancel₀ _ (fun h => hb0 ((IsFractionRing.injective (RingR F) (FieldK F)) (h.trans (map_zero _).symm)))]
  have hb_ne : algebraMap (RingR F) (FieldK F) b ≠ 0 :=
    fun h => hb0 ((IsFractionRing.injective (RingR F) (FieldK F)) (h.trans (map_zero _).symm))
  have hx_ne : x ≠ 0 := fun h => by rw [h, L.ν_zero] at hx; exact WithTop.top_ne_coe hx
  have ha_ne : algebraMap (RingR F) (FieldK F) a ≠ 0 := by rw [← hbx]; exact mul_ne_zero hb_ne hx_ne
  obtain ⟨qb, hqb⟩ := L.V.ν_eq_coe_of_ne_zero hb_ne
  obtain ⟨qa, hqa⟩ := L.V.ν_eq_coe_of_ne_zero ha_ne
  change L.ν _ = ↑qb at hqb; change L.ν _ = ↑qa at hqa
  have hsum : qb + q = qa := by
    have h1 := congrArg L.ν hbx
    rw [L.ν_mul, hqb, hx, hqa, ← WithTop.coe_add] at h1
    exact WithTop.coe_inj.mp h1
  have hbx' : algebraMap (RingR F) (FieldK F) (thetaR F n hn b) * thetaK F n hn x =
      algebraMap (RingR F) (FieldK F) (thetaR F n hn a) := by
    have h1 := congrArg (thetaK F n hn) hbx
    rwa [map_mul, thetaK_algebraMap_R, thetaK_algebraMap_R] at h1
  have h1 := congrArg L.ν hbx'
  rw [L.ν_mul, hR_val b qb hqb, hR_val a qa hqa] at h1
  have htx_ne : thetaK F n hn x ≠ 0 := (map_ne_zero (thetaK F n hn)).mpr hx_ne
  obtain ⟨q', hq'⟩ := L.V.ν_eq_coe_of_ne_zero htx_ne
  change L.ν _ = ↑q' at hq'
  rw [hq', ← WithTop.coe_add] at h1
  have hq'_eq : q' = q / (n : ℚ) := by
    have h2 := WithTop.coe_inj.mp h1
    have h3 : qa / (n : ℚ) = qb / (n : ℚ) + q / (n : ℚ) := by rw [← hsum, add_div]
    linarith
  rw [hq', hq'_eq]

/-- Subfield `K_0 = Frac(F(U_0)[t^ℚ]) ⊂ K` of elements not depending on `s = none`. -/
private def K0 : Set (FieldK F) :=
  { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → L.σ_K π x = x }

private def O0 : Set (FieldK F) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) ≤ L.ν x }
private def J : Set (FieldK F) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) < L.ν x }

private lemma K0_zero : (0 : FieldK F) ∈ L.K0 := ⟨∅, fun π _ => map_zero (L.σ_K π)⟩
private lemma K0_one : (1 : FieldK F) ∈ L.K0 := ⟨∅, fun π _ => map_one (L.σ_K π)⟩
private lemma K0_algebraMap_F (a : F) : algebraMap F (FieldK F) a ∈ L.K0 := ⟨∅, fun π _ => L.σ_F π a⟩
private lemma K0_tPow (q : ℚ) : tPowK F q ∈ L.K0 := ⟨∅, fun π _ => L.σ_tPow π q⟩
private lemma K0_uVar (n : ℕ) : L.uVar n ∈ L.K0 :=
  ⟨{n}, fun π hπ => by dsimp only [uVar]; rw [L.σ_varU, hπ n (Finset.mem_singleton_self n)]⟩

private lemma K0_add {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x + y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_add, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_neg {x : FieldK F} (hx : x ∈ L.K0) : -x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_neg, hSx π hπ]⟩

private lemma K0_sub {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x - y ∈ L.K0 := by
  rw [sub_eq_add_neg]; exact L.K0_add hx (L.K0_neg hy)

private lemma K0_mul {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x * y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_mul, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_inv {x : FieldK F} (hx : x ∈ L.K0) : x⁻¹ ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_inv₀, hSx π hπ]⟩

private lemma K0_perm (τ : Equiv.Perm ℕ) {x : FieldK F} (hx : x ∈ L.K0) :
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

private lemma K0_theta (n : ℕ) (hn : 0 < n) {x : FieldK F} (hx : x ∈ L.K0) :
    thetaK F n hn x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx
  exact ⟨Sx, fun π hπ => by rw [L.σ_K_comm_thetaK, hSx π hπ]⟩

private lemma J_zero : (0 : FieldK F) ∈ L.J := ⟨L.K0_zero, by rw [L.ν_zero]; exact WithTop.coe_lt_top 0⟩

private lemma J_add {x y : FieldK F} (hx : x ∈ L.J) (hy : y ∈ L.J) : x + y ∈ L.J :=
  ⟨L.K0_add hx.1 hy.1, lt_of_lt_of_le (lt_min hx.2 hy.2) (L.ν_add x y)⟩

private lemma J_neg {x : FieldK F} (hx : x ∈ L.J) : -x ∈ L.J :=
  ⟨L.K0_neg hx.1, by rw [L.ν_neg]; exact hx.2⟩

private lemma J_sub {x y : FieldK F} (hx : x ∈ L.J) (hy : y ∈ L.J) : x - y ∈ L.J := by
  rw [sub_eq_add_neg]; exact L.J_add hx (L.J_neg hy)

private lemma J_mul_O0 {x y : FieldK F} (hx : x ∈ L.J) (hy : y ∈ L.O0) : x * y ∈ L.J := by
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

private lemma J_perm (τ : Equiv.Perm ℕ) {x : FieldK F} (hx : x ∈ L.J) :
    L.σ_K (liftPerm τ) x ∈ L.J :=
  ⟨L.K0_perm τ hx.1, by rw [L.σ_ν]; exact hx.2⟩

private lemma J_theta (n : ℕ) (hn : 0 < n) {x : FieldK F} (hx : x ∈ L.J) :
    thetaK F n hn x ∈ L.J := by
  refine ⟨L.K0_theta n hn hx.1, ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, L.ν_zero]; exact WithTop.coe_lt_top 0
  · obtain ⟨qx, hqx⟩ := L.V.ν_eq_coe_of_ne_zero hx0
    rw [L.ν_thetaK n hn x qx hqx]
    have h1 : (0 : ℚ) < qx := WithTop.coe_lt_coe.mp (hqx ▸ hx.2)
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    exact WithTop.coe_lt_coe.mpr (div_pos h1 hn_pos)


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

private abbrev JSub : Type := { z : FieldK F // z ∈ L.J }
private noncomputable def z0 : L.JSub := ⟨0, L.J_zero⟩


end LaurentCtx

/-! ## Section 4: Theorem 4.1 Step 1 (Ultrametric tree zoom-in) -/

/-! ### Section 4A: Spectral-space utilities -/

private lemma edgeObj_t_ne_zero {F : Type} [Field F] {r : ℕ} (a b : Fin r) {q : ℕ} (hq : 0 < q) :
    (edgeObj F r a b q).t ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := (edgeObj_iso_coordTensor (F := F) a b q).2
  rw [h0, map_zero] at hg
  exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) a b hq) hg.symm

/-- Every `SpectralSpace F` is a `SquaredMidpointSpace` via `spectral_space_squared_midpoint`. -/
@[instance_reducible]
private noncomputable def spectralSpace_squaredMidpoint {F : Type} [Field F]
    (hBusProp : BusPropType F) (X : SpectralSpace F) : SquaredMidpointSpace X.carrier where
  complete := X.complete
  seg := X.seg
  seg_dist_left := X.seg_dist_left
  seg_dist_right := X.seg_dist_right
  squared_midpoint := spectral_space_squared_midpoint F X (hBusProp.2.2.2.1 X)

/-- `Price.scale` on `r ≥ 2` sites is bounded by the star sum `∑ i, P.dist 0 i`. -/
private lemma price_scale_le_sum_dist {F : Type} [Field F] {r : ℕ} (hr : 1 < r)
    (P : Price F r hr) :
    P.scale ≤ ∑ i : Fin r, P.dist ⟨0, by omega⟩ i := by
  let i0 : Fin r := ⟨0, by omega⟩
  let Dk (k : ℕ) : CoordObj F r :=
    { dims := fun s => if s.1 < k then 2 else 1
      entry := fun idx => if ∀ s : Fin r, s.1 < k → (idx s).1 = (idx i0).1 then 1 else 0 }
  have hDk_ne : ∀ k : ℕ, (Dk k).NeZero := fun k => by
    refine ⟨fun s => ⟨0, by dsimp only [Dk]; split_ifs <;> omega⟩, ?_⟩
    dsimp only [Dk]; simp
  have hD1_le : P.eval (coordTensor F (Dk 1).dims (Dk 1).entry) ≤ 0 := by
    have hOR : CoordObj.ORestrict (K := F) Set.univ (Dk 1) CoordObj.one := by
      let M : ∀ s : Fin r, Fin ((Dk 1).dims s) → Fin ((CoordObj.one (K := F) (d := r)).dims s) → F :=
        fun _ _ _ => 1
      refine ⟨M, fun _ _ _ => trivial, fun idx₁ => ?_⟩
      dsimp only [Dk, CoordObj.one]
      have hcond : ∀ s : Fin r, s.1 < 1 → (idx₁ s).1 = (idx₁ i0).1 := fun s hs => by
        have hs0 : s = i0 := Fin.ext (by dsimp only [i0]; omega)
        rw [hs0]
      rw [if_pos hcond, Finset.sum_eq_single (fun _ : Fin r => (0 : Fin 1))]
      · simp [M]
      · intro idx₂ _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx₂ s))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR := (coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
    have h1 := (price_basics.1 F hr P).2.2.1 _ _ hR ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne 1))
    have h2 : P.eval (coordTensor F (CoordObj.one (K := F) (d := r)).dims (CoordObj.one (K := F) (d := r)).entry) = 0 := by
      have hd1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F r 1)
          (coordTensor F (CoordObj.one (K := F) (d := r)).dims (CoordObj.one (K := F) (d := r)).entry) := by
        have hEq : MME.TensorObj.diagObj F r 1 = coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
          dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
          congr 1; symm
          rw [Finset.sum_eq_single (fun _ : Fin r => (0 : Fin 1))]
          · simp
          · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
      rw [← price_eval_congr_iso P hd1, (price_basics.1 F hr P).2.2.2.2.2.1 1 Nat.one_pos]
      simp
    linarith
  have hstep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k < r),
      P.eval (coordTensor F (Dk (k + 1)).dims (Dk (k + 1)).entry) ≤
        P.eval (coordTensor F (Dk k).dims (Dk k).entry) + P.dist i0 ⟨k, hkr⟩ * Real.log 2 := by
    intro k hk1 hkr
    let ik : Fin r := ⟨k, hkr⟩
    have hne : i0 ≠ ik := fun h => by have := congrArg Fin.val h; dsimp only [i0, ik] at this; omega
    let Ek : CoordObj F r := CoordObj.edge i0 ik 2
    have hEk_dims : ∀ s : Fin r, Ek.dims s = if s = i0 ∨ s = ik then 2 else 1 := fun s => by
      dsimp only [Ek]; unfold CoordObj.edge; rw [if_neg hne]
    have hEk_entry : ∀ idx, Ek.entry idx = if (idx i0).1 = (idx ik).1 then 1 else 0 := by
      have hEk_eq : Ek = ({ dims := fun s => if s = i0 ∨ s = ik then 2 else 1
                            entry := fun idx => if (idx i0).1 = (idx ik).1 then 1 else 0 } : CoordObj F r) := by
        dsimp only [Ek, CoordObj.edge]; rw [if_neg hne]
      have haux : ∀ (C : CoordObj F r),
          C = ({ dims := fun s => if s = i0 ∨ s = ik then 2 else 1
                 entry := fun idx => if (idx i0).1 = (idx ik).1 then 1 else 0 } : CoordObj F r) →
          ∀ idx, C.entry idx = if (idx i0).1 = (idx ik).1 then 1 else 0 := by
        rintro C rfl idx; rfl
      exact haux Ek hEk_eq
    have hOR : CoordObj.ORestrict (K := F) Set.univ (Dk (k + 1)) (CoordObj.kron (Dk k) Ek) := by
      let hmap : ∀ (s : Fin r) (a : Fin ((Dk (k + 1)).dims s)),
          Fin ((Dk k).dims s) × Fin (Ek.dims s) := fun s a =>
        let av : ℕ := a.1
        have hav : av < if s.1 < k + 1 then 2 else 1 := a.2
        if hs0 : s = i0 then
          have hlt1 : s.1 < k + 1 := by rw [hs0]; dsimp only [i0]; omega
          have hlt0 : s.1 < k := by rw [hs0]; dsimp only [i0]; omega
          have ha2 : av < 2 := by rwa [if_pos hlt1] at hav
          (⟨av, by dsimp only [Dk]; rw [if_pos hlt0]; exact ha2⟩,
           ⟨av, by rw [hEk_dims, if_pos (Or.inl hs0)]; exact ha2⟩)
        else if hsk : s = ik then
          have hlt1 : s.1 < k + 1 := by rw [hsk]; dsimp only [ik]; omega
          have hnot0 : ¬ s.1 < k := by rw [hsk]; dsimp only [ik]; omega
          have ha2 : av < 2 := by rwa [if_pos hlt1] at hav
          (⟨0, by dsimp only [Dk]; rw [if_neg hnot0]; omega⟩,
           ⟨av, by rw [hEk_dims, if_pos (Or.inr hsk)]; exact ha2⟩)
        else
          (⟨av, by have hne' : s.1 ≠ k := fun h => hsk (Fin.ext h)
                   dsimp only [Dk]
                   by_cases hlt : s.1 < k
                   · rw [if_pos hlt]; rwa [if_pos (by omega : s.1 < k + 1)] at hav
                   · rw [if_neg hlt]; rwa [if_neg (by omega : ¬ s.1 < k + 1)] at hav⟩,
           ⟨0, by rw [hEk_dims, if_neg (by push Not; exact ⟨hs0, hsk⟩)]; omega⟩)
      let M : ∀ s : Fin r, Fin ((Dk (k + 1)).dims s) → Fin ((CoordObj.kron (Dk k) Ek).dims s) → F :=
        fun s a b => if b = finProdFinEquiv (hmap s a) then 1 else 0
      refine ⟨M, fun _ _ _ => trivial, fun idx₁ => ?_⟩
      let idx₂_0 : ∀ s : Fin r, Fin ((CoordObj.kron (Dk k) Ek).dims s) :=
        fun s => finProdFinEquiv (hmap s (idx₁ s))
      rw [Finset.sum_eq_single idx₂_0]
      · rw [Finset.prod_eq_one (fun s _ => by dsimp only [M, idx₂_0]; rw [if_pos rfl]), mul_one]
        dsimp only [CoordObj.kron, CoordObj.kronCoord, idx₂_0]
        simp only [Equiv.symm_apply_apply]
        have he1 : (Dk k).entry (fun s => (hmap s (idx₁ s)).1) =
            if ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1 then 1 else 0 := by
          dsimp only [Dk]
          have hval : ∀ s : Fin r, s.1 < k → ((hmap s (idx₁ s)).1).1 = (idx₁ s).1 := fun s hs => by
            dsimp only [hmap]; split_ifs with h1 h2
            · rfl
            · exfalso; rw [h2] at hs; dsimp only [ik] at hs; omega
            · rfl
          have hval0 : ((hmap i0 (idx₁ i0)).1).1 = (idx₁ i0).1 := by
            dsimp only [hmap]; rw [dif_pos rfl]
          have hiff : (∀ s : Fin r, s.1 < k → ((hmap s (idx₁ s)).1).1 = ((hmap i0 (idx₁ i0)).1).1) ↔
              (∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1) := by
            constructor <;> intro h s hs
            · rw [← hval s hs, ← hval0]; exact h s hs
            · rw [hval s hs, hval0]; exact h s hs
          by_cases hc : ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        have he2 : Ek.entry (fun s => (hmap s (idx₁ s)).2) =
            if (idx₁ i0).1 = (idx₁ ik).1 then 1 else 0 := by
          rw [hEk_entry]
          have h0 : ((hmap i0 (idx₁ i0)).2).1 = (idx₁ i0).1 := by dsimp only [hmap]; rw [dif_pos rfl]
          have hk' : ((hmap ik (idx₁ ik)).2).1 = (idx₁ ik).1 := by
            dsimp only [hmap]; rw [dif_neg hne.symm, dif_pos rfl]
          rw [h0, hk']
        rw [he1, he2]
        dsimp only [Dk]
        by_cases hfull : ∀ s : Fin r, s.1 < k + 1 → (idx₁ s).1 = (idx₁ i0).1
        · rw [if_pos hfull, if_pos (fun s hs => hfull s (by omega)),
            if_pos (hfull ik (by dsimp only [ik]; omega)).symm, mul_one]
        · rw [if_neg hfull]
          by_cases hc1 : ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1
          · have hneq : (idx₁ i0).1 ≠ (idx₁ ik).1 := fun heq => hfull fun s hs => by
              by_cases hsk : s.1 < k
              · exact hc1 s hsk
              · have hsik : s = ik := Fin.ext (by dsimp only [ik]; omega)
                rw [hsik, heq]
            rw [if_pos hc1, if_neg hneq, mul_zero]
          · rw [if_neg hc1, zero_mul]
      · intro idx₂ _ hne₂
        have hex : ∃ s : Fin r, idx₂ s ≠ idx₂_0 s := by
          by_contra hall; push Not at hall; exact hne₂ (funext hall)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by dsimp only [M]; exact if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : MME.TensorObj.Restrict (coordTensor F (Dk (k + 1)).dims (Dk (k + 1)).entry)
        (coordTensor F (CoordObj.kron (Dk k) Ek).dims (CoordObj.kron (Dk k) Ek).entry) :=
      (coordTensor_restrict_iff (Dk (k + 1)).entry (CoordObj.kron (Dk k) Ek).entry).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
    have hR' := MME.TensorObj.Restrict.trans hR (ValuedPrice.coordTensor_kron_iso (Dk k).entry Ek.entry).2
    have h1 := (price_basics.1 F hr P).2.2.1 _ _ hR' ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne (k + 1)))
    have hEk_ne : (coordTensor F Ek.dims Ek.entry).t ≠ 0 :=
      (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) i0 ik (by omega : 0 < 2))
    rw [(price_basics.1 F hr P).2.2.2.1 _ _ ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne k)) hEk_ne] at h1
    have hEk_eval : P.eval (coordTensor F Ek.dims Ek.entry) = P.dist i0 ik * Real.log 2 := by
      dsimp only [Ek]
      rw [← price_eval_congr_iso P (edgeObj_iso_coordTensor (F := F) i0 ik 2)]
      exact (price_basics.2.2.1 F hr P).2.2.2.2.2 i0 ik 2 (by omega)
    linarith
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ r →
      P.eval (coordTensor F (Dk k).dims (Dk k).entry) ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), P.dist i0 i) * Real.log 2 := by
    intro k hk1 hkr
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst hk0
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < 1) = {i0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]
          omega
        rw [hfilt, Finset.sum_singleton, (price_basics.2.2.1 F hr P).1 i0, zero_mul]
        exact hD1_le
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have h1 := hstep k hk1' (by omega)
        have h2 := ihk hk1' (by omega)
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.1 < k) := by simp
        rw [hfilt, Finset.sum_insert hnot, add_mul]
        linarith
  have hDr_eq : MME.TensorObj.diagObj F r 2 = coordTensor F (Dk r).dims (Dk r).entry := by
    have hdims : (Dk r).dims = fun _ => 2 := funext fun s => by dsimp only [Dk]; exact if_pos s.2
    -- Use `hdims` to align `dims` cleanly
    have hEq : coordTensor F (Dk r).dims (Dk r).entry =
        coordTensor F (fun _ => 2) (fun idx => if ∀ s : Fin r, idx s = idx i0 then 1 else 0) := by
      have haux : ∀ (n : Fin r → ℕ) (hn : n = fun _ => 2) (e : (∀ s, Fin (n s)) → F),
          (∀ idx, e idx = if ∀ s : Fin r, (idx s).1 = (idx i0).1 then 1 else 0) →
          coordTensor F n e = coordTensor F (fun _ => 2) (fun idx => if ∀ s : Fin r, idx s = idx i0 then 1 else 0) := by
        rintro n rfl e he
        dsimp only [coordTensor, mkFinObj]; congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [he idx]; congr 1
        have hiff : (∀ s : Fin r, (idx s).1 = (idx i0).1) ↔ (∀ s : Fin r, idx s = idx i0) :=
          ⟨fun h s => Fin.ext (h s), fun h s => congrArg Fin.val (h s)⟩
        by_cases hc : ∀ s : Fin r, idx s = idx i0
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      exact haux (Dk r).dims hdims (Dk r).entry (fun idx => by
        dsimp only [Dk]
        have hiff : (∀ s : Fin r, s.1 < r → (idx s).1 = (idx i0).1) ↔ (∀ s : Fin r, (idx s).1 = (idx i0).1) :=
          ⟨fun h s => h s s.2, fun h s _ => h s⟩
        by_cases hc : ∀ s : Fin r, (idx s).1 = (idx i0).1
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc])
    rw [hEq]
    dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]; congr 1
    let emb : Fin 2 → (∀ _ : Fin r, Fin 2) := fun k _ => k
    have hemb_inj : Function.Injective emb := fun a b h => congrFun h i0
    have hsum : (∑ idx : ∀ _ : Fin r, Fin 2,
        (if ∀ s : Fin r, idx s = idx i0 then (1 : F) else 0) •
          tprod F (s := finSpace F (fun _ => 2)) (fun s => Pi.single (idx s) (1 : F))) =
      ∑ k : Fin 2, tprod F (s := finSpace F (fun _ => 2)) (fun _ => Pi.single k (1 : F)) := by
      rw [← Finset.sum_filter_of_ne (p := fun idx => ∀ s : Fin r, idx s = idx i0)]
      · have hfilt : Finset.univ.filter (fun idx : ∀ _ : Fin r, Fin 2 => ∀ s : Fin r, idx s = idx i0) =
            Finset.univ.image emb := by
          ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨idx i0, funext fun s => (h s).symm⟩
          · rintro ⟨k, rfl⟩ s; rfl
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos (fun _ => rfl), one_smul]
      · intro idx _ hne; by_contra h; exact hne (by simp [h])
    exact hsum.symm
  have hbound := hind r (by omega) (le_refl r)
  have hfilt_univ : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by
    ext i; simp
  rw [hfilt_univ, ← hDr_eq, (price_basics.1 F hr P).2.2.2.2.2.1 2 (by omega)] at hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at hbound
  exact le_of_mul_le_mul_right hbound hlog2

/-- Lipschitz continuity of `(X.price hr p).eval T` in `p : Fin r → X.carrier`. -/
private lemma price_lipschitz_spectralSpace {F : Type} [Field F] (X : SpectralSpace F)
    {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ p q : Fin r → X.carrier,
      |(X.price hr p).eval T - (X.price hr q).eval T| ≤ C_T * ∑ i : Fin r, dist (p i) (q i) := by
  obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
  have hcT : (⟨nT, cT⟩ : CoordObj F r).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
    intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
  let T_c : CoordObj F r := ⟨nT, cT⟩
  have hnT_pos : ∀ i : Fin r, 0 < nT i := fun i => by obtain ⟨idx, _⟩ := hcT; exact Fin.pos (idx i)
  have hone_dir : ∀ p q : Fin r → X.carrier,
      (X.price hr p).eval T ≤ (X.price hr q).eval T + ∑ i : Fin r, dist (p i) (q i) * Real.log (nT i : ℝ) := by
    intro p q
    let pq : Fin (r + r) → X.carrier := Fin.append p q
    let P : Price F (r + r) (by omega) := X.price (by omega) pq
    let emb (k : ℕ) : Fin r → Fin (r + r) := fun i => if i.1 < k then Fin.natAdd r i else Fin.castAdd r i
    have hemb_inj : ∀ k : ℕ, Function.Injective (emb k) := fun k a b hab => by
      dsimp only [emb] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
      · exfalso; have := congrArg Fin.val hab; simp at this; omega
      · exfalso; have := congrArg Fin.val hab; simp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; exact this)
    have hstep : ∀ (k : ℕ) (hk : k < r),
        P.eval (coordTensor F (CoordObj.relabel (emb k) T_c).dims (CoordObj.relabel (emb k) T_c).entry) ≤
          P.eval (coordTensor F (CoordObj.relabel (emb (k + 1)) T_c).dims (CoordObj.relabel (emb (k + 1)) T_c).entry) +
            dist (p ⟨k, hk⟩) (q ⟨k, hk⟩) * Real.log (nT ⟨k, hk⟩ : ℝ) := by
      intro k hk
      let i0 : Fin r := ⟨k, hk⟩
      let a : Fin (r + r) := Fin.castAdd r i0
      let b : Fin (r + r) := Fin.natAdd r i0
      have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
      have hswap : (Equiv.swap a b : Fin (r + r) → Fin (r + r)) ∘ emb (k + 1) = emb k := funext fun i => by
        dsimp only [Function.comp_apply, emb]
        by_cases hi : i = i0
        · subst hi; rw [if_pos (by dsimp only [i0]; omega), if_neg (by dsimp only [i0]; omega)]
          exact Equiv.swap_apply_right a b
        · have hne1 : i.1 ≠ k := fun h => hi (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          by_cases hlt : i.1 < k
          · rw [if_pos (hiff.mpr hlt), if_pos hlt]
            have h1 : Fin.natAdd r i ≠ a := fun h => by have := congrArg Fin.val h; simp [a] at this; omega
            have h2 : Fin.natAdd r i ≠ b := fun h => hne1 (by have := congrArg Fin.val h; simp [b, i0] at this; omega)
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · rw [if_neg (fun h => hlt (hiff.mp h)), if_neg hlt]
            have h1 : Fin.castAdd r i ≠ a := fun h => hne1 (by have := congrArg Fin.val h; simp [a, i0] at this; exact this)
            have h2 : Fin.castAdd r i ≠ b := fun h => by have := congrArg Fin.val h; simp [b] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hdim_a : (CoordObj.relabel (emb (k + 1)) T_c).dims a = 1 := by
        change ∏ s : { s : Fin r // emb (k + 1) s = a }, nT s.1 = 1
        have hemp : IsEmpty { s : Fin r // emb (k + 1) s = a } := ⟨fun ⟨s, hs⟩ => by
          dsimp only [emb] at hs; split_ifs at hs with hlt
          · have := congrArg Fin.val hs; simp [a] at this; omega
          · have := congrArg Fin.val hs; simp [a, i0] at this; omega⟩
        exact Fintype.prod_empty _
      have hdim_b : (CoordObj.relabel (emb (k + 1)) T_c).dims b = nT i0 := by
        change ∏ s : { s : Fin r // emb (k + 1) s = b }, nT s.1 = nT i0
        have hb_eq : emb (k + 1) i0 = b := by dsimp only [emb, b]; rw [if_pos (by dsimp only [i0]; omega)]
        rw [Finset.prod_eq_single ⟨i0, hb_eq⟩]
        · intro s _ hne; exfalso; apply hne
          exact Subtype.ext (hemb_inj (k + 1) (s.2.trans hb_eq.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcomp := CoordObj.oIso_relabel_comp (K := F) (O := Set.univ) trivial trivial (emb (k + 1)) (Equiv.swap a b) T_c
      rw [hswap] at hcomp
      have hmove := CoordObj.oRestrict_move_one_leg (K := F) (O := Set.univ) trivial trivial hab
        (CoordObj.relabel (emb (k + 1)) T_c) hdim_a
      have hOR := CoordObj.oRestrict_trans (K := F) (O := Set.univ) trivial (fun _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial) hcomp.2 hmove
      have hR := (coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
      have hR' := MME.TensorObj.Restrict.trans hR (ValuedPrice.coordTensor_kron_iso _ _).2
      have h1 := (price_basics.1 F (by omega) P).2.2.1 _ _ hR'
        ((coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (emb k) hcT))
      have hne_rel : (coordTensor F (CoordObj.relabel (emb (k + 1)) T_c).dims
          (CoordObj.relabel (emb (k + 1)) T_c).entry).t ≠ 0 :=
        (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (emb (k + 1)) hcT)
      have hne_ed : (coordTensor F (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).dims
          (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).entry).t ≠ 0 :=
        (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any a b (by rw [hdim_b]; exact hnT_pos i0))
      rw [(price_basics.1 F (by omega) P).2.2.2.1 _ _ hne_rel hne_ed] at h1
      have hed_val : P.eval (coordTensor F (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).dims
            (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).entry) =
          dist (p i0) (q i0) * Real.log (nT i0 : ℝ) := by
        rw [← price_eval_congr_iso P (edgeObj_iso_coordTensor (F := F) a b _),
          (price_basics.2.2.1 F (by omega) P).2.2.2.2.2 a b _ (by rw [hdim_b]; exact hnT_pos i0),
          hdim_b]
        have hdist : P.dist a b = dist (p i0) (q i0) := by
          dsimp only [P]; rw [X.price_edge]
          dsimp only [pq, a, b]
          rw [Fin.append_left, Fin.append_right]
        rw [hdist]
      linarith
    have hind : ∀ k : ℕ, k ≤ r →
        P.eval (coordTensor F (CoordObj.relabel (emb 0) T_c).dims (CoordObj.relabel (emb 0) T_c).entry) ≤
          P.eval (coordTensor F (CoordObj.relabel (emb k) T_c).dims (CoordObj.relabel (emb k) T_c).entry) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), dist (p i) (q i) * Real.log (nT i : ℝ) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        have h1 := ihk (by omega)
        have h2 := hstep k (by omega)
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.1 < k) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        linarith
    have h0_eq : P.eval (coordTensor F (CoordObj.relabel (emb 0) T_c).dims (CoordObj.relabel (emb 0) T_c).entry) =
        (X.price hr p).eval T := by
      have he0 : emb 0 = Fin.castAdd r := funext fun i => by dsimp only [emb]; rw [if_neg (Nat.not_lt_zero _)]
      have hp0 : pq ∘ Fin.castAdd r = p := funext fun i => by simp [pq, Fin.append_left]
      rw [he0]
      have hiso : MME.TensorObj.Isomorphic (coordTensor F (CoordObj.relabel (Fin.castAdd r) T_c).dims
            (CoordObj.relabel (Fin.castAdd r) T_c).entry) (relabelObj F (Fin.castAdd r) T) :=
        ⟨MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ T_c).2 (LaurentCtx.relabelObj_map_restrict _ hT_iso.2),
         MME.TensorObj.Restrict.trans (LaurentCtx.relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ T_c).1⟩
      rw [price_eval_congr_iso P hiso, ← X.price_relabel hr (by omega) (Fin.castAdd r) pq T hT, hp0]
    have hr_eq : P.eval (coordTensor F (CoordObj.relabel (emb r) T_c).dims (CoordObj.relabel (emb r) T_c).entry) =
        (X.price hr q).eval T := by
      have her : emb r = Fin.natAdd r := funext fun i => by dsimp only [emb]; rw [if_pos i.2]
      have hpr : pq ∘ Fin.natAdd r = q := funext fun i => by dsimp only [Function.comp_apply, pq]; exact Fin.append_right p q i
      rw [her]
      have hiso : MME.TensorObj.Isomorphic (coordTensor F (CoordObj.relabel (Fin.natAdd r) T_c).dims
            (CoordObj.relabel (Fin.natAdd r) T_c).entry) (relabelObj F (Fin.natAdd r) T) :=
        ⟨MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ T_c).2 (LaurentCtx.relabelObj_map_restrict _ hT_iso.2),
         MME.TensorObj.Restrict.trans (LaurentCtx.relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ T_c).1⟩
      rw [price_eval_congr_iso P hiso, ← X.price_relabel hr (by omega) (Fin.natAdd r) pq T hT, hpr]
    have hfinal := hind r (le_refl r)
    have hfilt_u : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by ext i; simp
    rw [h0_eq, hr_eq, hfilt_u] at hfinal
    exact hfinal
  let C_T : ℝ := ∑ i : Fin r, Real.log (nT i : ℝ)
  have hlog_nn : ∀ i : Fin r, 0 ≤ Real.log (nT i : ℝ) := fun i =>
    Real.log_nonneg (by exact_mod_cast hnT_pos i)
  have hC_nn : 0 ≤ C_T := Finset.sum_nonneg fun i _ => hlog_nn i
  refine ⟨C_T, hC_nn, fun p q => ?_⟩
  have hsum_le : ∀ p' q' : Fin r → X.carrier,
      ∑ i : Fin r, dist (p' i) (q' i) * Real.log (nT i : ℝ) ≤ C_T * ∑ i : Fin r, dist (p' i) (q' i) := fun p' q' => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : Real.log (nT i : ℝ) ≤ C_T := Finset.single_le_sum (fun j _ => hlog_nn j) (Finset.mem_univ i)
    rw [mul_comm C_T]
    exact mul_le_mul_of_nonneg_left hle dist_nonneg
  have h1 := hone_dir p q
  have h2 := hone_dir q p
  have hdist_symm : (∑ i : Fin r, dist (q i) (p i)) = ∑ i : Fin r, dist (p i) (q i) :=
    Finset.sum_congr rfl fun i _ => dist_comm _ _
  have h1' : (X.price hr p).eval T ≤ (X.price hr q).eval T + C_T * ∑ i : Fin r, dist (p i) (q i) := by
    linarith [hsum_le p q]
  have h2' : (X.price hr q).eval T ≤ (X.price hr p).eval T + C_T * ∑ i : Fin r, dist (p i) (q i) := by
    have := hsum_le q p; rw [hdist_symm] at this; linarith
  rw [abs_le]; constructor <;> linarith

/-- Segment-point persistence (Proposition 3.2(1)) formulated directly in a `SpectralSpace F`. -/
private lemma seg_persist_spectral {F : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    {d k : ℕ} (hd : 1 < d) (w : Fin k → ℝ) (hw : ∀ e, 0 ≤ w e)
    (p₀ : Fin d → X.carrier) (p_e : Fin k → Fin d → X.carrier)
    (hbase : ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd p₀).eval T ≤ ∑ e : Fin k, w e * (X.price hd (p_e e)).eval T)
    (a b : Fin d) (y₀ : X.carrier) (y_e : Fin k → X.carrier)
    (hseg₀ : dist (p₀ a) y₀ + dist y₀ (p₀ b) = dist (p₀ a) (p₀ b))
    (hdistL : ∑ e : Fin k, w e * dist (p_e e a) (y_e e) ≤ dist (p₀ a) y₀)
    (hdistR : ∑ e : Fin k, w e * dist (y_e e) (p_e e b) ≤ dist y₀ (p₀ b)) :
    ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
      (X.price (by omega) (Fin.snoc p₀ y₀)).eval T ≤
        ∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval T := by
  have hbase' : ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price (by omega) (Fin.snoc p₀ y₀)).eval (relabelObj F (Fin.castAdd 1) T) ≤
        ∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval (relabelObj F (Fin.castAdd 1) T) := by
    intro T hT
    have hsnoc : ∀ (p : Fin d → X.carrier) (y : X.carrier),
        (Fin.snoc (α := fun _ => X.carrier) p y) ∘ Fin.castAdd 1 = p := fun p y =>
      funext fun i => Fin.snoc_castSucc (α := fun _ => X.carrier) y p i
    rw [← X.price_relabel hd (by omega) (Fin.castAdd 1) (Fin.snoc p₀ y₀) T hT, hsnoc]
    have hR : (∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval (relabelObj F (Fin.castAdd 1) T)) =
        ∑ e : Fin k, w e * (X.price hd (p_e e)).eval T :=
      Finset.sum_congr rfl fun e _ => by
        rw [← X.price_relabel hd (by omega) (Fin.castAdd 1) (Fin.snoc (p_e e) (y_e e)) T hT, hsnoc]
    rw [hR]; exact hbase T hT
  have hcast : ∀ (p : Fin d → X.carrier) (y : X.carrier) (i : Fin d),
      Fin.snoc (α := fun _ => X.carrier) p y (Fin.castAdd 1 i) = p i := fun p y i =>
    Fin.snoc_castSucc (α := fun _ => X.carrier) y p i
  refine hBusProp.2.1 hd w (X.price (by omega) (Fin.snoc p₀ y₀))
    (fun e => X.price (by omega) (Fin.snoc (p_e e) (y_e e))) hw hbase' ⟨a, b, ?_, ?_, ?_⟩
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hseg₀
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hdistL
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hdistR

/-! ### Section 4B: `HullExpr`, `X_hull`, `g_w`, `γ_π`, and transfer of `(eq:star)` -/

/-- Formal segment expressions over a base set `α`. -/
private inductive HullExpr (α : Type) : Type
  | leaf : α → HullExpr α
  | seg : HullExpr α → HullExpr α → (t : ℝ) → 0 ≤ t → t ≤ 1 → HullExpr α

namespace HullExpr

private def size {α : Type} : HullExpr α → ℕ
  | leaf _ => 0
  | seg a b _ _ _ => a.size + b.size + 1

private noncomputable def eval {F α : Type} [Field F] (X : SpectralSpace F) (f : α → X.carrier) :
    HullExpr α → X.carrier
  | leaf a => f a
  | seg a b t _ _ => X.seg (a.eval X f) (b.eval X f) t

private def map {α β : Type} (φ : α → β) : HullExpr α → HullExpr β
  | leaf a => leaf (φ a)
  | seg a b t h0 h1 => seg (a.map φ) (b.map φ) t h0 h1

private lemma eval_map {F α β : Type} [Field F] (X : SpectralSpace F) (f : β → X.carrier) (φ : α → β)
    (e : HullExpr α) : (e.map φ).eval X f = e.eval X (f ∘ φ) := by
  induction e with
  | leaf a => rfl
  | seg a b t h0 h1 iha ihb => dsimp only [map, eval]; rw [iha, ihb]

private def leaves {α : Type} : HullExpr α → List α
  | leaf a => [a]
  | seg a b _ _ _ => a.leaves ++ b.leaves

/-- Recursive segment-distance predicate for transferring weighted price inequalities through `HullExpr`. -/
private def IsSegGood {F α : Type} [Field F] (X : SpectralSpace F) {k : ℕ} (w : Fin k → ℝ)
    (f₀ : α → X.carrier) (f_e : Fin k → α → X.carrier) : HullExpr α → Prop
  | leaf _ => True
  | seg a b _ _ _ =>
      IsSegGood X w f₀ f_e a ∧ IsSegGood X w f₀ f_e b ∧
      ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) ≤ dist (a.eval X f₀) (b.eval X f₀)

/-- Transfer a weighted price inequality from leaves `α` to arbitrary `HullExpr α` tuples satisfying `IsSegGood`. -/
private lemma price_ineq {F α : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    {k : ℕ} (w : Fin k → ℝ) (hw : ∀ e, 0 ≤ w e)
    (f₀ : α → X.carrier) (f_e : Fin k → α → X.carrier)
    (hbase : ∀ {d : ℕ} (hd : 1 < d) (as : Fin d → α) (T : MME.TensorObj F d), T.t ≠ 0 →
      (X.price hd (f₀ ∘ as)).eval T ≤ ∑ e : Fin k, w e * (X.price hd (f_e e ∘ as)).eval T) :
    ∀ (N : ℕ) {r : ℕ} (hr : 1 < r) (es : Fin r → HullExpr α),
      (∑ i : Fin r, (es i).size) ≤ N →
      (∀ i, IsSegGood X w f₀ f_e (es i)) →
      ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        (X.price hr (fun i => (es i).eval X f₀)).eval T ≤
          ∑ e : Fin k, w e * (X.price hr (fun i => (es i).eval X (f_e e))).eval T := by
  intro N
  induction N with
  | zero =>
    intro r hr es hsz _ T hT
    have hleaf : ∀ i : Fin r, ∃ a : α, es i = leaf a := fun i => by
      have hi : (es i).size = 0 := Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)
      cases h : es i with
      | leaf a => exact ⟨a, rfl⟩
      | seg a b t h0 h1 => rw [h] at hi; simp [size] at hi
    choose as has using hleaf
    have h0 : (fun i => (es i).eval X f₀) = f₀ ∘ as := funext fun i => by rw [has i]; rfl
    have he : ∀ e, (fun i => (es i).eval X (f_e e)) = f_e e ∘ as := fun e => funext fun i => by rw [has i]; rfl
    rw [h0]
    simp only [he]
    exact hbase hr as T hT
  | succ N ihN =>
    intro r hr es hsz hgood T hT
    by_cases hall : ∀ i : Fin r, (es i).size = 0
    · exact ihN hr es (by simp [hall]) hgood T hT
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      cases h_eq : es i₀ with
      | leaf a => rw [h_eq] at hi₀; exact absurd rfl hi₀
      | seg a b t h0 h1 =>
        let es' : Fin (r + 1) → HullExpr α :=
          Fin.snoc (Function.update es i₀ a) b
        have hsz' : (∑ j : Fin (r + 1), (es' j).size) ≤ N := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (es' (Fin.last r)).size = b.size := congrArg size (Fin.snoc_last _ _)
          have hhead : (∑ i : Fin r, (es' i.castSucc).size) + (es i₀).size =
              (∑ i : Fin r, (es i).size) + a.size := by
            have h1 : ∀ i : Fin r, (es' i.castSucc).size =
                if i = i₀ then a.size else (es i).size := fun i => by
              dsimp only [es']; rw [Fin.snoc_castSucc]; by_cases hi : i = i₀ <;> simp [hi]
            simp only [h1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i => (es i).size) (Finset.mem_univ i₀), if_pos rfl]
            have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then a.size else (es i).size) =
                ∑ i ∈ Finset.univ.erase i₀, (es i).size :=
              Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
            rw [hrest]; ring
          have hsi₀ : (es i₀).size = a.size + b.size + 1 := by rw [h_eq]; rfl
          omega
        have hgood₀ := hgood i₀
        rw [h_eq] at hgood₀
        have hgood' : ∀ j : Fin (r + 1), IsSegGood X w f₀ f_e (es' j) := fun j => by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [es', Fin.snoc_last]; exact hgood₀.2.1
          · simp only [es', Fin.snoc_castSucc]
            by_cases hi : i = i₀
            · subst hi; simp [hgood₀.1]
            · simp [hi, hgood i]
        have hbase' := ihN (by omega : 1 < r + 1) es' hsz' hgood'
        let p₀ : Fin (r + 1) → X.carrier := fun j => (es' j).eval X f₀
        let p_e : Fin k → Fin (r + 1) → X.carrier := fun e j => (es' j).eval X (f_e e)
        have hpa : p₀ i₀.castSucc = a.eval X f₀ := by simp [p₀, es']
        have hpb : p₀ (Fin.last r) = b.eval X f₀ := congrArg (eval X f₀) (Fin.snoc_last _ _)
        have hpa_e : ∀ e, p_e e i₀.castSucc = a.eval X (f_e e) := fun e => by simp [p_e, es']
        have hpb_e : ∀ e, p_e e (Fin.last r) = b.eval X (f_e e) := fun e => congrArg (eval X (f_e e)) (Fin.snoc_last _ _)
        have hpers := seg_persist_spectral hBusProp X (by omega : 1 < r + 1) w hw p₀ p_e hbase'
          i₀.castSucc (Fin.last r) (X.seg (a.eval X f₀) (b.eval X f₀) t)
          (fun e => X.seg (a.eval X (f_e e)) (b.eval X (f_e e)) t)
          (by rw [hpa, hpb, X.seg_dist_left _ _ t h0 h1, X.seg_dist_right _ _ t h0 h1]; ring)
          (by
            simp only [hpa_e, hpa, X.seg_dist_left _ _ t h0 h1]
            have hmul : (∑ e : Fin k, w e * (t * dist (a.eval X (f_e e)) (b.eval X (f_e e)))) =
                t * ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
            rw [hmul]; exact mul_le_mul_of_nonneg_left hgood₀.2.2 h0)
          (by
            simp only [hpb_e, hpb, X.seg_dist_right _ _ t h0 h1]
            have hmul : (∑ e : Fin k, w e * ((1 - t) * dist (a.eval X (f_e e)) (b.eval X (f_e e)))) =
                (1 - t) * ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
            rw [hmul]; exact mul_le_mul_of_nonneg_left hgood₀.2.2 (by linarith))
        let g : Fin r → Fin (r + 1 + 1) := fun i =>
          if i = i₀ then Fin.last (r + 1) else i.castSucc.castSucc
        have hg₀ : Fin.snoc p₀ (X.seg (a.eval X f₀) (b.eval X f₀) t) ∘ g = fun i => (es i).eval X f₀ :=
          funext fun i => by
            dsimp only [Function.comp_apply, g]
            by_cases hi : i = i₀
            · subst hi; simp [h_eq, eval]
            · rw [if_neg hi]; simp [p₀, es', hi]
        have hge : ∀ e, Fin.snoc (p_e e) (X.seg (a.eval X (f_e e)) (b.eval X (f_e e)) t) ∘ g =
            fun i => (es i).eval X (f_e e) := fun e => funext fun i => by
          dsimp only [Function.comp_apply, g]
          by_cases hi : i = i₀
          · subst hi; simp [h_eq, eval]
          · rw [if_neg hi]; simp [p_e, es', hi]
        have hrel_ne : (relabelObj F g T).t ≠ 0 := by
          obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
          have hcT : (⟨nT, cT⟩ : CoordObj F r).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
            intro h0; apply hT; obtain ⟨φ, hφ⟩ := hT_iso.1; rw [h0, map_zero] at hφ; exact hφ.symm)
          intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero g hcT)
          obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso g ⟨nT, cT⟩).2
            (LaurentCtx.relabelObj_map_restrict g hT_iso.2)
          rw [h0, map_zero] at hψ; exact hψ.symm
        have hfin := hpers (relabelObj F g T) hrel_ne
        rw [← X.price_relabel hr (by omega) g _ T hT, hg₀] at hfin
        have hR : (∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) _)).eval (relabelObj F g T)) =
            ∑ e : Fin k, w e * (X.price hr (fun i => (es i).eval X (f_e e))).eval T :=
          Finset.sum_congr rfl fun e _ => by
            rw [← X.price_relabel hr (by omega) g _ T hT, hge e]
        rwa [hR] at hfin

/-- Equal prices on leaves `α` extend to equal prices on all `HullExpr α` tuples! -/
private lemma price_eq_of_base_eq {F α : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    (f₀ f₁ : α → X.carrier)
    (hbase : ∀ {d : ℕ} (hd : 1 < d) (as : Fin d → α) (T : MME.TensorObj F d), T.t ≠ 0 →
      (X.price hd (f₁ ∘ as)).eval T = (X.price hd (f₀ ∘ as)).eval T) :
    ∀ (N : ℕ) {r : ℕ} (hr : 1 < r) (es : Fin r → HullExpr α),
      (∑ i : Fin r, (es i).size) ≤ N →
      ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        (X.price hr (fun i => (es i).eval X f₁)).eval T =
          (X.price hr (fun i => (es i).eval X f₀)).eval T := by
  intro N; induction N with
  | zero =>
    intro r hr es hsz T hT
    have hleaf : ∀ i : Fin r, ∃ a : α, es i = leaf a := fun i => by
      have hi : (es i).size = 0 := Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)
      cases h : es i with
      | leaf a => exact ⟨a, rfl⟩
      | seg a b t h0 h1 => rw [h] at hi; simp [size] at hi
    choose as has using hleaf
    have h0 : (fun i => (es i).eval X f₀) = f₀ ∘ as := funext fun i => by rw [has i]; rfl
    have h1 : (fun i => (es i).eval X f₁) = f₁ ∘ as := funext fun i => by rw [has i]; rfl
    rw [h0, h1]; exact hbase hr as T hT
  | succ N ihN =>
    intro r hr es hsz T hT
    have hdist_sub : ∀ e₁ e₂ : HullExpr α, e₁.size + e₂.size ≤ N →
        dist (e₁.eval X f₁) (e₂.eval X f₁) = dist (e₁.eval X f₀) (e₂.eval X f₀) := fun e₁ e₂ hle => by
      have heq := ihN (by omega : 1 < 2) ![e₁, e₂] (by simpa [Fin.sum_univ_two] using hle)
        (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
          (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
          X.price_edge, X.price_edge] at heq
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      simpa using mul_right_cancel₀ hlog2 heq
    have hgood10 : ∀ e : HullExpr α, e.size ≤ N + 1 → IsSegGood X ![1] f₀ ![f₁] e := by
      intro e; induction e with
      | leaf _ => intro _; trivial
      | seg a b t h0 h1 iha ihb =>
        intro hs; dsimp only [size] at hs
        refine ⟨iha (by omega), ihb (by omega), ?_⟩
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
        exact le_of_eq (hdist_sub a b (by omega))
    have hgood01 : ∀ e : HullExpr α, e.size ≤ N + 1 → IsSegGood X ![1] f₁ ![f₀] e := by
      intro e; induction e with
      | leaf _ => intro _; trivial
      | seg a b t h0 h1 iha ihb =>
        intro hs; dsimp only [size] at hs
        refine ⟨iha (by omega), ihb (by omega), ?_⟩
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
        exact le_of_eq (hdist_sub a b (by omega)).symm
    have hle1 := price_ineq hBusProp X ![1] (fun i => by fin_cases i; exact zero_le_one) f₁ ![f₀]
      (fun hd as T' hT' => by simp [hbase hd as T' hT']) (N + 1) hr es hsz
      (fun i => hgood01 (es i) (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)) T hT
    have hle2 := price_ineq hBusProp X ![1] (fun i => by fin_cases i; exact zero_le_one) f₀ ![f₁]
      (fun hd as T' hT' => by simp [hbase hd as T' hT']) (N + 1) hr es hsz
      (fun i => hgood10 (es i) (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)) T hT
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hle1 hle2
    exact le_antisymm hle1 hle2

end HullExpr

/-- Packaged pinning space output from Lemma 4.2(2) used in Steps 1–2. -/
private structure PinningSpace {F : Type} [Field F] [Infinite F] (L : LaurentCtx F) where
  X₀ : SpectralSpace F
  x : L.JSub → X₀.carrier
  hshift : ∀ (w : L.JSub) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, L.J_add (zs k).2 w.2⟩)).eval T =
      (X₀.price hr (x ∘ zs)).eval T
  hperm : ∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X₀.price hr (fun k => x ⟨L.σ_K (LaurentCtx.liftPerm π) (zs k).1, L.J_perm π (zs k).2⟩)).eval T =
      (X₀.price hr (x ∘ zs)).eval T
  hstar : ∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
    ∀ (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ),
      (∀ i, a i ∈ L.J ∧ b_dir i ∈ L.J) →
      (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i) →
      0 < r_inf →
      (∀ i, (r_inf : WithTop ℚ) < L.ν (b_dir i)) →
      let evalAt (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J) : ℝ :=
        (X₀.price hr (fun i => x ⟨a i + b_dir i * c, hc i⟩)).eval T
      ∀ (u : ℕ), u ∉ S_var →
        ∀ (hu_J : ∀ i, a i + b_dir i * L.uVar u ∈ L.J)
          (hinf_J : ∀ i, a i + b_dir i * (tPowK F (-r_inf) * L.uVar u) ∈ L.J),
          (∀ c : FieldK F, c ∈ L.O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ L.J,
            evalAt c hc_J ≤ evalAt (L.uVar u) hu_J) ∧
          evalAt (L.uVar u) hu_J ≤ evalAt (tPowK F (-r_inf) * L.uVar u) hinf_J ∧
          (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ),
            (∀ j, c j ∈ L.O0) →
            (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
            (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
            (∀ j, 0 < r_j j) →
            ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPowK F (r_j j) * L.uVar u) ∈ L.J,
              ∑ j : Fin k, (evalAt (L.uVar u) hu_J - evalAt (c j + tPowK F (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                (evalAt (tPowK F (-r_inf) * L.uVar u) hinf_J - evalAt (L.uVar u) hu_J) / (r_inf : ℝ))
  hcont : ∀ ε : ℝ, 0 < ε → ∃ R : ℚ, ∀ z : L.JSub, (R : WithTop ℚ) ≤ L.ν z.1 → dist (x L.z0) (x z) ≤ ε
  hdist_le : ∀ z₁ z₂ : L.JSub, dist (x z₁) (x z₂) ≤ L.D

namespace PinningSpace

variable {F : Type} [Field F] [Infinite F] 
variable {L : LaurentCtx F} (PS : PinningSpace L)

/-- Raw geodesic hull `HullRaw = { e.eval X₀ x | e : HullExpr JSub }` and closed hull `X_hull`. -/
private def HullRaw : Set PS.X₀.carrier := Set.range (HullExpr.eval PS.X₀ PS.x)
private def X_hull : Set PS.X₀.carrier := closure PS.HullRaw

private lemma x_mem_HullRaw (z : L.JSub) : PS.x z ∈ PS.HullRaw := ⟨HullExpr.leaf z, rfl⟩
private lemma x_mem_X_hull (z : L.JSub) : PS.x z ∈ PS.X_hull := subset_closure (PS.x_mem_HullRaw z)
private lemma X_hull_nonempty : PS.X_hull.Nonempty := ⟨PS.x L.z0, PS.x_mem_X_hull L.z0⟩
private lemma X_hull_isClosed : IsClosed PS.X_hull := isClosed_closure

private lemma X_hull_seg_convex (hBusProp : BusPropType F) :
    ∀ u ∈ PS.X_hull, ∀ v ∈ PS.X_hull, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PS.X₀.seg u v t ∈ PS.X_hull := by
  intro u hu v hv t h0 h1
  rw [X_hull, Metric.mem_closure_iff] at hu hv ⊢
  intro ε hε
  obtain ⟨u', ⟨eu, rfl⟩, hdu⟩ := hu (ε / 2) (by linarith)
  obtain ⟨v', ⟨ev, rfl⟩, hdv⟩ := hv (ε / 2) (by linarith)
  refine ⟨PS.X₀.seg (eu.eval PS.X₀ PS.x) (ev.eval PS.X₀ PS.x) t, ⟨HullExpr.seg eu ev t h0 h1, rfl⟩, ?_⟩
  have hbus := hBusProp.2.2.2.1 PS.X₀ u v (eu.eval PS.X₀ PS.x) (ev.eval PS.X₀ PS.x) t h0 h1
  nlinarith

private lemma dist_le_scale_on_X_hull (hBusProp : BusPropType F) :
    ∀ a ∈ PS.X_hull, ∀ b ∈ PS.X_hull, dist a b ≤ L.D := by
  have hraw : ∀ e₁ e₂ : HullExpr L.JSub, dist (e₁.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) ≤ L.D := by
    intro e₁; induction e₁ with
    | leaf z₁ =>
      intro e₂; induction e₂ with
      | leaf z₂ => exact PS.hdist_le z₁ z₂
      | seg a b t h0 h1 iha ihb =>
        dsimp only [HullExpr.eval] at iha ihb ⊢
        have hbus := hBusProp.2.2.2.1 PS.X₀ (PS.x z₁) (PS.x z₁) (a.eval PS.X₀ PS.x) (b.eval PS.X₀ PS.x) t h0 h1
        have hseg_self : PS.X₀.seg (PS.x z₁) (PS.x z₁) t = PS.x z₁ := by
          have := PS.X₀.seg_dist_left (PS.x z₁) (PS.x z₁) t h0 h1
          rw [dist_self, mul_zero] at this; exact (dist_eq_zero.mp this).symm
        rw [hseg_self] at hbus; nlinarith
    | seg a b t h0 h1 iha ihb =>
      intro e₂; dsimp only [HullExpr.eval]
      have hbus := hBusProp.2.2.2.1 PS.X₀ (a.eval PS.X₀ PS.x) (b.eval PS.X₀ PS.x)
        (e₂.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) t h0 h1
      have hseg_self : PS.X₀.seg (e₂.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) t = e₂.eval PS.X₀ PS.x := by
        have := PS.X₀.seg_dist_left (e₂.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) t h0 h1
        rw [dist_self, mul_zero] at this; exact (dist_eq_zero.mp this).symm
      rw [hseg_self] at hbus; nlinarith [iha e₂, ihb e₂]
  intro a ha b hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [X_hull, Metric.mem_closure_iff] at ha hb
  obtain ⟨a', ⟨ea, rfl⟩, hda⟩ := ha (ε / 2) (by linarith)
  obtain ⟨b', ⟨eb, rfl⟩, hdb⟩ := hb (ε / 2) (by linarith)
  have h1 := dist_triangle a (ea.eval PS.X₀ PS.x) b
  have h2 := dist_triangle (ea.eval PS.X₀ PS.x) (eb.eval PS.X₀ PS.x) b
  rw [dist_comm (eb.eval PS.X₀ PS.x) b] at h2
  linarith [hraw ea eb]

/-- Extend any price-preserving map `φ₀ : JSub → JSub` uniquely to a price-preserving map on `X_hull`. -/
private lemma extend_price_pres (hBusProp : BusPropType F) (φ₀ : L.JSub → L.JSub)
    (hφ₀ : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
      (PS.X₀.price hr (PS.x ∘ φ₀ ∘ zs)).eval T = (PS.X₀.price hr (PS.x ∘ zs)).eval T) :
    ∃ φ : PS.X₀.carrier → PS.X₀.carrier,
      (∀ e : HullExpr L.JSub, φ (e.eval PS.X₀ PS.x) = (e.map φ₀).eval PS.X₀ PS.x) ∧
      (∀ a ∈ PS.X_hull, φ a ∈ PS.X_hull) ∧
      (∀ {r : ℕ} (hr : 1 < r) (ps : Fin r → PS.X₀.carrier), (∀ i, ps i ∈ PS.X_hull) →
        ∀ T : MME.TensorObj F r, T.t ≠ 0 →
          (PS.X₀.price hr (φ ∘ ps)).eval T = (PS.X₀.price hr ps).eval T) ∧
      (∀ a ∈ PS.X_hull, ∀ b ∈ PS.X_hull, dist (φ a) (φ b) = dist a b) := by
  have heval_eq : ∀ {r : ℕ} (hr : 1 < r) (es : Fin r → HullExpr L.JSub) (T : MME.TensorObj F r), T.t ≠ 0 →
      (PS.X₀.price hr (fun i => (es i).eval PS.X₀ (PS.x ∘ φ₀))).eval T =
        (PS.X₀.price hr (fun i => (es i).eval PS.X₀ PS.x)).eval T := fun {r} hr es T hT =>
    HullExpr.price_eq_of_base_eq hBusProp PS.X₀ PS.x (PS.x ∘ φ₀)
      (fun hd zs T' hT' => hφ₀ hd zs T' hT') (∑ i, (es i).size) hr es (le_refl _) T hT
  have hdist_raw : ∀ e₁ e₂ : HullExpr L.JSub,
      dist ((e₁.map φ₀).eval PS.X₀ PS.x) ((e₂.map φ₀).eval PS.X₀ PS.x) =
        dist (e₁.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) := fun e₁ e₂ => by
    simp only [HullExpr.eval_map]
    have h1 := heval_eq (by omega : 1 < 2) ![e₁, e₂] (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
    rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
        (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
        PS.X₀.price_edge, PS.X₀.price_edge] at h1
    simpa using mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) h1
  -- For each `a ∈ X_hull`, pick a sequence `e_n` with `dist (e_n.eval x) a < 1 / (n + 1)` and take the Cauchy limit of `(e_n.map φ₀).eval x`!
  have hex_lim : ∀ a ∈ PS.X_hull, ∃ y ∈ PS.X_hull,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ e : HullExpr L.JSub, dist (e.eval PS.X₀ PS.x) a < δ →
          dist ((e.map φ₀).eval PS.X₀ PS.x) y < ε := by
    intro a ha
    have hseq : ∀ n : ℕ, ∃ e : HullExpr L.JSub, dist (e.eval PS.X₀ PS.x) a < 1 / ((n : ℝ) + 1) := fun n => by
      rw [X_hull, Metric.mem_closure_iff] at ha
      obtain ⟨p, ⟨e, rfl⟩, hdp⟩ := ha (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨e, by rwa [dist_comm]⟩
    choose seq hseq using hseq
    have hcauchy : CauchySeq (fun n => ((seq n).map φ₀).eval PS.X₀ PS.x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [hdist_raw]
      have h1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
        have hlt : 2 / ε < (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hmul := (div_lt_iff₀ hε).mp hlt
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
      have h2 : 1 / ((n : ℝ) + 1) < ε / 2 := by
        have hlt : 2 / ε < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hmul := (div_lt_iff₀ hε).mp hlt
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
      linarith [dist_triangle_right ((seq m).eval PS.X₀ PS.x) ((seq n).eval PS.X₀ PS.x) a, hseq m, hseq n]
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
    have hy_hull : y ∈ PS.X_hull := PS.X_hull_isClosed.mem_of_tendsto hy
      (Filter.Eventually.of_forall fun n => subset_closure ⟨(seq n).map φ₀, rfl⟩)
    refine ⟨y, hy_hull, fun ε hε => ?_⟩
    have hy' : Tendsto (fun n => ((seq n).map φ₀).eval PS.X₀ PS.x) atTop (𝓝 y) := hy
    rw [Metric.tendsto_atTop] at hy'
    obtain ⟨N₁, hN₁⟩ := hy' (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    let N := max N₁ N₂
    refine ⟨ε / 3, by linarith, fun e he => ?_⟩
    have h1 := hN₁ N (le_max_left _ _)
    have h2 : 1 / ((N : ℝ) + 1) < ε / 3 := by
      have hlt : 3 / ε < (N : ℝ) + 1 := by
        have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
        linarith
      have hmul := (div_lt_iff₀ hε).mp hlt
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)
    have h3 : dist ((e.map φ₀).eval PS.X₀ PS.x) (((seq N).map φ₀).eval PS.X₀ PS.x) < 2 * ε / 3 := by
      rw [hdist_raw]
      linarith [dist_triangle_right (e.eval PS.X₀ PS.x) ((seq N).eval PS.X₀ PS.x) a, he, hseq N]
    linarith [dist_triangle ((e.map φ₀).eval PS.X₀ PS.x) (((seq N).map φ₀).eval PS.X₀ PS.x) y]
  let φ : PS.X₀.carrier → PS.X₀.carrier := fun a =>
    if h : a ∈ PS.X_hull then (hex_lim a h).choose else a
  have hφ_spec : ∀ a (ha : a ∈ PS.X_hull), φ a ∈ PS.X_hull ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ e : HullExpr L.JSub, dist (e.eval PS.X₀ PS.x) a < δ →
          dist ((e.map φ₀).eval PS.X₀ PS.x) (φ a) < ε := fun a ha => by
    dsimp only [φ]; rw [dif_pos ha]; exact (hex_lim a ha).choose_spec
  have hφ_raw : ∀ e : HullExpr L.JSub, φ (e.eval PS.X₀ PS.x) = (e.map φ₀).eval PS.X₀ PS.x := fun e => by
    have hmem : e.eval PS.X₀ PS.x ∈ PS.X_hull := subset_closure ⟨e, rfl⟩
    apply dist_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    obtain ⟨δ, hδ, hclose⟩ := (hφ_spec _ hmem).2 ε hε
    have := hclose e (by rw [dist_self]; exact hδ)
    rw [dist_comm]; linarith
  have hφ_price : ∀ {r : ℕ} (hr : 1 < r) (ps : Fin r → PS.X₀.carrier), (∀ i, ps i ∈ PS.X_hull) →
      ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        (PS.X₀.price hr (φ ∘ ps)).eval T = (PS.X₀.price hr ps).eval T := by
    intro r hr ps hps T hT
    obtain ⟨C_T, hC_nn, hLip⟩ := price_lipschitz_spectralSpace PS.X₀ hr T hT
    have hdiff : ∀ ε : ℝ, 0 < ε → |(PS.X₀.price hr (φ ∘ ps)).eval T - (PS.X₀.price hr ps).eval T| ≤ ε := fun ε hε => by
      let η : ℝ := ε / (2 * (C_T + 1) * (r : ℝ))
      have hη : 0 < η := by positivity
      have hex : ∀ i : Fin r, ∃ e : HullExpr L.JSub,
          dist (e.eval PS.X₀ PS.x) (ps i) < η ∧ dist ((e.map φ₀).eval PS.X₀ PS.x) (φ (ps i)) < η := fun i => by
        obtain ⟨δ, hδ, hcl⟩ := (hφ_spec (ps i) (hps i)).2 η hη
        have hmem := hps i; rw [X_hull, Metric.mem_closure_iff] at hmem
        obtain ⟨p, ⟨e, rfl⟩, hdp⟩ := hmem (min δ η) (lt_min hδ hη)
        rw [dist_comm] at hdp
        exact ⟨e, lt_of_lt_of_le hdp (min_le_right _ _), hcl e (lt_of_lt_of_le hdp (min_le_left _ _))⟩
      choose es hes using hex
      have heq_e := heval_eq hr es T hT
      simp only [← HullExpr.eval_map] at heq_e
      have hL1 := hLip (φ ∘ ps) (fun i => ((es i).map φ₀).eval PS.X₀ PS.x)
      have hL2 := hLip (fun i => (es i).eval PS.X₀ PS.x) ps
      have hS1 : ∑ i : Fin r, dist (φ (ps i)) (((es i).map φ₀).eval PS.X₀ PS.x) ≤ (r : ℝ) * η := by
        calc _ ≤ ∑ _i : Fin r, η := Finset.sum_le_sum fun i _ => by rw [dist_comm]; exact le_of_lt (hes i).2
          _ = (r : ℝ) * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hS2 : ∑ i : Fin r, dist ((es i).eval PS.X₀ PS.x) (ps i) ≤ (r : ℝ) * η := by
        calc _ ≤ ∑ _i : Fin r, η := Finset.sum_le_sum fun i _ => le_of_lt (hes i).1
          _ = (r : ℝ) * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hC_mul : C_T * ((r : ℝ) * η) ≤ ε / 2 := by
        have h1 : C_T * ((r : ℝ) * η) ≤ (C_T + 1) * ((r : ℝ) * η) := by nlinarith
        have h2 : (C_T + 1) * ((r : ℝ) * η) = ε / 2 := by
          dsimp only [η]; have hr0 : (r : ℝ) ≠ 0 := by positivity
          field_simp [ne_of_gt (by linarith : 0 < C_T + 1), hr0]
        linarith
      have htri : |(PS.X₀.price hr (φ ∘ ps)).eval T - (PS.X₀.price hr ps).eval T| ≤
          |(PS.X₀.price hr (φ ∘ ps)).eval T - (PS.X₀.price hr (fun i => ((es i).map φ₀).eval PS.X₀ PS.x)).eval T| +
          |(PS.X₀.price hr (fun i => (es i).eval PS.X₀ PS.x)).eval T - (PS.X₀.price hr ps).eval T| := by
        rw [← heq_e]; exact abs_sub_le _ _ _
      have hA : |(PS.X₀.price hr (φ ∘ ps)).eval T - (PS.X₀.price hr (fun i => ((es i).map φ₀).eval PS.X₀ PS.x)).eval T| ≤
          C_T * ((r : ℝ) * η) := le_trans hL1 (mul_le_mul_of_nonneg_left hS1 hC_nn)
      have hB : |(PS.X₀.price hr (fun i => (es i).eval PS.X₀ PS.x)).eval T - (PS.X₀.price hr ps).eval T| ≤
          C_T * ((r : ℝ) * η) := le_trans hL2 (mul_le_mul_of_nonneg_left hS2 hC_nn)
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [hdiff ε hε]) (abs_nonneg _)))
  have hφ_dist : ∀ a ∈ PS.X_hull, ∀ b ∈ PS.X_hull, dist (φ a) (φ b) = dist a b := fun a ha b hb => by
    have h1 := hφ_price (by omega : 1 < 2) ![a, b] (fun i => by fin_cases i <;> assumption)
      (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
    rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
        (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
        PS.X₀.price_edge, PS.X₀.price_edge] at h1
    simpa using mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) h1
  exact ⟨φ, hφ_raw, fun a ha => (hφ_spec a ha).1, hφ_price, hφ_dist⟩

/-- Translations `g_w` on `X_hull` (`w ∈ J`). -/
private noncomputable def g (hBusProp : BusPropType F) (w : L.JSub) : PS.X₀.carrier → PS.X₀.carrier :=
  (PS.extend_price_pres hBusProp (fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩)
    (fun hr zs T hT => PS.hshift w hr zs T hT)).choose

/-- Variable permutations `γ_π` on `X_hull` (`π ∈ Sym(ℕ)`). -/
private noncomputable def γ (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) : PS.X₀.carrier → PS.X₀.carrier :=
  (PS.extend_price_pres hBusProp (fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩)
    (fun hr zs T hT => PS.hperm π hr zs T hT)).choose

private lemma g_raw (hBusProp : BusPropType F) (w : L.JSub) (e : HullExpr L.JSub) :
    PS.g hBusProp w (e.eval PS.X₀ PS.x) = (e.map fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩).eval PS.X₀ PS.x :=
  (PS.extend_price_pres hBusProp (fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩)
    (fun hr zs T hT => PS.hshift w hr zs T hT)).choose_spec.1 e

private lemma g_mem (hBusProp : BusPropType F) (w : L.JSub) {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) :
    PS.g hBusProp w a ∈ PS.X_hull :=
  (PS.extend_price_pres hBusProp (fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩)
    (fun hr zs T hT => PS.hshift w hr zs T hT)).choose_spec.2.1 a ha

private lemma g_price (hBusProp : BusPropType F) (w : L.JSub) {r : ℕ} (hr : 1 < r)
    (ps : Fin r → PS.X₀.carrier) (hps : ∀ i, ps i ∈ PS.X_hull) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (PS.X₀.price hr (PS.g hBusProp w ∘ ps)).eval T = (PS.X₀.price hr ps).eval T :=
  (PS.extend_price_pres hBusProp (fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩)
    (fun hr zs T hT => PS.hshift w hr zs T hT)).choose_spec.2.2.1 hr ps hps T hT

private lemma g_dist (hBusProp : BusPropType F) (w : L.JSub) {a b : PS.X₀.carrier}
    (ha : a ∈ PS.X_hull) (hb : b ∈ PS.X_hull) :
    dist (PS.g hBusProp w a) (PS.g hBusProp w b) = dist a b :=
  (PS.extend_price_pres hBusProp (fun z => ⟨z.1 + w.1, L.J_add z.2 w.2⟩)
    (fun hr zs T hT => PS.hshift w hr zs T hT)).choose_spec.2.2.2 a ha b hb

private lemma γ_raw (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) (e : HullExpr L.JSub) :
    PS.γ hBusProp π (e.eval PS.X₀ PS.x) =
      (e.map fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩).eval PS.X₀ PS.x :=
  (PS.extend_price_pres hBusProp (fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩)
    (fun hr zs T hT => PS.hperm π hr zs T hT)).choose_spec.1 e

private lemma γ_mem (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) :
    PS.γ hBusProp π a ∈ PS.X_hull :=
  (PS.extend_price_pres hBusProp (fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩)
    (fun hr zs T hT => PS.hperm π hr zs T hT)).choose_spec.2.1 a ha

private lemma γ_price (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
    (ps : Fin r → PS.X₀.carrier) (hps : ∀ i, ps i ∈ PS.X_hull) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (PS.X₀.price hr (PS.γ hBusProp π ∘ ps)).eval T = (PS.X₀.price hr ps).eval T :=
  (PS.extend_price_pres hBusProp (fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩)
    (fun hr zs T hT => PS.hperm π hr zs T hT)).choose_spec.2.2.1 hr ps hps T hT

private lemma γ_dist (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) {a b : PS.X₀.carrier}
    (ha : a ∈ PS.X_hull) (hb : b ∈ PS.X_hull) :
    dist (PS.γ hBusProp π a) (PS.γ hBusProp π b) = dist a b :=
  (PS.extend_price_pres hBusProp (fun z => ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.J_perm π z.2⟩)
    (fun hr zs T hT => PS.hperm π hr zs T hT)).choose_spec.2.2.2 a ha b hb

private lemma hull_isometry_eq_of_raw_eq (f₁ f₂ : PS.X₀.carrier → PS.X₀.carrier)
    (hf₁ : ∀ a ∈ PS.X_hull, ∀ b ∈ PS.X_hull, dist (f₁ a) (f₁ b) = dist a b)
    (hf₂ : ∀ a ∈ PS.X_hull, ∀ b ∈ PS.X_hull, dist (f₂ a) (f₂ b) = dist a b)
    (hraw : ∀ e : HullExpr L.JSub, f₁ (e.eval PS.X₀ PS.x) = f₂ (e.eval PS.X₀ PS.x))
    {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) : f₁ a = f₂ a := by
  apply dist_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  have ha' := ha
  rw [X_hull, Metric.mem_closure_iff] at ha'
  obtain ⟨p, ⟨e, rfl⟩, hdp⟩ := ha' (ε / 2) (by linarith)
  have hp : e.eval PS.X₀ PS.x ∈ PS.X_hull := subset_closure ⟨e, rfl⟩
  have h1 : dist (f₁ a) (f₁ (e.eval PS.X₀ PS.x)) = dist a (e.eval PS.X₀ PS.x) := hf₁ a ha _ hp
  have h2 : dist (f₂ (e.eval PS.X₀ PS.x)) (f₂ a) = dist (e.eval PS.X₀ PS.x) a := hf₂ _ hp a ha
  rw [hraw e] at h1
  linarith [dist_triangle (f₁ a) (f₂ (e.eval PS.X₀ PS.x)) (f₂ a), dist_comm a (e.eval PS.X₀ PS.x)]

private lemma g_zero (hBusProp : BusPropType F) {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) :
    PS.g hBusProp L.z0 a = a := by
  refine PS.hull_isometry_eq_of_raw_eq (PS.g hBusProp L.z0) id
    (fun _ h₁ _ h₂ => PS.g_dist hBusProp L.z0 h₁ h₂) (fun _ _ _ _ => rfl) (fun e => ?_) ha
  rw [PS.g_raw hBusProp L.z0 e, HullExpr.eval_map]
  have heq : (PS.x ∘ fun z : L.JSub => (⟨z.1 + L.z0.1, L.J_add z.2 L.z0.2⟩ : L.JSub)) = PS.x :=
    funext fun z => by dsimp only [Function.comp_apply]; congr 1; exact Subtype.ext (add_zero z.1)
  rw [heq]; rfl

private lemma g_add (hBusProp : BusPropType F) (w₁ w₂ : L.JSub) {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) :
    PS.g hBusProp w₁ (PS.g hBusProp w₂ a) = PS.g hBusProp ⟨w₁.1 + w₂.1, L.J_add w₁.2 w₂.2⟩ a := by
  refine PS.hull_isometry_eq_of_raw_eq (PS.g hBusProp w₁ ∘ PS.g hBusProp w₂)
    (PS.g hBusProp ⟨w₁.1 + w₂.1, L.J_add w₁.2 w₂.2⟩)
    (fun x hx y hy => by dsimp only [Function.comp_apply]; rw [PS.g_dist hBusProp w₁ (PS.g_mem hBusProp w₂ hx) (PS.g_mem hBusProp w₂ hy), PS.g_dist hBusProp w₂ hx hy])
    (fun x hx y hy => PS.g_dist hBusProp _ hx hy) (fun e => ?_) ha
  dsimp only [Function.comp_apply]
  rw [PS.g_raw hBusProp w₂ e, PS.g_raw hBusProp w₁ _, PS.g_raw hBusProp _ e,
    HullExpr.eval_map, HullExpr.eval_map, HullExpr.eval_map]
  congr 1; funext z; dsimp only [Function.comp_apply]; congr 1; exact Subtype.ext (by ring)

private lemma γ_g_comm (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) (w : L.JSub)
    {a : PS.X₀.carrier} (ha : a ∈ PS.X_hull) :
    PS.γ hBusProp π (PS.g hBusProp w a) =
      PS.g hBusProp ⟨L.σ_K (LaurentCtx.liftPerm π) w.1, L.J_perm π w.2⟩ (PS.γ hBusProp π a) := by
  refine PS.hull_isometry_eq_of_raw_eq (PS.γ hBusProp π ∘ PS.g hBusProp w)
    (PS.g hBusProp ⟨L.σ_K (LaurentCtx.liftPerm π) w.1, L.J_perm π w.2⟩ ∘ PS.γ hBusProp π)
    (fun x hx y hy => by dsimp only [Function.comp_apply]; rw [PS.γ_dist hBusProp π (PS.g_mem hBusProp w hx) (PS.g_mem hBusProp w hy), PS.g_dist hBusProp w hx hy])
    (fun x hx y hy => by dsimp only [Function.comp_apply]; rw [PS.g_dist hBusProp _ (PS.γ_mem hBusProp π hx) (PS.γ_mem hBusProp π hy), PS.γ_dist hBusProp π hx hy])
    (fun e => ?_) ha
  dsimp only [Function.comp_apply]
  rw [PS.g_raw hBusProp w e, PS.γ_raw hBusProp π _, PS.γ_raw hBusProp π e, PS.g_raw hBusProp _ _,
    HullExpr.eval_map, HullExpr.eval_map, HullExpr.eval_map, HullExpr.eval_map]
  congr 1; funext z; dsimp only [Function.comp_apply]; congr 1; exact Subtype.ext (map_add _ _ _)

private lemma g_seg (hBusProp : BusPropType F) (w : L.JSub) {a b : PS.X₀.carrier}
    (ha : a ∈ PS.X_hull) (hb : b ∈ PS.X_hull) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    PS.g hBusProp w (PS.X₀.seg a b t) = PS.X₀.seg (PS.g hBusProp w a) (PS.g hBusProp w b) t := by
  have hs : PS.X₀.seg a b t ∈ PS.X_hull := PS.X_hull_seg_convex hBusProp a ha b hb t h0 h1
  exact PS.X₀.seg_unique _ _ _ t h0 h1
    (by rw [PS.g_dist hBusProp w ha hs, PS.g_dist hBusProp w ha hb]; exact PS.X₀.seg_dist_left a b t h0 h1)
    (by rw [PS.g_dist hBusProp w hs hb, PS.g_dist hBusProp w ha hb]; exact PS.X₀.seg_dist_right a b t h0 h1)

private lemma γ_seg (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) {a b : PS.X₀.carrier}
    (ha : a ∈ PS.X_hull) (hb : b ∈ PS.X_hull) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    PS.γ hBusProp π (PS.X₀.seg a b t) = PS.X₀.seg (PS.γ hBusProp π a) (PS.γ hBusProp π b) t := by
  have hs : PS.X₀.seg a b t ∈ PS.X_hull := PS.X_hull_seg_convex hBusProp a ha b hb t h0 h1
  exact PS.X₀.seg_unique _ _ _ t h0 h1
    (by rw [PS.γ_dist hBusProp π ha hs, PS.γ_dist hBusProp π ha hb]; exact PS.X₀.seg_dist_left a b t h0 h1)
    (by rw [PS.γ_dist hBusProp π hs hb, PS.γ_dist hBusProp π ha hb]; exact PS.X₀.seg_dist_right a b t h0 h1)

private lemma γ_x_z0 (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) :
    PS.γ hBusProp π (PS.x L.z0) = PS.x L.z0 := by
  have h := PS.γ_raw hBusProp π (HullExpr.leaf L.z0)
  dsimp only [HullExpr.eval, HullExpr.map] at h
  rw [h]; congr 1; exact Subtype.ext (map_zero _)

private lemma g_x (hBusProp : BusPropType F) (w z : L.JSub) :
    PS.g hBusProp w (PS.x z) = PS.x ⟨z.1 + w.1, L.J_add z.2 w.2⟩ :=
  PS.g_raw hBusProp w (HullExpr.leaf z)

/-- Transfer `O_0`-max, outer lower bound, and `(eq:star)` to ANY `γ`-invariant point `A ∈ X_hull`! -/
private lemma star_at_γ_inv (hBusProp : BusPropType F) (A : PS.X₀.carrier)
    (hA_hull : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r) (hT : T.t ≠ 0)
    (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ)
    (hab_J : ∀ i, a i ∈ L.J ∧ b_dir i ∈ L.J)
    (hab_supp : ∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i)
    (hr_inf : 0 < r_inf) (hr_inf_lt : ∀ i, (r_inf : WithTop ℚ) < L.ν (b_dir i))
    (u : ℕ) (hu_not : u ∉ S_var)
    (hu_J : ∀ i, a i + b_dir i * L.uVar u ∈ L.J)
    (hinf_J : ∀ i, a i + b_dir i * (tPowK F (-r_inf) * L.uVar u) ∈ L.J) :
    let evalA (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J) : ℝ :=
      (PS.X₀.price hr (fun i => PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ A)).eval T
    (∀ c : FieldK F, c ∈ L.O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ L.J,
      evalA c hc_J ≤ evalA (L.uVar u) hu_J) ∧
    evalA (L.uVar u) hu_J ≤ evalA (tPowK F (-r_inf) * L.uVar u) hinf_J ∧
    (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ),
      (∀ j, c j ∈ L.O0) →
      (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
      (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
      (∀ j, 0 < r_j j) →
      ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPowK F (r_j j) * L.uVar u) ∈ L.J,
        ∑ j : Fin k, (evalA (L.uVar u) hu_J - evalA (c j + tPowK F (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
          (evalA (tPowK F (-r_inf) * L.uVar u) hinf_J - evalA (L.uVar u) hu_J) / (r_inf : ℝ)) := by
  intro evalA
  obtain ⟨C_T, hC_nn, hLip⟩ := price_lipschitz_spectralSpace PS.X₀ hr T hT
  -- Helper: given any `δ > 0`, find `e : HullExpr JSub` within `δ` of `A` whose leaf support `S_e` avoids `u`!
  have hex_e : ∀ δ : ℝ, 0 < δ → ∃ (e : HullExpr L.JSub) (S_e : Finset ℕ),
      dist (e.eval PS.X₀ PS.x) A < δ ∧ u ∉ S_e ∧
      ∀ z ∈ e.leaves, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_e, π (some n) = some n) → L.σ_K π z.1 = z.1 := by
    intro δ hδ
    have hmem := hA_hull; rw [X_hull, Metric.mem_closure_iff] at hmem
    obtain ⟨p, ⟨e₀, rfl⟩, hdp⟩ := hmem δ hδ
    choose S_z hS_z using fun z : L.JSub => z.2.1
    let S₀ : Finset ℕ := e₀.leaves.toFinset.biUnion S_z
    let v : ℕ := (S₀ ∪ S_var ∪ {u}).sup id + 1
    have hv_not_S0 : v ∉ S₀ := fun h => by
      have hle : v ≤ (S₀ ∪ S_var ∪ {u}).sup id :=
        Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      omega
    have hv_ne_u : v ≠ u := fun h => by
      have hle : u ≤ (S₀ ∪ S_var ∪ {u}).sup id :=
        Finset.le_sup (f := id) (Finset.mem_union_right _ (Finset.mem_singleton_self u))
      omega
    let τ : Equiv.Perm ℕ := Equiv.swap u v
    let e : HullExpr L.JSub := e₀.map (fun z => ⟨L.σ_K (LaurentCtx.liftPerm τ) z.1, L.J_perm τ z.2⟩)
    let S_e : Finset ℕ := S₀.image τ
    refine ⟨e, S_e, ?_, ?_, ?_⟩
    · have h1 : e.eval PS.X₀ PS.x = PS.γ hBusProp τ (e₀.eval PS.X₀ PS.x) := (PS.γ_raw hBusProp τ e₀).symm
      rw [h1, ← hA_γ τ, PS.γ_dist hBusProp τ (subset_closure ⟨e₀, rfl⟩) hA_hull, dist_comm]
      exact hdp
    · intro hu_in
      obtain ⟨m, hm, hτm⟩ := Finset.mem_image.mp hu_in
      have hm_eq : m = v := by
        have := congrArg τ hτm
        simpa [τ] using this
      exact hv_not_S0 (hm_eq ▸ hm)
    · intro z hz π hπ
      have hmem_l : ∀ e₁ : HullExpr L.JSub, ∀ z' ∈ (e₁.map (fun w => (⟨L.σ_K (LaurentCtx.liftPerm τ) w.1, L.J_perm τ w.2⟩ : L.JSub))).leaves,
          ∃ w ∈ e₁.leaves, z'.1 = L.σ_K (LaurentCtx.liftPerm τ) w.1 := by
        intro e₁; induction e₁ with
        | leaf w => intro z' hz'; simp only [HullExpr.map, HullExpr.leaves, List.mem_singleton] at hz'; exact ⟨w, List.mem_singleton_self _, congrArg Subtype.val hz'⟩
        | seg a b _ _ _ iha ihb =>
          intro z' hz'
          dsimp only [HullExpr.map, HullExpr.leaves] at hz'
          rcases List.mem_append.mp hz' with h | h
          · obtain ⟨w, hw, heq⟩ := iha z' h; exact ⟨w, List.mem_append_left _ hw, heq⟩
          · obtain ⟨w, hw, heq⟩ := ihb z' h; exact ⟨w, List.mem_append_right _ hw, heq⟩
      obtain ⟨w, hw, hzw⟩ := hmem_l e₀ z hz
      rw [hzw]
      let ρ : Equiv.Perm (Option ℕ) := (LaurentCtx.liftPerm τ)⁻¹ * π * LaurentCtx.liftPerm τ
      have hρ : ∀ n ∈ S_z w, ρ (some n) = some n := fun n hn => by
        dsimp only [ρ, Equiv.Perm.mul_apply]
        have hn0 : n ∈ S₀ := Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, hn⟩
        rw [LaurentCtx.liftPerm_some, hπ (τ n) (Finset.mem_image_of_mem τ hn0)]
        exact (LaurentCtx.liftPerm τ).symm_apply_apply (some n)
      have hcomp : π * LaurentCtx.liftPerm τ = LaurentCtx.liftPerm τ * ρ := by
        simp only [ρ, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [← L.σ_mul, hcomp, L.σ_mul, hS_z w ρ hρ]
  -- Helper: evaluate `g_w (e.eval x)` as `(e.map (fun z => (i, z))).eval (f_c)` and verify `IsSegGood`!
  have hseg_eval : ∀ (e : HullExpr L.JSub) (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J) (i : Fin r),
      let f_c : Fin r × L.JSub → PS.X₀.carrier := fun ⟨j, z⟩ =>
        PS.x ⟨(a j + b_dir j * c) + z.1, L.J_add (hc j) z.2⟩
      (e.map fun z => (i, z)).eval PS.X₀ f_c = PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ (e.eval PS.X₀ PS.x) := by
    intro e c hc i f_c
    rw [PS.g_raw hBusProp _ e, HullExpr.eval_map, HullExpr.eval_map]
    congr 1; funext z; dsimp only [Function.comp_apply, f_c]; congr 1; exact Subtype.ext (add_comm _ _)
  have hseg_good : ∀ (e : HullExpr L.JSub) {k : ℕ} (w_wt : Fin k → ℝ) (hw_sum : ∑ j, w_wt j = 1)
      (c₀ : FieldK F) (hc₀ : ∀ i, a i + b_dir i * c₀ ∈ L.J)
      (c_e : Fin k → FieldK F) (hc_e : ∀ j i, a i + b_dir i * c_e j ∈ L.J) (i : Fin r),
      HullExpr.IsSegGood PS.X₀ w_wt
        (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * c₀) + z.1, L.J_add (hc₀ j) z.2⟩)
        (fun m ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * c_e m) + z.1, L.J_add (hc_e m j) z.2⟩)
        (e.map fun z => (i, z)) := by
    intro e k w_wt hw_sum c₀ hc₀ c_e hc_e i
    induction e with
    | leaf z => trivial
    | seg e₁ e₂ t h0 h1 ih₁ ih₂ =>
      refine ⟨ih₁, ih₂, ?_⟩
      simp only [hseg_eval e₁ c₀ hc₀ i, hseg_eval e₂ c₀ hc₀ i,
        hseg_eval e₁ (c_e _) (hc_e _) i, hseg_eval e₂ (c_e _) (hc_e _) i,
        PS.g_dist hBusProp _ (subset_closure ⟨e₁, rfl⟩) (subset_closure ⟨e₂, rfl⟩)]
      rw [← Finset.sum_mul, hw_sum, one_mul]
  -- Helper: transfer any affine-line inequality from `PS.hstar` on `Fin r × L.JSub` leaves!
  have hbase_star : ∀ (e : HullExpr L.JSub) (S_e : Finset ℕ), u ∉ S_e →
      (∀ z ∈ e.leaves, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_e, π (some n) = some n) → L.σ_K π z.1 = z.1) →
      let e_r : Fin r → HullExpr (Fin r × L.JSub) := fun i => e.map fun z => (i, z)
      let f_at (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J) : Fin r × L.JSub → PS.X₀.carrier :=
        fun ⟨i, z⟩ => PS.x ⟨(a i + b_dir i * c) + z.1, L.J_add (hc i) z.2⟩
      (∀ c : FieldK F, c ∈ L.O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ L.J,
        (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at c hc_J))).eval T ≤
          (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (L.uVar u) hu_J))).eval T) ∧
      (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (L.uVar u) hu_J))).eval T ≤
        (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (tPowK F (-r_inf) * L.uVar u) hinf_J))).eval T ∧
      (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ),
        (∀ j, c j ∈ L.O0) →
        (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
        (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
        (∀ j, 0 < r_j j) →
        ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPowK F (r_j j) * L.uVar u) ∈ L.J,
          ∑ j : Fin k, ((PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (L.uVar u) hu_J))).eval T -
              (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (c j + tPowK F (r_j j) * L.uVar u) (hc_j j)))).eval T) / (r_j j : ℝ) ≤
            ((PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (tPowK F (-r_inf) * L.uVar u) hinf_J))).eval T -
              (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (L.uVar u) hu_J))).eval T) / (r_inf : ℝ)) := by
    intro e S_e hu_Se he_supp e_r f_at
    -- Restrict the leaf type to `α_e := Fin r × { z : L.JSub // z ∈ e.leaves }` so every leaf is supported in `S_var ∪ S_e`!
    let α_e := Fin r × { z : L.JSub // z ∈ e.leaves }
    let lift_e (e₁ : HullExpr L.JSub) (hsub : ∀ z ∈ e₁.leaves, z ∈ e.leaves) (i : Fin r) : HullExpr α_e :=
      HullExpr.rec (motive := fun e' => (∀ z ∈ e'.leaves, z ∈ e.leaves) → HullExpr α_e)
        (fun z hz => HullExpr.leaf (i, ⟨z, hz z (List.mem_singleton_self z)⟩))
        (fun a b t h0 h1 iha ihb hab =>
          HullExpr.seg (iha fun z hz => hab z (List.mem_append_left _ hz))
            (ihb fun z hz => hab z (List.mem_append_right _ hz)) t h0 h1)
        e₁ hsub
    have hlift_eval : ∀ (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J) (i : Fin r)
        (e₁ : HullExpr L.JSub) (hsub : ∀ z ∈ e₁.leaves, z ∈ e.leaves),
        (lift_e e₁ hsub i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c hc (j, z.1)) =
          (e₁.map fun z => (i, z)).eval PS.X₀ (f_at c hc) := by
      intro c hc i e₁; induction e₁ with
      | leaf z => intro _; rfl
      | seg e₁ e₂ t h0 h1 ih₁ ih₂ =>
        intro hsub; dsimp only [lift_e, HullExpr.eval, HullExpr.map]
        rw [ih₁ _, ih₂ _]
    have hlift_good : ∀ {k : ℕ} (w_wt : Fin k → ℝ) (hw_sum : ∑ j, w_wt j = 1)
        (c₀ : FieldK F) (hc₀ : ∀ i, a i + b_dir i * c₀ ∈ L.J)
        (c_e : Fin k → FieldK F) (hc_e : ∀ j i, a i + b_dir i * c_e j ∈ L.J) (i : Fin r)
        (e₁ : HullExpr L.JSub) (hsub : ∀ z ∈ e₁.leaves, z ∈ e.leaves),
        HullExpr.IsSegGood PS.X₀ w_wt (fun ⟨j, z⟩ => f_at c₀ hc₀ (j, z.1))
          (fun m ⟨j, z⟩ => f_at (c_e m) (hc_e m) (j, z.1)) (lift_e e₁ hsub i) := by
      intro k w_wt hw_sum c₀ hc₀ c_e hc_e i e₁; induction e₁ with
      | leaf z => intro _; trivial
      | seg e₁ e₂ t h0 h1 ih₁ ih₂ =>
        intro hsub; refine ⟨ih₁ _, ih₂ _, ?_⟩
        have hd_at : ∀ (c : FieldK F) (hc : ∀ j, a j + b_dir j * c ∈ L.J),
            dist ((lift_e e₁ (fun z hz => hsub z (List.mem_append_left _ hz)) i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c hc (j, z.1)))
                 ((lift_e e₂ (fun z hz => hsub z (List.mem_append_right _ hz)) i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c hc (j, z.1))) =
              dist (e₁.eval PS.X₀ PS.x) (e₂.eval PS.X₀ PS.x) := fun c hc => by
          rw [hlift_eval c hc i e₁ _, hlift_eval c hc i e₂ _, hseg_eval e₁ c hc i, hseg_eval e₂ c hc i]
          exact PS.g_dist hBusProp _ (subset_closure ⟨e₁, rfl⟩) (subset_closure ⟨e₂, rfl⟩)
        change (∑ m : Fin k, w_wt m * dist ((lift_e e₁ _ i).eval PS.X₀ (fun ⟨j, z⟩ => f_at (c_e m) (hc_e m) (j, z.1)))
            ((lift_e e₂ _ i).eval PS.X₀ (fun ⟨j, z⟩ => f_at (c_e m) (hc_e m) (j, z.1)))) ≤
          dist ((lift_e e₁ _ i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c₀ hc₀ (j, z.1)))
            ((lift_e e₂ _ i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c₀ hc₀ (j, z.1)))
        rw [hd_at c₀ hc₀, Finset.sum_congr rfl fun m _ => by rw [hd_at (c_e m) (hc_e m)]]
        rw [← Finset.sum_mul, hw_sum, one_mul]
    let S_all : Finset ℕ := S_var ∪ S_e
    have hu_all : u ∉ S_all := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2; exact hu_not h1; exact hu_Se h2
    have hstar_leaf : ∀ {m : ℕ} (hm : 1 < m) (as : Fin m → α_e) (T' : MME.TensorObj F m), T'.t ≠ 0 →
        let a' : Fin m → FieldK F := fun q => a (as q).1 + (as q).2.1.1
        let b' : Fin m → FieldK F := fun q => b_dir (as q).1
        have ha'b' : ∀ q, a' q ∈ L.J ∧ b' q ∈ L.J := fun q =>
          ⟨L.J_add (hab_J (as q).1).1 (as q).2.1.2, (hab_J (as q).1).2⟩
        have hsupp' : ∀ q, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_all, π (some n) = some n) →
            L.σ_K π (a' q) = a' q ∧ L.σ_K π (b' q) = b' q := fun q π hπ => by
          have h1 := hab_supp (as q).1 π fun n hn => hπ n (Finset.mem_union_left _ hn)
          have h2 := he_supp (as q).2.1 (as q).2.2 π fun n hn => hπ n (Finset.mem_union_right _ hn)
          exact ⟨by dsimp only [a']; rw [map_add, h1.1, h2], h1.2⟩
        ∀ (hu' : ∀ q, a' q + b' q * L.uVar u ∈ L.J)
          (hinf' : ∀ q, a' q + b' q * (tPowK F (-r_inf) * L.uVar u) ∈ L.J),
          (∀ c : FieldK F, c ∈ L.O0 → ∀ hc' : ∀ q, a' q + b' q * c ∈ L.J,
            (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * c, hc' q⟩)).eval T' ≤
              (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * L.uVar u, hu' q⟩)).eval T') ∧
          (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * L.uVar u, hu' q⟩)).eval T' ≤
            (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * (tPowK F (-r_inf) * L.uVar u), hinf' q⟩)).eval T' ∧
          (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ),
            (∀ j, c j ∈ L.O0) →
            (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
            (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
            (∀ j, 0 < r_j j) →
            ∀ hc_j' : ∀ j q, a' q + b' q * (c j + tPowK F (r_j j) * L.uVar u) ∈ L.J,
              ∑ j : Fin k, ((PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * L.uVar u, hu' q⟩)).eval T' -
                  (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * (c j + tPowK F (r_j j) * L.uVar u), hc_j' j q⟩)).eval T') / (r_j j : ℝ) ≤
                ((PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * (tPowK F (-r_inf) * L.uVar u), hinf' q⟩)).eval T' -
                  (PS.X₀.price hm (fun q => PS.x ⟨a' q + b' q * L.uVar u, hu' q⟩)).eval T') / (r_inf : ℝ)) := by
      intro m hm as T' hT' a' b' ha'b' hsupp' hu' hinf'
      have hs := PS.hstar hm T' hT' a' b' S_all r_inf ha'b' hsupp' hr_inf (fun q => hr_inf_lt (as q).1) u hu_all hu' hinf'
      exact ⟨hs.1, hs.2.1, fun k c r_j hc_O hc_supp hc_sep hr_j hc_j' =>
        hs.2.2 k c r_j hc_O (fun j π hπ => hc_supp j π fun n hn => hπ n (Finset.mem_union_left _ hn)) hc_sep hr_j hc_j'⟩
    have hfun_eq : ∀ {m : ℕ} (as : Fin m → α_e) (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J)
        (hc' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * c ∈ L.J),
        (fun q => f_at c hc ((as q).1, (as q).2.1)) = fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * c, hc' q⟩ :=
      fun as c hc hc' => funext fun q => by dsimp only [f_at]; congr 1; exact Subtype.ext (by ring)
    let e_lift : Fin r → HullExpr α_e := fun i => lift_e e (fun _ h => h) i
    have he_lift_eval : ∀ (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J),
        (fun i => (e_lift i).eval PS.X₀ (fun ⟨j, z⟩ => f_at c hc (j, z.1))) =
          fun i => (e_r i).eval PS.X₀ (f_at c hc) := fun c hc => funext fun i => hlift_eval c hc i e _
    refine ⟨?_, ?_, ?_⟩
    · intro c hcO hc_J
      have hu1 : ∀ (j : Fin 1) (i : Fin r), a i + b_dir i * (fun _ : Fin 1 => L.uVar u) j ∈ L.J := fun _ => hu_J
      have h1 := HullExpr.price_ineq hBusProp PS.X₀ ![1] (fun j => by fin_cases j; exact zero_le_one)
        (fun ⟨j, z⟩ => f_at c hc_J (j, z.1)) (fun m ⟨j, z⟩ => f_at ((fun _ : Fin 1 => L.uVar u) m) (hu1 m) (j, z.1))
        (fun hm as T' hT' => by
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
          have hc' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * c ∈ L.J := fun q => by
            have := L.J_add (hc_J (as q).1) (as q).2.1.2; convert this using 1; ring
          have hu' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * L.uVar u ∈ L.J := fun q => by
            have := L.J_add (hu_J (as q).1) (as q).2.1.2; convert this using 1; ring
          have hinf' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (tPowK F (-r_inf) * L.uVar u) ∈ L.J := fun q => by
            have := L.J_add (hinf_J (as q).1) (as q).2.1.2; convert this using 1; ring
          change (PS.X₀.price hm (fun q => f_at c hc_J ((as q).1, (as q).2.1))).eval T' ≤
            (PS.X₀.price hm (fun q => f_at (L.uVar u) hu_J ((as q).1, (as q).2.1))).eval T'
          rw [hfun_eq as c hc_J hc', hfun_eq as (L.uVar u) hu_J hu']
          exact (hstar_leaf hm as T' hT' hu' hinf').1 c hcO hc')
        (∑ i, (e_lift i).size) hr e_lift (le_refl _)
        (fun i => hlift_good ![1] (by simp) c hc_J (fun _ => L.uVar u) hu1 i e _) T hT
      simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, he_lift_eval] using h1
    · have hinf1 : ∀ (j : Fin 1) (i : Fin r), a i + b_dir i * (fun _ : Fin 1 => tPowK F (-r_inf) * L.uVar u) j ∈ L.J := fun _ => hinf_J
      have h1 := HullExpr.price_ineq hBusProp PS.X₀ ![1] (fun j => by fin_cases j; exact zero_le_one)
        (fun ⟨j, z⟩ => f_at (L.uVar u) hu_J (j, z.1)) (fun m ⟨j, z⟩ => f_at ((fun _ : Fin 1 => tPowK F (-r_inf) * L.uVar u) m) (hinf1 m) (j, z.1))
        (fun hm as T' hT' => by
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
          have hu' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * L.uVar u ∈ L.J := fun q => by
            have := L.J_add (hu_J (as q).1) (as q).2.1.2; convert this using 1; ring
          have hinf' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (tPowK F (-r_inf) * L.uVar u) ∈ L.J := fun q => by
            have := L.J_add (hinf_J (as q).1) (as q).2.1.2; convert this using 1; ring
          change (PS.X₀.price hm (fun q => f_at (L.uVar u) hu_J ((as q).1, (as q).2.1))).eval T' ≤
            (PS.X₀.price hm (fun q => f_at (tPowK F (-r_inf) * L.uVar u) hinf_J ((as q).1, (as q).2.1))).eval T'
          rw [hfun_eq as (L.uVar u) hu_J hu', hfun_eq as (tPowK F (-r_inf) * L.uVar u) hinf_J hinf']
          exact (hstar_leaf hm as T' hT' hu' hinf').2.1)
        (∑ i, (e_lift i).size) hr e_lift (le_refl _)
        (fun i => hlift_good ![1] (by simp) (L.uVar u) hu_J (fun _ => tPowK F (-r_inf) * L.uVar u) hinf1 i e _) T hT
      simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, he_lift_eval] using h1
    · intro k c r_j hc_O hc_supp hc_sep hr_j hc_j
      let W : ℝ := (∑ j : Fin k, (1 : ℝ) / (r_j j : ℝ)) + 1 / (r_inf : ℝ)
      have hrj_pos : ∀ j : Fin k, (0 : ℝ) < (r_j j : ℝ) := fun j => by exact_mod_cast hr_j j
      have hrinf_pos : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
      have hW_pos : 0 < W := by
        dsimp only [W]
        have h1 : 0 ≤ ∑ j : Fin k, (1 : ℝ) / (r_j j : ℝ) :=
          Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (le_of_lt (hrj_pos j))
        have h2 : 0 < 1 / (r_inf : ℝ) := by positivity
        linarith
      let w_wt : Fin (k + 1) → ℝ := Fin.snoc (fun j => 1 / (W * (r_j j : ℝ))) (1 / (W * (r_inf : ℝ)))
      have hw_nn : ∀ m : Fin (k + 1), 0 ≤ w_wt m := fun m => by
        refine Fin.lastCases ?_ (fun j => ?_) m
        · simp only [w_wt, Fin.snoc_last]; positivity
        · simp only [w_wt, Fin.snoc_castSucc]; have := hrj_pos j; positivity
      have hw_sum : ∑ m : Fin (k + 1), w_wt m = 1 := by
        rw [Fin.sum_univ_castSucc]; simp only [w_wt, Fin.snoc_castSucc, Fin.snoc_last]
        have h1 : (∑ j : Fin k, 1 / (W * (r_j j : ℝ))) = (1 / W) * ∑ j : Fin k, 1 / (r_j j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, show 1 / (W * (r_inf : ℝ)) = (1 / W) * (1 / (r_inf : ℝ)) by ring, ← mul_add]
        change (1 / W) * W = 1; exact one_div_mul_cancel (ne_of_gt hW_pos)
      let c_e : Fin (k + 1) → FieldK F := Fin.snoc (fun j => c j + tPowK F (r_j j) * L.uVar u) (tPowK F (-r_inf) * L.uVar u)
      have hc_e : ∀ m i, a i + b_dir i * c_e m ∈ L.J := fun m =>
        Fin.lastCases (by simp only [c_e, Fin.snoc_last]; exact hinf_J)
          (fun j => by simp only [c_e, Fin.snoc_castSucc]; exact hc_j j) m
      have h1 := HullExpr.price_ineq hBusProp PS.X₀ w_wt hw_nn
        (fun ⟨j, z⟩ => f_at (L.uVar u) hu_J (j, z.1))
        (fun m ⟨j, z⟩ => f_at (c_e m) (hc_e m) (j, z.1))
        (fun hm as T' hT' => by
          have hu' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * L.uVar u ∈ L.J := fun q => by
            have := L.J_add (hu_J (as q).1) (as q).2.1.2; convert this using 1; ring
          have hinf' : ∀ q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (tPowK F (-r_inf) * L.uVar u) ∈ L.J := fun q => by
            have := L.J_add (hinf_J (as q).1) (as q).2.1.2; convert this using 1; ring
          have hcj' : ∀ j q, (a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (c j + tPowK F (r_j j) * L.uVar u) ∈ L.J := fun j q => by
            have := L.J_add (hc_j j (as q).1) (as q).2.1.2; convert this using 1; ring
          have hst := (hstar_leaf hm as T' hT' hu' hinf').2.2 k c r_j hc_O hc_supp hc_sep hr_j hcj'
          rw [Fin.sum_univ_castSucc]; simp only [w_wt, Fin.snoc_castSucc, Fin.snoc_last]
          let Pu := (PS.X₀.price hm (fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * L.uVar u, hu' q⟩)).eval T'
          let Pinf := (PS.X₀.price hm (fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (tPowK F (-r_inf) * L.uVar u), hinf' q⟩)).eval T'
          let Pj (j : Fin k) := (PS.X₀.price hm (fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (c j + tPowK F (r_j j) * L.uVar u), hcj' j q⟩)).eval T'
          have hL_eq : (PS.X₀.price hm ((fun ⟨j, z⟩ => f_at (L.uVar u) hu_J (j, z.1)) ∘ as)).eval T' = Pu := by
            change (PS.X₀.price hm (fun q => f_at (L.uVar u) hu_J ((as q).1, (as q).2.1))).eval T' = Pu
            rw [hfun_eq as (L.uVar u) hu_J hu']
          have hR_eq : ∀ j : Fin k, (PS.X₀.price hm ((fun ⟨i, z⟩ => f_at (c_e j.castSucc) (hc_e j.castSucc) (i, z.1)) ∘ as)).eval T' = Pj j := fun j => by
            change (PS.X₀.price hm (fun q => f_at (c_e j.castSucc) (hc_e j.castSucc) ((as q).1, (as q).2.1))).eval T' = Pj j
            have hce_j : c_e j.castSucc = c j + tPowK F (r_j j) * L.uVar u := Fin.snoc_castSucc _ _ j
            have hfun_j : (fun q => f_at (c_e j.castSucc) (hc_e j.castSucc) ((as q).1, (as q).2.1)) =
                fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (c j + tPowK F (r_j j) * L.uVar u), hcj' j q⟩ :=
              funext fun q => by dsimp only [f_at]; congr 1; apply Subtype.ext; dsimp only; rw [hce_j]; ring
            rw [hfun_j]
          have hInf_eq : (PS.X₀.price hm ((fun ⟨i, z⟩ => f_at (c_e (Fin.last k)) (hc_e (Fin.last k)) (i, z.1)) ∘ as)).eval T' = Pinf := by
            change (PS.X₀.price hm (fun q => f_at (c_e (Fin.last k)) (hc_e (Fin.last k)) ((as q).1, (as q).2.1))).eval T' = Pinf
            have hce_inf : c_e (Fin.last k) = tPowK F (-r_inf) * L.uVar u := Fin.snoc_last _ _
            have hfun_inf : (fun q => f_at (c_e (Fin.last k)) (hc_e (Fin.last k)) ((as q).1, (as q).2.1)) =
                fun q => PS.x ⟨(a (as q).1 + (as q).2.1.1) + b_dir (as q).1 * (tPowK F (-r_inf) * L.uVar u), hinf' q⟩ :=
              funext fun q => by dsimp only [f_at]; congr 1; apply Subtype.ext; dsimp only; rw [hce_inf]; ring
            rw [hfun_inf]
          rw [hL_eq, hInf_eq]; simp only [hR_eq]
          -- Rearrange `hst : ∑ (Pu - Pj) / r_j ≤ (Pinf - Pu) / r_inf` to `Pu ≤ ∑ (1/(W r_j)) Pj + (1/(W r_inf)) Pinf`
          have hrearr : W * Pu ≤ (∑ j : Fin k, Pj j / (r_j j : ℝ)) + Pinf / (r_inf : ℝ) := by
            have hsub : (∑ j : Fin k, (Pu - Pj j) / (r_j j : ℝ)) =
                Pu * (∑ j : Fin k, 1 / (r_j j : ℝ)) - ∑ j : Fin k, Pj j / (r_j j : ℝ) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            have hsub2 : (Pinf - Pu) / (r_inf : ℝ) = Pinf / (r_inf : ℝ) - Pu * (1 / (r_inf : ℝ)) := by ring
            rw [hsub, hsub2] at hst; dsimp only [W]; linarith
          have hdiv := div_le_div_of_nonneg_right hrearr (le_of_lt hW_pos)
          rw [mul_div_cancel_left₀ _ (ne_of_gt hW_pos), add_div] at hdiv
          have hsum_div : (∑ j : Fin k, Pj j / (r_j j : ℝ)) / W = ∑ j : Fin k, 1 / (W * (r_j j : ℝ)) * Pj j := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsum_div, show Pinf / (r_inf : ℝ) / W = 1 / (W * (r_inf : ℝ)) * Pinf by ring] at hdiv
          exact hdiv)
        (∑ i, (e_lift i).size) hr e_lift (le_refl _)
        (fun i => hlift_good w_wt hw_sum (L.uVar u) hu_J c_e hc_e i e _) T hT
      rw [Fin.sum_univ_castSucc] at h1
      simp only [w_wt, Fin.snoc_castSucc, Fin.snoc_last, he_lift_eval] at h1
      let Qu := (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (L.uVar u) hu_J))).eval T
      let Qinf := (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (tPowK F (-r_inf) * L.uVar u) hinf_J))).eval T
      let Qj (j : Fin k) := (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (c j + tPowK F (r_j j) * L.uVar u) (hc_j j)))).eval T
      have hce_j_eq : ∀ j : Fin k, (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (c_e j.castSucc) (hc_e j.castSucc)))).eval T = Qj j := fun j => by
        have hce_j : c_e j.castSucc = c j + tPowK F (r_j j) * L.uVar u := Fin.snoc_castSucc _ _ j
        congr 1; congr 1; funext i; dsimp only [e_r]
        rw [hseg_eval e (c_e j.castSucc) (hc_e j.castSucc) i, hseg_eval e _ (hc_j j) i]
        congr 1; apply Subtype.ext; dsimp only; rw [hce_j]
      have hce_inf_eq : (PS.X₀.price hr (fun i => (e_r i).eval PS.X₀ (f_at (c_e (Fin.last k)) (hc_e (Fin.last k))))).eval T = Qinf := by
        have hce_inf : c_e (Fin.last k) = tPowK F (-r_inf) * L.uVar u := Fin.snoc_last _ _
        congr 1; congr 1; funext i; dsimp only [e_r]
        rw [hseg_eval e (c_e (Fin.last k)) (hc_e (Fin.last k)) i, hseg_eval e _ hinf_J i]
        congr 1; apply Subtype.ext; dsimp only; rw [hce_inf]
      change Qu ≤ (∑ j : Fin k, 1 / (W * (r_j j : ℝ)) * _) + 1 / (W * (r_inf : ℝ)) * _ at h1
      simp only [hce_j_eq, hce_inf_eq] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hW_pos)
      rw [mul_add, Finset.mul_sum] at hmul
      have hsum_eq : (∑ j : Fin k, W * (1 / (W * (r_j j : ℝ)) * Qj j)) = ∑ j : Fin k, Qj j / (r_j j : ℝ) :=
        Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hW_pos, ne_of_gt (hrj_pos j)]
      have hinf_eq : W * (1 / (W * (r_inf : ℝ)) * Qinf) = Qinf / (r_inf : ℝ) := by
        field_simp [ne_of_gt hW_pos, ne_of_gt hrinf_pos]
      rw [hsum_eq, hinf_eq] at hmul
      have hsub : (∑ j : Fin k, (Qu - Qj j) / (r_j j : ℝ)) =
          Qu * (∑ j : Fin k, 1 / (r_j j : ℝ)) - ∑ j : Fin k, Qj j / (r_j j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsub2 : (Qinf - Qu) / (r_inf : ℝ) = Qinf / (r_inf : ℝ) - Qu * (1 / (r_inf : ℝ)) := by ring
      rw [hsub, hsub2]; dsimp only [W] at hmul; linarith
  -- Finally let `δ → 0` via `hLip` to pass from `e.eval x` to `A`!
  have hclose_eval : ∀ (e : HullExpr L.JSub) (c : FieldK F) (hc : ∀ i, a i + b_dir i * c ∈ L.J),
      |(PS.X₀.price hr (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * c) + z.1, L.J_add (hc j) z.2⟩))).eval T -
        evalA c hc| ≤ C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A := by
    intro e c hc
    have hfun : (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * c) + z.1, L.J_add (hc j) z.2⟩)) =
        fun i => PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ (e.eval PS.X₀ PS.x) := funext fun i => hseg_eval e c hc i
    rw [hfun]
    have hL := hLip (fun i => PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ (e.eval PS.X₀ PS.x))
      (fun i => PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ A)
    have hsum : (∑ i : Fin r, dist (PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ (e.eval PS.X₀ PS.x))
        (PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ A)) = (r : ℝ) * dist (e.eval PS.X₀ PS.x) A := by
      calc _ = ∑ _i : Fin r, dist (e.eval PS.X₀ PS.x) A :=
            Finset.sum_congr rfl fun i _ => PS.g_dist hBusProp _ (subset_closure ⟨e, rfl⟩) hA_hull
        _ = (r : ℝ) * dist (e.eval PS.X₀ PS.x) A := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, ← mul_assoc] at hL; exact hL
  refine ⟨?_, ?_, ?_⟩
  · intro c hcO hc_J
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (2 * (C_T * (r : ℝ) + 1))
    obtain ⟨e, S_e, hde, hu_Se, he_supp⟩ := hex_e δ (by positivity)
    have hb := (hbase_star e S_e hu_Se he_supp).1 c hcO hc_J
    have h1 := (abs_le.mp (hclose_eval e c hc_J)).1
    have h2 := (abs_le.mp (hclose_eval e (L.uVar u) hu_J)).2
    have hδ_bd : C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A ≤ ε / 2 := by
      have h3 : C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A ≤ (C_T * (r : ℝ) + 1) * δ :=
        mul_le_mul (by linarith) (le_of_lt hde) dist_nonneg (by positivity)
      have h4 : (C_T * (r : ℝ) + 1) * δ = ε / 2 := by
        dsimp only [δ]; field_simp [ne_of_gt (by positivity : 0 < C_T * (r : ℝ) + 1)]
      linarith only [h3, h4]
    linarith only [hb, h1, h2, hδ_bd]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (2 * (C_T * (r : ℝ) + 1))
    obtain ⟨e, S_e, hde, hu_Se, he_supp⟩ := hex_e δ (by positivity)
    have hb := (hbase_star e S_e hu_Se he_supp).2.1
    have h1 := (abs_le.mp (hclose_eval e (L.uVar u) hu_J)).1
    have h2 := (abs_le.mp (hclose_eval e (tPowK F (-r_inf) * L.uVar u) hinf_J)).2
    have hδ_bd : C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A ≤ ε / 2 := by
      have h3 : C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A ≤ (C_T * (r : ℝ) + 1) * δ :=
        mul_le_mul (by linarith) (le_of_lt hde) dist_nonneg (by positivity)
      have h4 : (C_T * (r : ℝ) + 1) * δ = ε / 2 := by
        dsimp only [δ]; field_simp [ne_of_gt (by positivity : 0 < C_T * (r : ℝ) + 1)]
      linarith only [h3, h4]
    linarith only [hb, h1, h2, hδ_bd]
  · intro k c r_j hc_O hc_supp hc_sep hr_j hc_j
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hrj_pos : ∀ j : Fin k, (0 : ℝ) < (r_j j : ℝ) := fun j => by exact_mod_cast hr_j j
    have hrinf_pos : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
    let K_wt : ℝ := (∑ j : Fin k, 1 / (r_j j : ℝ)) + 1 / (r_inf : ℝ)
    have hK_pos : 0 < K_wt := by
      dsimp only [K_wt]
      have h1 : 0 ≤ ∑ j : Fin k, 1 / (r_j j : ℝ) := Finset.sum_nonneg fun j _ => by have := hrj_pos j; positivity
      have h2 : 0 < 1 / (r_inf : ℝ) := by positivity
      linarith only [h1, h2]
    let δ : ℝ := ε / (2 * K_wt * (C_T * (r : ℝ) + 1))
    obtain ⟨e, S_e, hde, hu_Se, he_supp⟩ := hex_e δ (by positivity)
    have hb := (hbase_star e S_e hu_Se he_supp).2.2 k c r_j hc_O hc_supp hc_sep hr_j hc_j
    let err : ℝ := C_T * (r : ℝ) * dist (e.eval PS.X₀ PS.x) A
    have herr_bd : 2 * K_wt * err ≤ ε := by
      have h1 : err ≤ (C_T * (r : ℝ) + 1) * δ :=
        mul_le_mul (by linarith) (le_of_lt hde) dist_nonneg (by positivity)
      have h2 : 2 * K_wt * ((C_T * (r : ℝ) + 1) * δ) = ε := by
        dsimp only [δ]; field_simp [ne_of_gt hK_pos, ne_of_gt (by positivity : 0 < C_T * (r : ℝ) + 1)]
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith only [hK_pos] : 0 ≤ 2 * K_wt)
      linarith only [h2, h3]
    have hbu := abs_le.mp (hclose_eval e (L.uVar u) hu_J)
    have hbinf := abs_le.mp (hclose_eval e (tPowK F (-r_inf) * L.uVar u) hinf_J)
    have hbj := fun j => abs_le.mp (hclose_eval e (c j + tPowK F (r_j j) * L.uVar u) (hc_j j))
    have hL : ∑ j : Fin k, (evalA (L.uVar u) hu_J - evalA (c j + tPowK F (r_j j) * L.uVar u) (hc_j j)) / (r_j j : ℝ) ≤
        (∑ j : Fin k, ((PS.X₀.price hr (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * L.uVar u) + z.1, L.J_add (hu_J j) z.2⟩))).eval T -
          (PS.X₀.price hr (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨l, z⟩ => PS.x ⟨(a l + b_dir l * (c j + tPowK F (r_j j) * L.uVar u)) + z.1, L.J_add (hc_j j l) z.2⟩))).eval T) / (r_j j : ℝ)) +
        2 * err * ∑ j : Fin k, 1 / (r_j j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [hbu.1, (hbj j).2]) (le_of_lt (hrj_pos j))
    have hR : ((PS.X₀.price hr (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * (tPowK F (-r_inf) * L.uVar u)) + z.1, L.J_add (hinf_J j) z.2⟩))).eval T -
        (PS.X₀.price hr (fun i => (e.map fun z => (i, z)).eval PS.X₀ (fun ⟨j, z⟩ => PS.x ⟨(a j + b_dir j * L.uVar u) + z.1, L.J_add (hu_J j) z.2⟩))).eval T) / (r_inf : ℝ) ≤
        (evalA (tPowK F (-r_inf) * L.uVar u) hinf_J - evalA (L.uVar u) hu_J) / (r_inf : ℝ) +
        2 * err * (1 / (r_inf : ℝ)) := by
      rw [mul_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [hbinf.2, hbu.1]) (le_of_lt hrinf_pos)
    dsimp only [K_wt] at herr_bd; linarith

end PinningSpace

/-! ### Section 4C: Displacement `dis`, fixed sets `X_r`, projection `Φ`, slope `k > 0`, and ultrametric zoom-in -/

private lemma tPowK_zero (F : Type) [Field F] : tPowK F 0 = 1 := by
  dsimp only [tPowK]
  rw [← AddMonoidAlgebra.one_def, map_one]

private lemma tPowK_add (F : Type) [Field F] (q₁ q₂ : ℚ) :
    tPowK F (q₁ + q₂) = tPowK F q₁ * tPowK F q₂ := by
  dsimp only [tPowK]
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

private lemma tPowK_mul_neg (F : Type) [Field F] (q : ℚ) :
    tPowK F q * tPowK F (-q) = 1 := by
  rw [← tPowK_add, add_neg_cancel, tPowK_zero]

private lemma tPowK_ne_zero (F : Type) [Field F] (q : ℚ) : tPowK F q ≠ 0 := fun h => by
  have h1 := tPowK_mul_neg F q
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F] 
variable (L : LaurentCtx F)

private abbrev K0Sub := { z : FieldK F // z ∈ L.K0 }
private noncomputable def k0Zero : L.K0Sub := ⟨0, L.K0_zero⟩

private lemma ν_tPow_uVar (q : ℚ) (u : ℕ) : L.ν (tPowK F q * L.uVar u) = ↑q := by
  rw [L.ν_mul, L.ν_tPow, show L.ν (L.uVar u) = 0 from L.ν_varU (some u), add_zero]

private lemma tPow_uVar_mem_J (q : ℚ) (hq : 0 < q) (u : ℕ) : tPowK F q * L.uVar u ∈ L.J :=
  ⟨L.K0_mul (L.K0_tPow q) (L.K0_uVar u), by rw [L.ν_tPow_uVar]; exact WithTop.coe_lt_coe.mpr hq⟩

private lemma tPow_mem_J (q : ℚ) (hq : 0 < q) : tPowK F q ∈ L.J :=
  ⟨L.K0_tPow q, by rw [L.ν_tPow]; exact WithTop.coe_lt_coe.mpr hq⟩

private lemma O0_of_ge {x : FieldK F} (hx : x ∈ L.K0) (hν : (0 : WithTop ℚ) ≤ L.ν x) : x ∈ L.O0 :=
  ⟨hx, hν⟩

end LaurentCtx

namespace PinningSpace

variable {F : Type} [Field F] [Infinite F] 
variable {L : LaurentCtx F} (PS : PinningSpace L)

/-- Displacement `dis_A(q) = d(A, g_{t^q u_0} A)` for `q ∈ ℚ_{>0}`. -/
private noncomputable def dis (hBusProp : BusPropType F) (A : PS.X₀.carrier) (q : ℚ) (hq : 0 < q) : ℝ :=
  dist A (PS.g hBusProp ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ A)

private lemma dis_nonneg (hBusProp : BusPropType F) (A : PS.X₀.carrier) (q : ℚ) (hq : 0 < q) :
    0 ≤ PS.dis hBusProp A q hq := dist_nonneg

private lemma dis_le_scale (hBusProp : BusPropType F) {A : PS.X₀.carrier} (hA : A ∈ PS.X_hull)
    (q : ℚ) (hq : 0 < q) : PS.dis hBusProp A q hq ≤ L.D :=
  PS.dist_le_scale_on_X_hull hBusProp A hA _ (PS.g_mem hBusProp _ hA)

private lemma dis_eq_uVar (hBusProp : BusPropType F) {A : PS.X₀.carrier}
    (hA : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    (q : ℚ) (hq : 0 < q) (u : ℕ) :
    dist A (PS.g hBusProp ⟨tPowK F q * L.uVar u, L.tPow_uVar_mem_J q hq u⟩ A) =
      PS.dis hBusProp A q hq := by
  let π : Equiv.Perm ℕ := Equiv.swap 0 u
  have hσ : L.σ_K (LaurentCtx.liftPerm π) (tPowK F q * L.uVar 0) = tPowK F q * L.uVar u := by
    rw [map_mul, L.σ_tPow]; dsimp only [LaurentCtx.uVar]
    rw [L.σ_varU, LaurentCtx.liftPerm_some]; simp [π]
  have hg : PS.γ hBusProp π (PS.g hBusProp ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ A) =
      PS.g hBusProp ⟨tPowK F q * L.uVar u, L.tPow_uVar_mem_J q hq u⟩ A := by
    rw [PS.γ_g_comm hBusProp π _ hA, hA_γ π]
    congr 1; exact Subtype.ext hσ
  calc dist A (PS.g hBusProp ⟨tPowK F q * L.uVar u, L.tPow_uVar_mem_J q hq u⟩ A)
      = dist (PS.γ hBusProp π A) (PS.γ hBusProp π (PS.g hBusProp ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ A)) := by
        rw [hA_γ π, hg]
    _ = PS.dis hBusProp A q hq := PS.γ_dist hBusProp π hA (PS.g_mem hBusProp _ hA)

/-- For `γ`-invariant `A ∈ X_hull`, `dist A (g_w A) ≤ dis_A(q)` whenever `ν(w) ≥ q > 0`. -/
private lemma dist_le_dis (hBusProp : BusPropType F) {A : PS.X₀.carrier}
    (hA : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    (q : ℚ) (hq : 0 < q) (w : L.JSub) (hw : (q : WithTop ℚ) ≤ L.ν w.1) :
    dist A (PS.g hBusProp w A) ≤ PS.dis hBusProp A q hq := by
  let c : FieldK F := tPowK F (-q) * w.1
  have hcO : c ∈ L.O0 := by
    refine ⟨L.K0_mul (L.K0_tPow (-q)) w.2.1, ?_⟩
    rw [L.ν_mul, L.ν_tPow]
    rcases eq_or_ne w.1 0 with h0 | hne
    · rw [h0, L.ν_zero, WithTop.add_top]; exact le_top
    · obtain ⟨qw, hqw⟩ := L.V.ν_eq_coe_of_ne_zero hne
      change L.ν w.1 = ↑qw at hqw
      rw [hqw, ← WithTop.coe_add]
      have hle : q ≤ qw := WithTop.coe_le_coe.mp (hqw ▸ hw)
      exact WithTop.coe_le_coe.mpr (by linarith)
  have hcw : tPowK F q * c = w.1 := by
    dsimp only [c]; rw [← mul_assoc, tPowK_mul_neg, one_mul]
  let a : Fin 2 → FieldK F := ![0, 0]
  let b_dir : Fin 2 → FieldK F := ![0, tPowK F q]
  have hab_J : ∀ i : Fin 2, a i ∈ L.J ∧ b_dir i ∈ L.J := fun i => by
    fin_cases i
    · exact ⟨L.J_zero, L.J_zero⟩
    · exact ⟨L.J_zero, L.tPow_mem_J q hq⟩
  have hab_supp : ∀ i : Fin 2, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ (∅ : Finset ℕ), π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π _ => by
    fin_cases i
    · exact ⟨map_zero _, map_zero _⟩
    · exact ⟨map_zero _, L.σ_tPow π q⟩
  have hr_inf : (0 : ℚ) < q / 2 := by linarith
  have hr_inf_lt : ∀ i : Fin 2, ((q / 2 : ℚ) : WithTop ℚ) < L.ν (b_dir i) := fun i => by
    fin_cases i
    · change ((q / 2 : ℚ) : WithTop ℚ) < L.ν 0; rw [L.ν_zero]; exact WithTop.coe_lt_top _
    · change ((q / 2 : ℚ) : WithTop ℚ) < L.ν (tPowK F q); rw [L.ν_tPow]; exact WithTop.coe_lt_coe.mpr (by linarith)
  have hu_J : ∀ i : Fin 2, a i + b_dir i * L.uVar 0 ∈ L.J := fun i => by
    fin_cases i
    · change 0 + 0 * L.uVar 0 ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q * L.uVar 0 ∈ L.J; simpa using L.tPow_uVar_mem_J q hq 0
  have hinf_J : ∀ i : Fin 2, a i + b_dir i * (tPowK F (-(q / 2)) * L.uVar 0) ∈ L.J := fun i => by
    fin_cases i
    · change 0 + 0 * _ ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q * (tPowK F (-(q / 2)) * L.uVar 0) ∈ L.J
      rw [zero_add, ← mul_assoc, ← tPowK_add]
      exact L.tPow_uVar_mem_J (q + -(q / 2)) (by linarith) 0
  have hc_J : ∀ i : Fin 2, a i + b_dir i * c ∈ L.J := fun i => by
    fin_cases i
    · change 0 + 0 * c ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q * c ∈ L.J; rw [zero_add, hcw]; exact w.2
  have hst := (PS.star_at_γ_inv hBusProp A hA hA_γ (by omega : 1 < 2) (edgeObj F 2 0 1 2)
    (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega)) a b_dir ∅ (q / 2) hab_J hab_supp hr_inf hr_inf_lt
    0 (Finset.notMem_empty 0) hu_J hinf_J).1 c hcO hc_J
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only at hst
  rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
      (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
      PS.X₀.price_edge, PS.X₀.price_edge] at hst
  have hle := le_of_mul_le_mul_right hst hlog2
  have h0c : PS.g hBusProp ⟨a 0 + b_dir 0 * c, hc_J 0⟩ A = A := by
    have heq : (⟨a 0 + b_dir 0 * c, hc_J 0⟩ : L.JSub) = L.z0 := Subtype.ext (by simp [a, b_dir, LaurentCtx.z0])
    rw [heq, PS.g_zero hBusProp hA]
  have h1c : PS.g hBusProp ⟨a 1 + b_dir 1 * c, hc_J 1⟩ A = PS.g hBusProp w A := by
    congr 1; exact Subtype.ext (by change 0 + tPowK F q * c = w.1; rw [zero_add, hcw])
  have h0u : PS.g hBusProp ⟨a 0 + b_dir 0 * L.uVar 0, hu_J 0⟩ A = A := by
    have heq : (⟨a 0 + b_dir 0 * L.uVar 0, hu_J 0⟩ : L.JSub) = L.z0 := Subtype.ext (by simp [a, b_dir, LaurentCtx.z0])
    rw [heq, PS.g_zero hBusProp hA]
  have h1u : PS.g hBusProp ⟨a 1 + b_dir 1 * L.uVar 0, hu_J 1⟩ A =
      PS.g hBusProp ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ A := by
    congr 1; exact Subtype.ext (by change 0 + tPowK F q * L.uVar 0 = tPowK F q * L.uVar 0; exact zero_add _)
  simpa only [h0c, h1c, h0u, h1u, dis] using hle

private lemma dis_antitone (hBusProp : BusPropType F) {A : PS.X₀.carrier}
    (hA : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hle : q₁ ≤ q₂) :
    PS.dis hBusProp A q₂ hq₂ ≤ PS.dis hBusProp A q₁ hq₁ :=
  PS.dist_le_dis hBusProp hA hA_γ q₁ hq₁ ⟨tPowK F q₂ * L.uVar 0, L.tPow_uVar_mem_J q₂ hq₂ 0⟩
    (by rw [L.ν_tPow_uVar]; exact WithTop.coe_le_coe.mpr hle)

/-- Convexity of `q ↦ dis_A(q)` on `ℚ_{>0}` for `γ`-invariant `A ∈ X_hull`. -/
private lemma dis_convex (hBusProp : BusPropType F) {A : PS.X₀.carrier}
    (hA : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    {q₁ q₂ q₃ : ℚ} (hq₁ : 0 < q₁) (h12 : q₁ < q₂) (h23 : q₂ < q₃) :
    (PS.dis hBusProp A q₂ (lt_trans hq₁ h12) - PS.dis hBusProp A q₃ (lt_trans (lt_trans hq₁ h12) h23)) /
        ((q₃ : ℝ) - (q₂ : ℝ)) ≤
      (PS.dis hBusProp A q₁ hq₁ - PS.dis hBusProp A q₂ (lt_trans hq₁ h12)) /
        ((q₂ : ℝ) - (q₁ : ℝ)) := by
  have hq₂ : 0 < q₂ := lt_trans hq₁ h12
  have hq₃ : 0 < q₃ := lt_trans hq₂ h23
  let a : Fin 2 → FieldK F := ![0, 0]
  let b_dir : Fin 2 → FieldK F := ![0, tPowK F q₂]
  have hab_J : ∀ i : Fin 2, a i ∈ L.J ∧ b_dir i ∈ L.J := fun i => by
    fin_cases i
    · exact ⟨L.J_zero, L.J_zero⟩
    · exact ⟨L.J_zero, L.tPow_mem_J q₂ hq₂⟩
  have hab_supp : ∀ i : Fin 2, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ (∅ : Finset ℕ), π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π _ => by
    fin_cases i
    · exact ⟨map_zero _, map_zero _⟩
    · exact ⟨map_zero _, L.σ_tPow π q₂⟩
  have hr_inf : 0 < q₂ - q₁ := sub_pos.mpr h12
  have hr_inf_lt : ∀ i : Fin 2, ((q₂ - q₁ : ℚ) : WithTop ℚ) < L.ν (b_dir i) := fun i => by
    fin_cases i
    · change ((q₂ - q₁ : ℚ) : WithTop ℚ) < L.ν 0; rw [L.ν_zero]; exact WithTop.coe_lt_top _
    · change ((q₂ - q₁ : ℚ) : WithTop ℚ) < L.ν (tPowK F q₂); rw [L.ν_tPow]
      exact WithTop.coe_lt_coe.mpr (by linarith)
  have hu_J : ∀ i : Fin 2, a i + b_dir i * L.uVar 0 ∈ L.J := fun i => by
    fin_cases i
    · change 0 + 0 * L.uVar 0 ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q₂ * L.uVar 0 ∈ L.J; simpa using L.tPow_uVar_mem_J q₂ hq₂ 0
  have hinf_J : ∀ i : Fin 2, a i + b_dir i * (tPowK F (-(q₂ - q₁)) * L.uVar 0) ∈ L.J := fun i => by
    fin_cases i
    · change 0 + 0 * _ ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q₂ * (tPowK F (-(q₂ - q₁)) * L.uVar 0) ∈ L.J
      rw [zero_add, ← mul_assoc, ← tPowK_add, show q₂ + -(q₂ - q₁) = q₁ by ring]
      exact L.tPow_uVar_mem_J q₁ hq₁ 0
  have hcj_J : ∀ (j : Fin 1) (i : Fin 2), a i + b_dir i * (![(0 : FieldK F)] j + tPowK F (![q₃ - q₂] j) * L.uVar 0) ∈ L.J := fun j i => by
    fin_cases j; fin_cases i
    · change 0 + 0 * _ ∈ L.J; simpa using L.J_zero
    · change 0 + tPowK F q₂ * (0 + tPowK F (q₃ - q₂) * L.uVar 0) ∈ L.J
      rw [zero_add, zero_add, ← mul_assoc, ← tPowK_add, show q₂ + (q₃ - q₂) = q₃ by ring]
      exact L.tPow_uVar_mem_J q₃ hq₃ 0
  have hst := (PS.star_at_γ_inv hBusProp A hA hA_γ (by omega : 1 < 2) (edgeObj F 2 0 1 2)
    (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega)) a b_dir ∅ (q₂ - q₁) hab_J hab_supp hr_inf hr_inf_lt
    0 (Finset.notMem_empty 0) hu_J hinf_J).2.2 1 ![0] ![q₃ - q₂]
    (fun j => by fin_cases j; change (0 : FieldK F) ∈ L.O0; exact ⟨L.K0_zero, by rw [L.ν_zero]; exact le_top⟩)
    (fun j π _ => by fin_cases j; exact map_zero _)
    (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
    (fun j => by fin_cases j; exact sub_pos.mpr h23) hcj_J
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hst
  have heval_edge : ∀ (q : ℚ) (hq : 0 < q) (c : FieldK F) (hc : ∀ i : Fin 2, a i + b_dir i * c ∈ L.J),
      a 1 + b_dir 1 * c = tPowK F q * L.uVar 0 →
      (PS.X₀.price (by omega : 1 < 2) (fun i => PS.g hBusProp ⟨a i + b_dir i * c, hc i⟩ A)).eval (edgeObj F 2 0 1 2) =
        PS.dis hBusProp A q hq * Real.log 2 := fun q hq c hc h1 => by
    rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), PS.X₀.price_edge]
    have h0 : PS.g hBusProp ⟨a 0 + b_dir 0 * c, hc 0⟩ A = A := by
      have heq : (⟨a 0 + b_dir 0 * c, hc 0⟩ : L.JSub) = L.z0 := Subtype.ext (by simp [a, b_dir, LaurentCtx.z0])
      rw [heq, PS.g_zero hBusProp hA]
    have h1' : PS.g hBusProp ⟨a 1 + b_dir 1 * c, hc 1⟩ A =
        PS.g hBusProp ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ A := by
      congr 1; exact Subtype.ext h1
    rw [h0, h1']; rfl
  have hu_ev := heval_edge q₂ hq₂ (L.uVar 0) hu_J (by change 0 + tPowK F q₂ * L.uVar 0 = _; exact zero_add _)
  have h3_ev := heval_edge q₃ hq₃ (0 + tPowK F (q₃ - q₂) * L.uVar 0) (hcj_J 0) (by
    change 0 + tPowK F q₂ * (0 + tPowK F (q₃ - q₂) * L.uVar 0) = _
    rw [zero_add, zero_add, ← mul_assoc, ← tPowK_add, show q₂ + (q₃ - q₂) = q₃ by ring])
  have h1_ev := heval_edge q₁ hq₁ (tPowK F (-(q₂ - q₁)) * L.uVar 0) hinf_J (by
    change 0 + tPowK F q₂ * (tPowK F (-(q₂ - q₁)) * L.uVar 0) = _
    rw [zero_add, ← mul_assoc, ← tPowK_add, show q₂ + -(q₂ - q₁) = q₁ by ring])
  rw [hu_ev, h3_ev, h1_ev] at hst
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast32 : ((q₃ - q₂ : ℚ) : ℝ) = (q₃ : ℝ) - (q₂ : ℝ) := by push_cast; ring
  have hcast21 : ((q₂ - q₁ : ℚ) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := by push_cast; ring
  rw [hcast32, hcast21, ← sub_mul, ← sub_mul, mul_div_right_comm, mul_div_right_comm] at hst
  exact le_of_mul_le_mul_right hst hlog2

/-- Fixed set `X_r = { A ∈ X_hull | g_w A = A for all w ∈ J with ν(w) ≥ r }`. -/
private def X_r (hBusProp : BusPropType F) (r : ℝ) : Set PS.X₀.carrier :=
  { A ∈ PS.X_hull | ∀ w : L.JSub, (∀ q : ℚ, L.ν w.1 = ↑q → r ≤ (q : ℝ)) → PS.g hBusProp w A = A }

private lemma X_r_subset_hull (hBusProp : BusPropType F) (r : ℝ) : PS.X_r hBusProp r ⊆ PS.X_hull :=
  fun _ h => h.1

private lemma X_r_mono (hBusProp : BusPropType F) {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    PS.X_r hBusProp r₁ ⊆ PS.X_r hBusProp r₂ := fun _ h =>
  ⟨h.1, fun w hw => h.2 w (fun q hq => le_trans hle (hw q hq))⟩

private lemma X_r_isClosed (hBusProp : BusPropType F) (r : ℝ) : IsClosed (PS.X_r hBusProp r) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq a hseq htend
  have ha_hull : a ∈ PS.X_hull := PS.X_hull_isClosed.mem_of_tendsto htend (Eventually.of_forall fun n => (hseq n).1)
  refine ⟨ha_hull, fun w hw => ?_⟩
  apply dist_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (by linarith)
  have h1 : dist (PS.g hBusProp w a) (seq N) = dist a (seq N) :=
    calc dist (PS.g hBusProp w a) (seq N)
        = dist (PS.g hBusProp w a) (PS.g hBusProp w (seq N)) := by rw [(hseq N).2 w hw]
      _ = dist a (seq N) := PS.g_dist hBusProp w ha_hull (hseq N).1
  have h2 := hN N (le_refl N)
  rw [dist_comm] at h2
  linarith [dist_triangle (PS.g hBusProp w a) (seq N) a, dist_comm (seq N) a]

private lemma X_r_seg_convex (hBusProp : BusPropType F) (r : ℝ) :
    ∀ u ∈ PS.X_r hBusProp r, ∀ v ∈ PS.X_r hBusProp r, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PS.X₀.seg u v t ∈ PS.X_r hBusProp r := fun u hu v hv t h0 h1 =>
  ⟨PS.X_hull_seg_convex hBusProp u hu.1 v hv.1 t h0 h1, fun w hw => by
    rw [PS.g_seg hBusProp w hu.1 hv.1 h0 h1, hu.2 w hw, hv.2 w hw]⟩

private lemma X_r_γ_inv (hBusProp : BusPropType F) (r : ℝ) (π : Equiv.Perm ℕ)
    {A : PS.X₀.carrier} (hA : A ∈ PS.X_r hBusProp r) : PS.γ hBusProp π A ∈ PS.X_r hBusProp r := by
  refine ⟨PS.γ_mem hBusProp π hA.1, fun w hw => ?_⟩
  let w' : L.JSub := ⟨L.σ_K (LaurentCtx.liftPerm π⁻¹) w.1, L.J_perm π⁻¹ w.2⟩
  have hw' : ∀ q : ℚ, L.ν w'.1 = ↑q → r ≤ (q : ℝ) := fun q hq => by
    dsimp only [w'] at hq; rw [L.σ_ν] at hq; exact hw q hq
  have hσ_eq : L.σ_K (LaurentCtx.liftPerm π) w'.1 = w.1 := by
    dsimp only [w']; rw [← L.σ_mul]
    have h1 : LaurentCtx.liftPerm π * LaurentCtx.liftPerm π⁻¹ = 1 := by
      ext x; cases x <;> simp [LaurentCtx.liftPerm]
    rw [h1, L.σ_one]; rfl
  calc PS.g hBusProp w (PS.γ hBusProp π A)
      = PS.g hBusProp ⟨L.σ_K (LaurentCtx.liftPerm π) w'.1, L.J_perm π w'.2⟩ (PS.γ hBusProp π A) := by
        congr 1; exact Subtype.ext hσ_eq.symm
    _ = PS.γ hBusProp π (PS.g hBusProp w' A) := (PS.γ_g_comm hBusProp π w' hA.1).symm
    _ = PS.γ hBusProp π A := by rw [hA.2 w' hw']

/-- Circumcenter of `{ g_w A : ν(w) ≥ r }` lies in `X_r` within `R_bound` of `A` (Corollary 3.6(2)). -/
private lemma exists_mem_Xr_close (hBusProp : BusPropType F) (r : ℝ) {A : PS.X₀.carrier}
    (hA : A ∈ PS.X_hull) (R_bound : ℝ) (hR_nn : 0 ≤ R_bound)
    (hR : ∀ w : L.JSub, (∀ q : ℚ, L.ν w.1 = ↑q → r ≤ (q : ℝ)) → dist A (PS.g hBusProp w A) ≤ R_bound) :
    ∃ B ∈ PS.X_r hBusProp r, dist A B ≤ R_bound := by
  let : SquaredMidpointSpace PS.X₀.carrier := spectralSpace_squaredMidpoint hBusProp PS.X₀
  let W_r : Set L.JSub := { w | ∀ q : ℚ, L.ν w.1 = ↑q → r ≤ (q : ℝ) }
  have hW_zero : L.z0 ∈ W_r := fun q hq => by
    change L.ν 0 = ↑q at hq; rw [L.ν_zero] at hq; exact absurd hq WithTop.top_ne_coe
  have hW_add : ∀ w₁ ∈ W_r, ∀ w₂ ∈ W_r, (⟨w₁.1 + w₂.1, L.J_add w₁.2 w₂.2⟩ : L.JSub) ∈ W_r :=
    fun w₁ hw₁ w₂ hw₂ q hq => by
      have hmin := L.ν_add w₁.1 w₂.1
      rw [hq] at hmin
      rcases le_total (L.ν w₁.1) (L.ν w₂.1) with h12 | h21
      · rw [min_eq_left h12] at hmin
        have hne : w₁.1 ≠ 0 := fun h0 => by
          rw [h0, L.ν_zero] at hmin; exact WithTop.not_top_le_coe q hmin
        obtain ⟨q₁, hq₁⟩ := L.V.ν_eq_coe_of_ne_zero hne
        change L.ν w₁.1 = ↑q₁ at hq₁; rw [hq₁] at hmin
        exact le_trans (hw₁ q₁ hq₁) (by exact_mod_cast WithTop.coe_le_coe.mp hmin)
      · rw [min_eq_right h21] at hmin
        have hne : w₂.1 ≠ 0 := fun h0 => by
          rw [h0, L.ν_zero] at hmin; exact WithTop.not_top_le_coe q hmin
        obtain ⟨q₂, hq₂⟩ := L.V.ν_eq_coe_of_ne_zero hne
        change L.ν w₂.1 = ↑q₂ at hq₂; rw [hq₂] at hmin
        exact le_trans (hw₂ q₂ hq₂) (by exact_mod_cast WithTop.coe_le_coe.mp hmin)
  have hW_neg : ∀ w ∈ W_r, (⟨-w.1, L.J_neg w.2⟩ : L.JSub) ∈ W_r := fun w hw q hq => by
    dsimp only at hq; rw [L.ν_neg] at hq; exact hw q hq
  let S : Set PS.X₀.carrier := { y | ∃ w ∈ W_r, y = PS.g hBusProp w A }
  have hS_ne : S.Nonempty := ⟨A, L.z0, hW_zero, (PS.g_zero hBusProp hA).symm⟩
  have hS_sub : S ⊆ PS.X_hull := fun _ ⟨w, _, hy⟩ => hy ▸ PS.g_mem hBusProp w hA
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_iff_subset_closedBall A |>.mpr ⟨L.D, fun y hy => by
      rw [Metric.mem_closedBall, dist_comm]; exact PS.dist_le_scale_on_X_hull hBusProp A hA y (hS_sub hy)⟩
  obtain ⟨B, ⟨hB_hull, hB_min⟩, _⟩ := (squared_midpoint_consequences.2.1 PS.X₀.carrier).2.2.1
    PS.X_hull PS.X_hull_nonempty PS.X_hull_isClosed (PS.X_hull_seg_convex hBusProp) S hS_ne hS_bdd
  have hB_Xr : B ∈ PS.X_r hBusProp r := by
    refine ⟨hB_hull, fun w hw => ?_⟩
    let B' := PS.g hBusProp w B
    have hB'_hull : B' ∈ PS.X_hull := PS.g_mem hBusProp w hB_hull
    have himg : (fun y => dist B' y ^ 2) '' S = (fun y => dist B y ^ 2) '' S := by
      ext t; constructor
      · rintro ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩
        let w₂ : L.JSub := ⟨(-w.1) + w₁.1, L.J_add (L.J_neg w.2) w₁.2⟩
        refine ⟨PS.g hBusProp w₂ A, ⟨w₂, hW_add _ (hW_neg w hw) w₁ hw₁, rfl⟩, ?_⟩
        have hgw₂ : PS.g hBusProp w (PS.g hBusProp w₂ A) = PS.g hBusProp w₁ A := by
          rw [PS.g_add hBusProp w w₂ hA]; congr 1; exact Subtype.ext (by dsimp only [w₂]; ring)
        dsimp only [B']; rw [← hgw₂, PS.g_dist hBusProp w hB_hull (PS.g_mem hBusProp w₂ hA)]
      · rintro ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩
        let w₂ : L.JSub := ⟨w.1 + w₁.1, L.J_add w.2 w₁.2⟩
        refine ⟨PS.g hBusProp w₂ A, ⟨w₂, hW_add w hw w₁ hw₁, rfl⟩, ?_⟩
        have hgw₂ : PS.g hBusProp w (PS.g hBusProp w₁ A) = PS.g hBusProp w₂ A := PS.g_add hBusProp w w₁ hA
        dsimp only [B']; rw [← hgw₂, PS.g_dist hBusProp w hB_hull (PS.g_mem hBusProp w₁ hA)]
    have hle := hB_min B' hB'_hull
    rw [himg] at hle
    have hsq : dist B' B ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := B') (y := B)]) dist_nonneg)
  refine ⟨B, hB_Xr, ?_⟩
  have hle := hB_min A hA
  have hbdd_B : BddAbove ((fun y => dist B y ^ 2) '' S) :=
    ⟨L.D ^ 2, by rintro _ ⟨y, hy, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (PS.dist_le_scale_on_X_hull hBusProp B hB_hull y (hS_sub hy)) 2⟩
  have hsup_B_nn : 0 ≤ sSup ((fun y => dist B y ^ 2) '' S) :=
    le_trans (sq_nonneg (dist B A)) (le_csSup hbdd_B ⟨A, ⟨L.z0, hW_zero, (PS.g_zero hBusProp hA).symm⟩, rfl⟩)
  have hsup_A_le : sSup ((fun y => dist A y ^ 2) '' S) ≤ R_bound ^ 2 :=
    csSup_le (hS_ne.image _) (by rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hR w hw) 2)
  have hsq : dist A B ^ 2 ≤ R_bound ^ 2 := by linarith
  nlinarith [dist_nonneg (x := A) (y := B)]

private lemma X_r_nonempty (hBusProp : BusPropType F) (r : ℝ) : (PS.X_r hBusProp r).Nonempty := by
  obtain ⟨B, hB, _⟩ := PS.exists_mem_Xr_close hBusProp r (PS.x_mem_X_hull L.z0) L.D (le_of_lt L.hD)
    (fun w _ => PS.dist_le_scale_on_X_hull hBusProp _ (PS.x_mem_X_hull L.z0) _ (PS.g_mem hBusProp w (PS.x_mem_X_hull L.z0)))
  exact ⟨B, hB⟩

/-- Nearest-point projection of `x_0` onto `X_r`. -/
private noncomputable def proj_Xr (hBusProp : BusPropType F) (r : ℝ) : PS.X₀.carrier :=
  letI : SquaredMidpointSpace PS.X₀.carrier := spectralSpace_squaredMidpoint hBusProp PS.X₀
  ((squared_midpoint_consequences.2.1 PS.X₀.carrier).2.2.2
    (PS.X_r hBusProp r) (PS.X_r_nonempty hBusProp r) (PS.X_r_isClosed hBusProp r)
    (PS.X_r_seg_convex hBusProp r) (PS.x L.z0)).choose

private lemma proj_Xr_mem (hBusProp : BusPropType F) (r : ℝ) : PS.proj_Xr hBusProp r ∈ PS.X_r hBusProp r := by
  let : SquaredMidpointSpace PS.X₀.carrier := spectralSpace_squaredMidpoint hBusProp PS.X₀
  exact ((squared_midpoint_consequences.2.1 PS.X₀.carrier).2.2.2
    (PS.X_r hBusProp r) (PS.X_r_nonempty hBusProp r) (PS.X_r_isClosed hBusProp r)
    (PS.X_r_seg_convex hBusProp r) (PS.x L.z0)).choose_spec.1.1

private lemma proj_Xr_spec (hBusProp : BusPropType F) (r : ℝ) {c : PS.X₀.carrier}
    (hc : c ∈ PS.X_r hBusProp r) :
    dist (PS.x L.z0) (PS.proj_Xr hBusProp r) ^ 2 + dist (PS.proj_Xr hBusProp r) c ^ 2 ≤
      dist (PS.x L.z0) c ^ 2 := by
  let : SquaredMidpointSpace PS.X₀.carrier := spectralSpace_squaredMidpoint hBusProp PS.X₀
  exact ((squared_midpoint_consequences.2.1 PS.X₀.carrier).2.2.2
    (PS.X_r hBusProp r) (PS.X_r_nonempty hBusProp r) (PS.X_r_isClosed hBusProp r)
    (PS.X_r_seg_convex hBusProp r) (PS.x L.z0)).choose_spec.1.2 c hc

private lemma proj_Xr_le (hBusProp : BusPropType F) (r : ℝ) {c : PS.X₀.carrier}
    (hc : c ∈ PS.X_r hBusProp r) :
    dist (PS.x L.z0) (PS.proj_Xr hBusProp r) ≤ dist (PS.x L.z0) c := by
  have h := PS.proj_Xr_spec hBusProp r hc
  nlinarith [sq_nonneg (dist (PS.proj_Xr hBusProp r) c),
    dist_nonneg (x := PS.x L.z0) (y := PS.proj_Xr hBusProp r),
    dist_nonneg (x := PS.x L.z0) (y := c)]

private lemma proj_Xr_γ_inv (hBusProp : BusPropType F) (r : ℝ) (π : Equiv.Perm ℕ) :
    PS.γ hBusProp π (PS.proj_Xr hBusProp r) = PS.proj_Xr hBusProp r := by
  have hmem := PS.X_r_γ_inv hBusProp r π (PS.proj_Xr_mem hBusProp r)
  have hspec := PS.proj_Xr_spec hBusProp r hmem
  have hd : dist (PS.x L.z0) (PS.γ hBusProp π (PS.proj_Xr hBusProp r)) =
      dist (PS.x L.z0) (PS.proj_Xr hBusProp r) :=
    calc dist (PS.x L.z0) (PS.γ hBusProp π (PS.proj_Xr hBusProp r))
        = dist (PS.γ hBusProp π (PS.x L.z0)) (PS.γ hBusProp π (PS.proj_Xr hBusProp r)) := by rw [PS.γ_x_z0 hBusProp π]
      _ = dist (PS.x L.z0) (PS.proj_Xr hBusProp r) := PS.γ_dist hBusProp π (PS.x_mem_X_hull L.z0) (PS.proj_Xr_mem hBusProp r).1
  rw [hd] at hspec
  exact (dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := PS.proj_Xr hBusProp r) (y := PS.γ hBusProp π (PS.proj_Xr hBusProp r))]) dist_nonneg)).symm

/-- Distance function `Φ(r) = d(x_0, X_r)`. -/
private noncomputable def Φ (hBusProp : BusPropType F) (r : ℝ) : ℝ :=
  dist (PS.x L.z0) (PS.proj_Xr hBusProp r)

private lemma Φ_nonneg (hBusProp : BusPropType F) (r : ℝ) : 0 ≤ PS.Φ hBusProp r := dist_nonneg

private lemma Φ_antitone (hBusProp : BusPropType F) {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    PS.Φ hBusProp r₂ ≤ PS.Φ hBusProp r₁ :=
  PS.proj_Xr_le hBusProp r₂ (PS.X_r_mono hBusProp hle (PS.proj_Xr_mem hBusProp r₁))

private lemma Φ_sub_le (hBusProp : BusPropType F) {r_a r_b : ℝ} (ha : 0 < r_a) (hab : r_a ≤ r_b) :
    PS.Φ hBusProp r_a - PS.Φ hBusProp r_b ≤ (2 * L.D / r_a) * (r_b - r_a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let A_b := PS.proj_Xr hBusProp r_b
  have hAb_Xr : A_b ∈ PS.X_r hBusProp r_b := PS.proj_Xr_mem hBusProp r_b
  have hAb_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A_b = A_b := PS.proj_Xr_γ_inv hBusProp r_b
  have hbound_rat : ∀ (q_a q_b : ℚ), 0 < q_a → (q_a : ℝ) < r_a → r_b < (q_b : ℝ) →
      PS.Φ hBusProp r_a - PS.Φ hBusProp r_b ≤ (2 * L.D / (q_a : ℝ)) * ((q_b : ℝ) - (q_a : ℝ)) := by
    intro q_a q_b hqa_pos hqa_lt hqb_gt
    have hqb_pos : 0 < q_b := by
      have : (0 : ℝ) < (q_b : ℝ) := by linarith
      exact_mod_cast this
    have hqb_zero : PS.dis hBusProp A_b q_b hqb_pos = 0 := by
      dsimp only [dis]
      have hfix := hAb_Xr.2 ⟨tPowK F q_b * L.uVar 0, L.tPow_uVar_mem_J q_b hqb_pos 0⟩ (fun q hq => by
        rw [L.ν_tPow_uVar] at hq
        have : q = q_b := (WithTop.coe_inj.mp hq).symm
        subst this; exact le_of_lt hqb_gt)
      rw [hfix, dist_self]
    have hconv := PS.dis_convex hBusProp hAb_Xr.1 hAb_γ (q₁ := q_a / 2) (q₂ := q_a) (q₃ := q_b)
      (by linarith) (by linarith) (by exact_mod_cast (by linarith : (q_a : ℝ) < (q_b : ℝ)))
    rw [hqb_zero, sub_zero] at hconv
    have hqa_r : (0 : ℝ) < (q_a : ℝ) := by exact_mod_cast hqa_pos
    have hqba_r : (0 : ℝ) < (q_b : ℝ) - (q_a : ℝ) := by linarith
    have hcast_half : ((q_a / 2 : ℚ) : ℝ) = (q_a : ℝ) / 2 := by push_cast; ring
    rw [hcast_half] at hconv
    have hdis_bd : PS.dis hBusProp A_b q_a hqa_pos ≤ (2 * L.D / (q_a : ℝ)) * ((q_b : ℝ) - (q_a : ℝ)) := by
      have h1 : (PS.dis hBusProp A_b (q_a / 2) (by linarith) - PS.dis hBusProp A_b q_a hqa_pos) /
            ((q_a : ℝ) - (q_a : ℝ) / 2) ≤ 2 * L.D / (q_a : ℝ) := by
        have hnum : PS.dis hBusProp A_b (q_a / 2) (by linarith) - PS.dis hBusProp A_b q_a hqa_pos ≤ L.D := by
          linarith [PS.dis_le_scale hBusProp hAb_Xr.1 (q_a / 2) (by linarith), PS.dis_nonneg hBusProp A_b q_a hqa_pos]
        have hden : (q_a : ℝ) - (q_a : ℝ) / 2 = (q_a : ℝ) / 2 := by ring
        rw [hden, div_div_eq_mul_div, mul_comm _ 2]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hqa_r)
      have h2 := le_trans hconv h1
      exact (div_le_iff₀ hqba_r).mp h2
    obtain ⟨B, hB_Xr, hAB⟩ := PS.exists_mem_Xr_close hBusProp r_a hAb_Xr.1 (PS.dis hBusProp A_b q_a hqa_pos)
      (PS.dis_nonneg hBusProp A_b q_a hqa_pos) (fun w hw => by
        refine PS.dist_le_dis hBusProp hAb_Xr.1 hAb_γ q_a hqa_pos w ?_
        rcases eq_or_ne w.1 0 with h0 | hne
        · rw [h0, L.ν_zero]; exact le_top
        · obtain ⟨qw, hqw⟩ := L.V.ν_eq_coe_of_ne_zero hne
          change L.ν w.1 = ↑qw at hqw; rw [hqw]
          exact WithTop.coe_le_coe.mpr (by exact_mod_cast le_of_lt (lt_of_lt_of_le hqa_lt (hw qw hqw))))
    have hΦa : PS.Φ hBusProp r_a ≤ dist (PS.x L.z0) B := PS.proj_Xr_le hBusProp r_a hB_Xr
    have htri := dist_triangle (PS.x L.z0) A_b B
    dsimp only [Φ] at hΦa ⊢
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < L.D := L.hD
  let M : ℝ := 2 * L.D * (4 / r_a + 2 * (r_b - r_a) / (r_a ^ 2)) + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (r_a / 2) (ε / M)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hε hM)
  obtain ⟨q_a, hqa_lo, hqa_hi⟩ := exists_rat_btwn (show r_a - δ < r_a by linarith)
  obtain ⟨q_b, hqb_lo, hqb_hi⟩ := exists_rat_btwn (show r_b < r_b + δ by linarith)
  have hqa_half : r_a / 2 < (q_a : ℝ) := by have := min_le_left (r_a / 2) (ε / M); linarith
  have hqa_pos : 0 < q_a := by exact_mod_cast (show (0 : ℝ) < (q_a : ℝ) by linarith)
  have hbd := hbound_rat q_a q_b hqa_pos hqa_hi hqb_lo
  have hdiff : (2 * L.D / (q_a : ℝ)) * ((q_b : ℝ) - (q_a : ℝ)) -
      (2 * L.D / r_a) * (r_b - r_a) ≤ ε := by
    have hqa_pos_r : (0 : ℝ) < (q_a : ℝ) := by linarith
    have halg : (2 * L.D / (q_a : ℝ)) * ((q_b : ℝ) - (q_a : ℝ)) - (2 * L.D / r_a) * (r_b - r_a) =
        2 * L.D * ((((q_b : ℝ) - (q_a : ℝ)) - (r_b - r_a)) / (q_a : ℝ) +
          (r_b - r_a) * (r_a - (q_a : ℝ)) / ((q_a : ℝ) * r_a)) := by
      field_simp [ne_of_gt hqa_pos_r, ne_of_gt ha]; ring
    rw [halg]
    have h1 : (((q_b : ℝ) - (q_a : ℝ)) - (r_b - r_a)) / (q_a : ℝ) ≤ (2 * δ) / (r_a / 2) := by
      have hnum : ((q_b : ℝ) - (q_a : ℝ)) - (r_b - r_a) ≤ 2 * δ := by linarith
      calc _ ≤ (2 * δ) / (q_a : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hqa_pos_r)
        _ ≤ (2 * δ) / (r_a / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) (le_of_lt hqa_half)
    have h2 : (r_b - r_a) * (r_a - (q_a : ℝ)) / ((q_a : ℝ) * r_a) ≤ (r_b - r_a) * δ / ((r_a / 2) * r_a) := by
      have hnum : (r_b - r_a) * (r_a - (q_a : ℝ)) ≤ (r_b - r_a) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
      calc _ ≤ (r_b - r_a) * δ / ((q_a : ℝ) * r_a) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (r_b - r_a) * δ / ((r_a / 2) * r_a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right (le_of_lt hqa_half) (le_of_lt ha))
    have h3 : (2 * δ) / (r_a / 2) + (r_b - r_a) * δ / ((r_a / 2) * r_a) =
        δ * (4 / r_a + 2 * (r_b - r_a) / r_a ^ 2) := by
      field_simp [ne_of_gt ha]; ring
    have hδ_le : δ ≤ ε / M := min_le_right _ _
    have h4 : 2 * L.D * (δ * (4 / r_a + 2 * (r_b - r_a) / r_a ^ 2)) ≤ δ * M := by
      have hleM : 2 * L.D * (4 / r_a + 2 * (r_b - r_a) / r_a ^ 2) ≤ M := by
        dsimp only [M]; linarith
      have := mul_le_mul_of_nonneg_left hleM (le_of_lt hδ)
      linarith only [this]
    have h5 : δ * M ≤ ε := (le_div_iff₀ hM).mp hδ_le
    have hsum12 := add_le_add h1 h2
    rw [h3] at hsum12
    have h6 := mul_le_mul_of_nonneg_left hsum12 (by linarith only [hD] : 0 ≤ 2 * L.D)
    linarith only [h6, h4, h5]
  linarith

private lemma Φ_continuousOn (hBusProp : BusPropType F) :
    ContinuousOn (PS.Φ hBusProp) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  change 0 < r₀ at hr₀
  let L_lip : ℝ := 4 * L.D / r₀ + 1
  have hL : 0 < L_lip := by have := L.hD; positivity
  refine ⟨min (r₀ / 2) (ε / L_lip), lt_min (by linarith) (div_pos hε hL), fun r hr hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hδ1 : |r - r₀| < r₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδ2 : |r - r₀| < ε / L_lip := lt_of_lt_of_le hdist (min_le_right _ _)
  have hr_half : r₀ / 2 < r := by linarith [(abs_lt.mp hδ1).1]
  rcases le_total r r₀ with hle | hle
  · have hnn : 0 ≤ PS.Φ hBusProp r - PS.Φ hBusProp r₀ := sub_nonneg.mpr (PS.Φ_antitone hBusProp hle)
    have hup := PS.Φ_sub_le hBusProp hr hle
    have hcoef : 2 * L.D / r ≤ 4 * L.D / r₀ := by
      calc 2 * L.D / r ≤ 2 * L.D / (r₀ / 2) :=
            div_le_div_of_nonneg_left (by linarith [L.hD]) (by linarith) (le_of_lt hr_half)
        _ = 4 * L.D / r₀ := by field_simp [ne_of_gt hr₀]; ring
    rw [abs_of_nonneg hnn]
    have h1 : (2 * L.D / r) * (r₀ - r) ≤ L_lip * |r - r₀| := by
      have habs : |r - r₀| = r₀ - r := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      exact mul_le_mul_of_nonneg_right (by dsimp only [L_lip]; linarith only [hcoef]) (sub_nonneg.mpr hle)
    have h2 : L_lip * |r - r₀| < ε := by
      have := (lt_div_iff₀ hL).mp hδ2; linarith
    linarith
  · have hnp : PS.Φ hBusProp r - PS.Φ hBusProp r₀ ≤ 0 := sub_nonpos.mpr (PS.Φ_antitone hBusProp hle)
    have hup := PS.Φ_sub_le hBusProp hr₀ hle
    rw [abs_of_nonpos hnp]
    have h1 : (2 * L.D / r₀) * (r - r₀) ≤ L_lip * |r - r₀| := by
      have habs : |r - r₀| = r - r₀ := abs_of_nonneg (by linarith)
      rw [habs]
      have hle_L : 2 * L.D / r₀ ≤ L_lip := by
        dsimp only [L_lip]
        have hpos : 0 < L.D / r₀ := div_pos L.hD hr₀
        have heq1 : 2 * L.D / r₀ = 2 * (L.D / r₀) := by ring
        have heq2 : 4 * L.D / r₀ = 4 * (L.D / r₀) := by ring
        linarith only [hpos, heq1, heq2]
      exact mul_le_mul_of_nonneg_right hle_L (sub_nonneg.mpr hle)
    have h2 : L_lip * |r - r₀| < ε := by
      have := (lt_div_iff₀ hL).mp hδ2; linarith
    linarith

/-- Extract the zoom basepoint `(r_1, r_*, k, A)` with `0 < r_1 < r_*`, `0 < k`, `A ∈ X_r r_*`
`γ`-invariant, and `dis_A(q) / (r_* - q) ↓ k` as `q ↑ r_*`. -/
private lemma exists_zoom_base (hBusProp : BusPropType F)
    (hne : ∃ z : L.JSub, PS.x z ≠ PS.x L.z0) :
    ∃ (r_1 r_star k : ℝ) (A : PS.X₀.carrier),
      0 < r_1 ∧ r_1 < r_star ∧ 0 < k ∧
      A ∈ PS.X_r hBusProp r_star ∧
      (∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A) ∧
      (∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star →
        k * (r_star - (q : ℝ)) ≤ PS.dis hBusProp A q hq) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star →
          PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ))) ∧
      (∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0) := by
  obtain ⟨z_bad, hz_ne⟩ := hne
  have hz_ne0 : z_bad.1 ≠ 0 := fun h0 => hz_ne (congrArg PS.x (Subtype.ext h0))
  obtain ⟨q_bad, hq_bad⟩ := L.V.ν_eq_coe_of_ne_zero hz_ne0
  change L.ν z_bad.1 = ↑q_bad at hq_bad
  have hq_pos : (0 : ℚ) < q_bad := WithTop.coe_lt_coe.mp (hq_bad ▸ z_bad.2.2)
  let r_1 : ℝ := (q_bad : ℝ) / 2
  have hr1_pos : 0 < r_1 := by
    dsimp only [r_1]
    have hqr : (0 : ℝ) < (q_bad : ℝ) := by exact_mod_cast hq_pos
    linarith
  have hΦ1_pos : 0 < PS.Φ hBusProp r_1 := by
    by_contra hle; push Not at hle
    have h0 : PS.Φ hBusProp r_1 = 0 := le_antisymm hle (PS.Φ_nonneg hBusProp r_1)
    have hp_eq : PS.proj_Xr hBusProp r_1 = PS.x L.z0 := (dist_eq_zero.mp h0).symm
    have hx0_Xr : PS.x L.z0 ∈ PS.X_r hBusProp r_1 := hp_eq ▸ PS.proj_Xr_mem hBusProp r_1
    have hfix := hx0_Xr.2 z_bad (fun q hq => by
      rw [hq_bad] at hq; have : q = q_bad := (WithTop.coe_inj.mp hq).symm
      subst this; dsimp only [r_1]
      have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      linarith)
    rw [PS.g_x hBusProp z_bad L.z0] at hfix
    have hsum : (⟨L.z0.1 + z_bad.1, L.J_add L.z0.2 z_bad.2⟩ : L.JSub) = z_bad :=
      Subtype.ext (zero_add z_bad.1)
    rw [hsum] at hfix; exact hz_ne hfix
  obtain ⟨R_cont, hR_cont⟩ := PS.hcont (PS.Φ hBusProp r_1 / 2) (by linarith)
  let r_2 : ℝ := max (r_1 + 1) (max (R_cont : ℝ) 1)
  have hr12 : r_1 < r_2 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hΦ2_le : PS.Φ hBusProp r_2 ≤ PS.Φ hBusProp r_1 / 2 := by
    obtain ⟨B, hB_Xr, hAB⟩ := PS.exists_mem_Xr_close hBusProp r_2 (PS.x_mem_X_hull L.z0)
      (PS.Φ hBusProp r_1 / 2) (by linarith) (fun w hw => by
        rw [PS.g_x hBusProp w L.z0]
        have hsum : (⟨L.z0.1 + w.1, L.J_add L.z0.2 w.2⟩ : L.JSub) = w := Subtype.ext (zero_add w.1)
        rw [hsum]
        refine hR_cont w ?_
        rcases eq_or_ne w.1 0 with h0 | hne0
        · rw [h0, L.ν_zero]; exact le_top
        · obtain ⟨qw, hqw⟩ := L.V.ν_eq_coe_of_ne_zero hne0
          change L.ν w.1 = ↑qw at hqw; rw [hqw]
          have h1 : (R_cont : ℝ) ≤ r_2 := le_trans (le_max_left _ _) (le_max_right _ _)
          exact WithTop.coe_le_coe.mpr (by exact_mod_cast le_trans h1 (hw qw hqw)))
    exact le_trans (PS.proj_Xr_le hBusProp r_2 hB_Xr) hAB
  let κ₀ : ℝ := (PS.Φ hBusProp r_1 - PS.Φ hBusProp r_2) / (2 * (r_2 - r_1))
  have hκ₀_pos : 0 < κ₀ := div_pos (by linarith) (by linarith)
  let g_opt : ℝ → ℝ := fun r => PS.Φ hBusProp r + κ₀ * r
  let S_opt : Set ℝ := { r | r ∈ Set.Icc r_1 r_2 ∧ g_opt r ≤ g_opt r_2 }
  have hS_ne : S_opt.Nonempty := ⟨r_2, ⟨le_of_lt hr12, le_refl r_2⟩, le_refl _⟩
  have hS_bdd : BddBelow S_opt := ⟨r_1, fun _ hr => hr.1.1⟩
  have hS_closed : IsClosed S_opt := by
    have hcont : ContinuousOn g_opt (Set.Icc r_1 r_2) :=
      ((PS.Φ_continuousOn hBusProp).mono fun _ hr => lt_of_lt_of_le hr1_pos hr.1).add
        (continuous_const.mul continuous_id).continuousOn
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let r_star : ℝ := sInf S_opt
  have hr_star_mem : r_star ∈ S_opt := hS_closed.csInf_mem hS_ne hS_bdd
  have hr1_lt_star : r_1 < r_star := by
    rcases eq_or_lt_of_le hr_star_mem.1.1 with heq | hlt
    · exfalso
      have h1 : g_opt r_1 ≤ g_opt r_2 := heq ▸ hr_star_mem.2
      have h2 : κ₀ * (r_2 - r_1) = (PS.Φ hBusProp r_1 - PS.Φ hBusProp r_2) / 2 := by
        dsimp only [κ₀]; field_simp [ne_of_gt (sub_pos.mpr hr12)]
      dsimp only [g_opt] at h1; linarith
    · exact hlt
  have hΦ_slope : ∀ r : ℝ, r_1 ≤ r → r < r_star → κ₀ * (r_star - r) ≤ PS.Φ hBusProp r - PS.Φ hBusProp r_star := by
    intro r hr1 hrlt
    have hnot : r ∉ S_opt := fun hm => not_lt_of_ge (csInf_le hS_bdd hm) hrlt
    have hgt : g_opt r_2 < g_opt r := by
      by_contra hle; push Not at hle
      exact hnot ⟨⟨hr1, le_trans (le_of_lt hrlt) hr_star_mem.1.2⟩, hle⟩
    have hstar_le : g_opt r_star ≤ g_opt r_2 := hr_star_mem.2
    dsimp only [g_opt] at hgt hstar_le; linarith
  let A := PS.proj_Xr hBusProp r_star
  have hA_Xr : A ∈ PS.X_r hBusProp r_star := PS.proj_Xr_mem hBusProp r_star
  have hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A := PS.proj_Xr_γ_inv hBusProp r_star
  have hdis_zero_ge : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0 := by
    intro q hq hge
    dsimp only [dis]
    have hfix := hA_Xr.2 ⟨tPowK F q * L.uVar 0, L.tPow_uVar_mem_J q hq 0⟩ (fun q' hq' => by
      rw [L.ν_tPow_uVar] at hq'; have : q' = q := (WithTop.coe_inj.mp hq').symm; subst this; exact hge)
    rw [hfix, dist_self]
  have hdis_ge_κ : ∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star →
      κ₀ ≤ PS.dis hBusProp A q hq / (r_star - (q : ℝ)) := by
    intro q hq hq1 hq2
    obtain ⟨B, hB_Xr, hAB⟩ := PS.exists_mem_Xr_close hBusProp (q : ℝ) hA_Xr.1 (PS.dis hBusProp A q hq)
      (PS.dis_nonneg hBusProp A q hq) (fun w hw => PS.dist_le_dis hBusProp hA_Xr.1 hA_γ q hq w (by
        rcases eq_or_ne w.1 0 with h0 | hne0
        · rw [h0, L.ν_zero]; exact le_top
        · obtain ⟨qw, hqw⟩ := L.V.ν_eq_coe_of_ne_zero hne0
          change L.ν w.1 = ↑qw at hqw; rw [hqw]
          exact WithTop.coe_le_coe.mpr (by exact_mod_cast hw qw hqw)))
    have hΦq : PS.Φ hBusProp (q : ℝ) ≤ PS.Φ hBusProp r_star + PS.dis hBusProp A q hq :=
      le_trans (PS.proj_Xr_le hBusProp (q : ℝ) hB_Xr) (by
        change dist (PS.x L.z0) B ≤ dist (PS.x L.z0) A + PS.dis hBusProp A q hq
        linarith [dist_triangle (PS.x L.z0) A B])
    have h1 := hΦ_slope (q : ℝ) (le_of_lt hq1) hq2
    exact (le_div_iff₀ (sub_pos.mpr hq2)).mpr (by linarith)
  -- Ratio `q ↦ dis_A(q) / (r_* - q)` is nonincreasing on `ℚ ∩ (0, r_*)`!
  have hratio_anti : ∀ {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂),
      q₁ < q₂ → (q₂ : ℝ) < r_star →
      PS.dis hBusProp A q₂ hq₂ / (r_star - (q₂ : ℝ)) ≤ PS.dis hBusProp A q₁ hq₁ / (r_star - (q₁ : ℝ)) := by
    intro q₁ q₂ hq₁ hq₂ h12 hq2_lt
    have haux : ∀ q₃ : ℚ, r_star < (q₃ : ℝ) →
        PS.dis hBusProp A q₂ hq₂ * ((q₃ : ℝ) - (q₁ : ℝ)) ≤
          PS.dis hBusProp A q₁ hq₁ * ((q₃ : ℝ) - (q₂ : ℝ)) := by
      intro q₃ hq3
      have h23 : q₂ < q₃ := by exact_mod_cast (lt_trans hq2_lt hq3)
      have hq3_pos : 0 < q₃ := lt_trans hq₂ h23
      have hconv := PS.dis_convex hBusProp hA_Xr.1 hA_γ hq₁ h12 h23
      rw [hdis_zero_ge q₃ hq3_pos (le_of_lt hq3), sub_zero] at hconv
      have hd32 : (0 : ℝ) < (q₃ : ℝ) - (q₂ : ℝ) := by exact_mod_cast sub_pos.mpr h23
      have hd21 : (0 : ℝ) < (q₂ : ℝ) - (q₁ : ℝ) := by exact_mod_cast sub_pos.mpr h12
      have hmul := (div_le_div_iff₀ hd32 hd21).mp hconv
      nlinarith
    have hmul_lim : PS.dis hBusProp A q₂ hq₂ * (r_star - (q₁ : ℝ)) ≤
        PS.dis hBusProp A q₁ hq₁ * (r_star - (q₂ : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let C := PS.dis hBusProp A q₁ hq₁ + PS.dis hBusProp A q₂ hq₂ + 1
      have hC : 0 < C := by linarith [PS.dis_nonneg hBusProp A q₁ hq₁, PS.dis_nonneg hBusProp A q₂ hq₂]
      obtain ⟨q₃, hq3_lo, hq3_hi⟩ := exists_rat_btwn (show r_star < r_star + ε / C by linarith [div_pos hε hC])
      have h1 := haux q₃ hq3_lo
      have h2 : PS.dis hBusProp A q₁ hq₁ * ((q₃ : ℝ) - r_star) ≤ ε := by
        have : (q₃ : ℝ) - r_star < ε / C := by linarith
        have : PS.dis hBusProp A q₁ hq₁ * ((q₃ : ℝ) - r_star) ≤ C * (ε / C) := by
          have := PS.dis_nonneg hBusProp A q₁ hq₁; have := PS.dis_nonneg hBusProp A q₂ hq₂; nlinarith
        rwa [mul_div_cancel₀ _ (ne_of_gt hC)] at this
      have h3 : PS.dis hBusProp A q₂ hq₂ * (r_star - (q₁ : ℝ)) ≤ PS.dis hBusProp A q₂ hq₂ * ((q₃ : ℝ) - (q₁ : ℝ)) := by
        have := PS.dis_nonneg hBusProp A q₂ hq₂; nlinarith
      linarith
    have h12_r : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr hmul_lim
  let Rset : Set ℝ := { y | ∃ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) ∧ (q : ℝ) < r_star ∧
    y = PS.dis hBusProp A q hq / (r_star - (q : ℝ)) }
  have hRset_ne : Rset.Nonempty := by
    obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn hr1_lt_star
    have hq₀_pos : 0 < q₀ := by exact_mod_cast (lt_trans hr1_pos hq₀1)
    exact ⟨_, q₀, hq₀_pos, hq₀1, hq₀2, rfl⟩
  have hRset_bdd : BddBelow Rset := ⟨κ₀, by rintro _ ⟨q, hq, h1, h2, rfl⟩; exact hdis_ge_κ q hq h1 h2⟩
  let k : ℝ := sInf Rset
  have hk_ge : κ₀ ≤ k := le_csInf hRset_ne (by rintro _ ⟨q, hq, h1, h2, rfl⟩; exact hdis_ge_κ q hq h1 h2)
  refine ⟨r_1, r_star, k, A, hr1_pos, hr1_lt_star, lt_of_lt_of_le hκ₀_pos hk_ge, hA_Xr, hA_γ, ?_, ?_, hdis_zero_ge⟩
  · intro q hq hq1 hq2
    have hle : k ≤ PS.dis hBusProp A q hq / (r_star - (q : ℝ)) :=
      csInf_le hRset_bdd ⟨q, hq, hq1, hq2, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hq2)).mp hle
  · intro ε hε
    obtain ⟨y, ⟨q₀, hq₀, hq₀1, hq₀2, rfl⟩, hy_lt⟩ := (csInf_lt_iff hRset_bdd hRset_ne).mp (by linarith : k < k + ε)
    refine ⟨r_star - (q₀ : ℝ), sub_pos.mpr hq₀2, fun q hq hq_lo hq_hi => ?_⟩
    have hq0_lt : q₀ < q := by exact_mod_cast (by linarith : (q₀ : ℝ) < (q : ℝ))
    have hle := le_trans (hratio_anti hq₀ hq hq0_lt hq_hi) (le_of_lt hy_lt)
    exact (div_le_iff₀ (sub_pos.mpr hq_hi)).mp hle

end PinningSpace

/-- Packaged ultrametric leaf space output from Step 1 zoom-in. -/
private structure TreeSpace {F : Type} [Field F] [Infinite F] (L : LaurentCtx F) where
  X : SpectralSpace F
  Λ : L.K0Sub → X.carrier
  hshift : ∀ (w : L.K0Sub) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, L.K0_add (zs i).2 w.2⟩)).eval T =
      (X.price hr (Λ ∘ zs)).eval T
  hperm : ∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X.price hr (fun i => Λ ⟨L.σ_K (LaurentCtx.liftPerm π) (zs i).1, L.K0_perm π (zs i).2⟩)).eval T =
      (X.price hr (Λ ∘ zs)).eval T
  hdist_uVar : ∀ (q : ℚ) (u : ℕ),
    dist (Λ L.k0Zero) (Λ ⟨tPowK F q * L.uVar u, L.K0_mul (L.K0_tPow q) (L.K0_uVar u)⟩) =
      2 * max 0 (1 - (q : ℝ))
  hdist_le : ∀ (z₁ z₂ : L.K0Sub) (q : ℚ), (q : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1) →
    dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))
  hstar : ∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
    ∀ (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ)
      (hab : ∀ i, a i ∈ L.K0 ∧ b_dir i ∈ L.K0),
      (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i) →
      0 < r_inf →
      ∀ (u : ℕ), u ∉ S_var →
      let evalΛ (c : FieldK F) (hc : c ∈ L.K0) : ℝ :=
        (X.price hr (fun i => Λ ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hc)⟩)).eval T
      (∀ c : FieldK F, ∀ hcO : c ∈ L.O0, evalΛ c hcO.1 ≤ evalΛ (L.uVar u) (L.K0_uVar u)) ∧
      evalΛ (L.uVar u) (L.K0_uVar u) ≤
        evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) ∧
      (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ) (hc_O : ∀ j, c j ∈ L.O0),
        (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
        (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
        (∀ j, 0 < r_j j) →
          ∑ j : Fin k, (evalΛ (L.uVar u) (L.K0_uVar u) -
              evalΛ (c j + tPowK F (r_j j) * L.uVar u)
                (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow (r_j j)) (L.K0_uVar u)))) / (r_j j : ℝ) ≤
            (evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) -
              evalΛ (L.uVar u) (L.K0_uVar u)) / (r_inf : ℝ))


/-- Case `q > 1` of `zoom_dis_tendsto`: eventually `r_n m + q/n > r_*`, so `dis = 0`. -/
private lemma zoom_dis_tendsto_gt {F : Type} [Field F] [Infinite F]
    {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star)
    (hdis_zero : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0)
    (N₀ : ℕ) (r_n : ℕ → ℚ)
    (hr_n : ∀ m : ℕ, let n : ℝ := ((m + N₀ : ℕ) : ℝ);
      |(r_n m : ℝ) - (r_star - 1 / n)| ≤ 1 / n ^ 2)
    (q : ℚ) (hq_gt : (1 : ℝ) < (q : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      dist (let n := m + N₀
        if h : 0 < r_n m + q / (n : ℚ) then
          (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) h
        else 0) (2 * max 0 (1 - (q : ℝ))) < ε := by
  have hcast_s : ∀ m : ℕ, ((r_n m + q / ((m + N₀ : ℕ) : ℚ) : ℚ) : ℝ) =
      (r_n m : ℝ) + (q : ℝ) / ((m + N₀ : ℕ) : ℝ) := fun m => by push_cast; rfl
  rw [max_eq_left (by linarith : 1 - (q : ℝ) ≤ 0), mul_zero]
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ((q : ℝ) - 1))
  refine ⟨M, fun m hm => ?_⟩
  set n : ℕ := m + N₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) / ((q : ℝ) - 1) > 0 := div_pos zero_lt_one (sub_pos.mpr hq_gt)
    have hM_le : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
    linarith
  have hM_lt : 1 / ((q : ℝ) - 1) < (n : ℝ) := by
    have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
    linarith
  have h1 : 1 / (n : ℝ) < (q : ℝ) - 1 := by
    have hmul := (div_lt_iff₀ (sub_pos.mpr hq_gt)).mp hM_lt
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  have h2 := (abs_le.mp (hr_n m)).1
  have hs_gt : r_star < ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by
    rw [hcast_s]
    have hdiv : 1 / (n : ℝ) ^ 2 < ((q : ℝ) - 1) / (n : ℝ) := by
      rw [sq, ← div_div]; exact div_lt_div_of_pos_right h1 hn_pos
    have : ((q : ℝ) - 1) / (n : ℝ) = (q : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by ring
    linarith
  have hs_pos : 0 < r_n m + q / (n : ℚ) := by exact_mod_cast (lt_trans (lt_trans hr1_pos hr1_lt) hs_gt)
  dsimp only; rw [dif_pos hs_pos, hdis_zero _ hs_pos (le_of_lt hs_gt), mul_zero, dist_self]; exact hε

/-- Case `q = 1` of `zoom_dis_tendsto`: `r_* - (r_n m + 1/n) ≤ 1/n^2`, so `λ_n * dis ≤ 2(k+1)/(k n) → 0`. -/
private lemma zoom_dis_tendsto_eq {F : Type} [Field F] [Infinite F]
    {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star) (hk_pos : 0 < k)
    (hdis_hi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star →
        PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ)))
    (hdis_zero : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ)
    (hr_n : ∀ m : ℕ, let n : ℝ := ((m + N₀ : ℕ) : ℝ);
      |(r_n m : ℝ) - (r_star - 1 / n)| ≤ 1 / n ^ 2)
    (q : ℚ) (hq_eq : (1 : ℝ) = (q : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      dist (let n := m + N₀
        if h : 0 < r_n m + q / (n : ℚ) then
          (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) h
        else 0) (2 * max 0 (1 - (q : ℝ))) < ε := by
  have hcast_s : ∀ m : ℕ, ((r_n m + q / ((m + N₀ : ℕ) : ℚ) : ℚ) : ℝ) =
      (r_n m : ℝ) + (q : ℝ) / ((m + N₀ : ℕ) : ℝ) := fun m => by push_cast; rfl
  rw [← hq_eq, sub_self, max_self, mul_zero]
  obtain ⟨δ₁, hδ₁, hhi₁⟩ := hdis_hi 1 zero_lt_one
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / min δ₁ (r_star - r_1))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * (k + 1) / (k * ε))
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  set n : ℕ := m + N₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmin_pos : 0 < min δ₁ (r_star - r_1) := lt_min hδ₁ (sub_pos.mpr hr1_lt)
  have hn_gt1 : 1 / min δ₁ (r_star - r_1) < (n : ℝ) := by
    have : (M₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) hm) (Nat.le_add_right m N₀)
    linarith
  have hinv_lt : 1 / (n : ℝ) ^ 2 < min δ₁ (r_star - r_1) := by
    have h1 : 1 / (n : ℝ) < min δ₁ (r_star - r_1) :=
      (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hmin_pos).mp hn_gt1])
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by rw [sq]; exact le_mul_of_one_le_left (le_of_lt hn_pos) hn_ge1)
    linarith
  have habs := abs_le.mp (hr_n m)
  have hs_eq : ((r_n m + q / (n : ℚ) : ℚ) : ℝ) = (r_n m : ℝ) + 1 / (n : ℝ) := by
    rw [hcast_s, ← hq_eq]
  have hs_lo : r_star - min δ₁ (r_star - r_1) < ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by
    rw [hs_eq]; linarith
  have hs_pos : 0 < r_n m + q / (n : ℚ) := by
    have : r_1 < ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by linarith [min_le_right δ₁ (r_star - r_1)]
    exact_mod_cast (lt_trans hr1_pos this)
  dsimp only; rw [dif_pos hs_pos]
  rcases le_or_gt r_star ((r_n m + q / (n : ℚ) : ℚ) : ℝ) with hge | hlt
  · rw [hdis_zero _ hs_pos hge, mul_zero, dist_self]; exact hε
  · have hdis_bd : PS.dis hBusProp A (r_n m + q / (n : ℚ)) hs_pos ≤ (k + 1) * (1 / (n : ℝ) ^ 2) := by
      have h1 := hhi₁ (r_n m + q / (n : ℚ)) hs_pos (by linarith [min_le_left δ₁ (r_star - r_1)]) hlt
      have h2 : r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by rw [hs_eq]; linarith only [habs.1]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith only [hk_pos]))
    have hval_nn : 0 ≤ (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) hs_pos :=
      mul_nonneg (by positivity) (PS.dis_nonneg hBusProp A _ hs_pos)
    have hval_le : (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) hs_pos ≤
        2 * (k + 1) / (k * (n : ℝ)) := by
      calc _ ≤ (2 * (n : ℝ) / k) * ((k + 1) * (1 / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdis_bd (by positivity)
        _ = 2 * (k + 1) / (k * (n : ℝ)) := by field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
    have hn_gt2 : 2 * (k + 1) / (k * ε) < (n : ℝ) := by
      have : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) hm) (Nat.le_add_right m N₀)
      linarith
    have hval_lt : 2 * (k + 1) / (k * (n : ℝ)) < ε := by
      have hmul := (div_lt_iff₀ (mul_pos hk_pos hε)).mp hn_gt2
      exact (div_lt_iff₀ (mul_pos hk_pos hn_pos)).mpr (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]; linarith

/-- Case `q < 1` of `zoom_dis_tendsto`: `c = 1 - q > 0`, `λ_n * dis → 2 c`. -/
private lemma zoom_dis_tendsto_lt {F : Type} [Field F] [Infinite F]
    {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star) (hk_pos : 0 < k)
    (hdis_lo : ∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star →
      k * (r_star - (q : ℝ)) ≤ PS.dis hBusProp A q hq)
    (hdis_hi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star →
        PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ)))
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ)
    (hr_n : ∀ m : ℕ, let n : ℝ := ((m + N₀ : ℕ) : ℝ);
      |(r_n m : ℝ) - (r_star - 1 / n)| ≤ 1 / n ^ 2)
    (q : ℚ) (hq_lt : (q : ℝ) < (1 : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      dist (let n := m + N₀
        if h : 0 < r_n m + q / (n : ℚ) then
          (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) h
        else 0) (2 * max 0 (1 - (q : ℝ))) < ε := by
  have hcast_s : ∀ m : ℕ, ((r_n m + q / ((m + N₀ : ℕ) : ℚ) : ℚ) : ℝ) =
      (r_n m : ℝ) + (q : ℝ) / ((m + N₀ : ℕ) : ℝ) := fun m => by push_cast; rfl
  let c : ℝ := 1 - (q : ℝ)
  have hc_pos : 0 < c := sub_pos.mpr hq_lt
  rw [max_eq_right (le_of_lt hc_pos)]
  let ε' : ℝ := ε * k / (4 * c + 4)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hhi⟩ := hdis_hi ε' hε'_pos
  let δ' : ℝ := min δ (r_star - r_1)
  have hδ'_pos : 0 < δ' := lt_min hδ (sub_pos.mpr hr1_lt)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 / c)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * c / δ')
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (4 * (1 + ε' / k) / ε)
  refine ⟨max M₁ (max M₂ M₃), fun m hm => ?_⟩
  set n : ℕ := m + N₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : 2 / c < (n : ℝ) := by
    have : (M₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) hm) (Nat.le_add_right m N₀)
    linarith
  have hn_gt2 : 2 * c / δ' < (n : ℝ) := by
    have : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm) (Nat.le_add_right m N₀)
    linarith
  have hn_gt3 : 4 * (1 + ε' / k) / ε < (n : ℝ) := by
    have : (M₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm) (Nat.le_add_right m N₀)
    linarith
  have h1n2_lt : 1 / (n : ℝ) ^ 2 < c / (2 * (n : ℝ)) := by
    have h1 : 2 < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hn_gt1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_right h1 hn_pos
    have heq : (n : ℝ) * c * (n : ℝ) = c * (n : ℝ) ^ 2 := by ring
    linarith only [this, heq]
  have h2cn_lt : 2 * c / (n : ℝ) < δ' := by
    have h1 : 2 * c < (n : ℝ) * δ' := (div_lt_iff₀ hδ'_pos).mp hn_gt2
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  have habs := abs_le.mp (hr_n m)
  have hgap_lo : c / (n : ℝ) - 1 / (n : ℝ) ^ 2 ≤ r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by
    rw [hcast_s]; dsimp only [c]; rw [sub_div]; linarith
  have hgap_hi : r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ) ≤ c / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
    rw [hcast_s]; dsimp only [c]; rw [sub_div]; linarith
  have hgap_pos : 0 < r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by
    have hcn : c / (2 * (n : ℝ)) < c / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn_pos]
      have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
      linarith only [hcn_pos]
    linarith only [hgap_lo, h1n2_lt, hcn]
  have hgap_lt_δ' : r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ) < δ' := by
    have : c / (n : ℝ) + c / (2 * (n : ℝ)) < 2 * c / (n : ℝ) := by
      have : 0 < c / (2 * (n : ℝ)) := by positivity
      have : c / (n : ℝ) = 2 * (c / (2 * (n : ℝ))) := by ring
      have : 2 * c / (n : ℝ) = 4 * (c / (2 * (n : ℝ))) := by ring
      linarith
    linarith
  have hs_lt_star : ((r_n m + q / (n : ℚ) : ℚ) : ℝ) < r_star := by linarith
  have hs_gt_r1 : r_1 < ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by linarith [min_le_right δ (r_star - r_1)]
  have hs_gt_δ : r_star - δ < ((r_n m + q / (n : ℚ) : ℚ) : ℝ) := by linarith [min_le_left δ (r_star - r_1)]
  have hs_pos : 0 < r_n m + q / (n : ℚ) := by exact_mod_cast (lt_trans hr1_pos hs_gt_r1)
  dsimp only; rw [dif_pos hs_pos]
  have hlo := hdis_lo _ hs_pos hs_gt_r1 hs_lt_star
  have hhi' := hhi _ hs_pos hs_gt_δ hs_lt_star
  have hlow_bd : 2 * c - 2 / (n : ℝ) ≤ (2 * (n : ℝ) / k) * PS.dis hBusProp A _ hs_pos := by
    calc 2 * c - 2 / (n : ℝ)
        = (2 * (n : ℝ) / k) * (k * (c / (n : ℝ) - 1 / (n : ℝ) ^ 2)) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
      _ ≤ (2 * (n : ℝ) / k) * (k * (r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_lo (le_of_lt hk_pos)) (by positivity)
      _ ≤ (2 * (n : ℝ) / k) * PS.dis hBusProp A _ hs_pos :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  have hhigh_bd : (2 * (n : ℝ) / k) * PS.dis hBusProp A _ hs_pos ≤
      2 * c + 2 * c * (ε' / k) + 2 * (1 + ε' / k) / (n : ℝ) := by
    calc (2 * (n : ℝ) / k) * PS.dis hBusProp A _ hs_pos
        ≤ (2 * (n : ℝ) / k) * ((k + ε') * (r_star - ((r_n m + q / (n : ℚ) : ℚ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hhi' (by positivity)
      _ ≤ (2 * (n : ℝ) / k) * ((k + ε') * (c / (n : ℝ) + 1 / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_hi (by positivity)) (by positivity)
      _ = 2 * c + 2 * c * (ε' / k) + 2 * (1 + ε' / k) / (n : ℝ) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
  have hterm1 : 2 * c * (ε' / k) < ε / 2 := by
    have heq : 2 * c * (ε' / k) = ε * (2 * c) / (4 * c + 4) := by
      dsimp only [ε']; field_simp [ne_of_gt hk_pos, ne_of_gt (by linarith only [hc_pos] : 0 < 4 * c + 4)]
    rw [heq, div_lt_div_iff₀ (by linarith only [hc_pos]) two_pos]
    have heq2 : ε * (2 * c) * 2 = ε * (4 * c) := by ring
    have hlt2 : ε * (4 * c) < ε * (4 * c + 4) := mul_lt_mul_of_pos_left (by linarith) hε
    linarith only [heq2, hlt2]
  have hterm2 : 2 * (1 + ε' / k) / (n : ℝ) < ε / 2 := by
    have h1 : 4 * (1 + ε' / k) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt3
    rw [div_lt_div_iff₀ hn_pos two_pos]; linarith
  have hterm3 : 2 / (n : ℝ) < ε := by
    have hpos : 0 < ε' / k := by positivity
    have h1 : 2 / (n : ℝ) ≤ 2 * (1 + ε' / k) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Rescaled displacement limit `λ_n * dis_A(r_n + q / n) → 2 * max 0 (1 - q)`. -/
private lemma zoom_dis_tendsto {F : Type} [Field F] [Infinite F]
    {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star) (hk_pos : 0 < k)
    (hdis_lo : ∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star →
      k * (r_star - (q : ℝ)) ≤ PS.dis hBusProp A q hq)
    (hdis_hi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star →
        PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ)))
    (hdis_zero : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ)
    (hr_n : ∀ m : ℕ, let n : ℝ := ((m + N₀ : ℕ) : ℝ);
      |(r_n m : ℝ) - (r_star - 1 / n)| ≤ 1 / n ^ 2)
    (q : ℚ) :
    Tendsto (fun m : ℕ =>
      let n := m + N₀
      if h : 0 < r_n m + q / (n : ℚ) then
        (2 * (n : ℝ) / k) * PS.dis hBusProp A (r_n m + q / (n : ℚ)) h
      else 0) atTop (𝓝 (2 * max 0 (1 - (q : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases lt_trichotomy (1 : ℝ) (q : ℝ) with hq_gt | hq_eq | hq_lt
  · exact zoom_dis_tendsto_gt PS hBusProp hr1_pos hr1_lt hdis_zero N₀ r_n hr_n q hq_gt ε hε
  · exact zoom_dis_tendsto_eq PS hBusProp hr1_pos hr1_lt hk_pos hdis_hi hdis_zero N₀ hN₀ r_n hr_n q hq_eq ε hε
  · exact zoom_dis_tendsto_lt PS hBusProp hr1_pos hr1_lt hk_pos hdis_lo hdis_hi N₀ hN₀ r_n hr_n q hq_lt ε hε

/-- Helper: prove `TreeSpace.hstar` from the ultralimit characterization. -/
private lemma zoom_hstar {F : Type} [Field F] [Infinite F] {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hk_pos : 0 < k)
    (hA_hull : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ) (hr_n_gt : ∀ m : ℕ, r_1 < (r_n m : ℝ))
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (X_tree : SpectralSpace F) (Λ : L.K0Sub → X_tree.carrier)
    (ι_safe : ℕ → L.K0Sub → L.JSub)
    (hι_ev : ∀ z : L.K0Sub, ∀ᶠ m in atTop,
      (ι_safe m z).1 = tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1)
    (htend : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => (2 * ((m + N₀ : ℕ) : ℝ) / k) *
        (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T)
        𝒰 (𝓝 ((X_tree.price hr (Λ ∘ zs)).eval T)))
    {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r) (hT : T.t ≠ 0)
    (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ)
    (hab : ∀ i, a i ∈ L.K0 ∧ b_dir i ∈ L.K0)
    (hab_supp : ∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i)
    (hr_inf : 0 < r_inf) (u : ℕ) (hu_not : u ∉ S_var) :
    let evalΛ (c : FieldK F) (hc : c ∈ L.K0) : ℝ :=
      (X_tree.price hr (fun i => Λ ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hc)⟩)).eval T
    (∀ c : FieldK F, ∀ hcO : c ∈ L.O0, evalΛ c hcO.1 ≤ evalΛ (L.uVar u) (L.K0_uVar u)) ∧
    evalΛ (L.uVar u) (L.K0_uVar u) ≤
      evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) ∧
    (∀ (k_e : ℕ) (c : Fin k_e → FieldK F) (r_j : Fin k_e → ℚ) (hc_O : ∀ j, c j ∈ L.O0),
      (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
      (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
      (∀ j, 0 < r_j j) →
        ∑ j : Fin k_e, (evalΛ (L.uVar u) (L.K0_uVar u) -
            evalΛ (c j + tPowK F (r_j j) * L.uVar u)
              (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow (r_j j)) (L.K0_uVar u)))) / (r_j j : ℝ) ≤
          (evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) -
            evalΛ (L.uVar u) (L.K0_uVar u)) / (r_inf : ℝ)) := by
  intro evalΛ
  -- Helper: eventually `tPowK (r_n m) * thetaK (m + N₀) x` has `ν > s_0` for any `s_0 < r_1`
  have hν_gt : ∀ (x : FieldK F) (s₀ : ℚ), (s₀ : ℝ) < r_1 →
      ∀ᶠ m in atTop, (s₀ : WithTop ℚ) < L.ν (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) x) := by
    intro x s₀ hs₀
    rcases eq_or_ne x 0 with rfl | hx
    · refine Eventually.of_forall fun m => ?_
      rw [map_zero, mul_zero, L.ν_zero]; exact WithTop.coe_lt_top _
    · obtain ⟨qx, hqx⟩ := L.V.ν_eq_coe_of_ne_zero hx
      obtain ⟨M, hM⟩ := exists_nat_gt (|(qx : ℝ)| / (r_1 - (s₀ : ℝ)))
      rw [Filter.eventually_atTop]
      refine ⟨M, fun m hm => ?_⟩
      set n : ℕ := m + N₀
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [L.ν_mul, L.ν_tPow, L.ν_thetaK n (by omega) x qx hqx, ← WithTop.coe_add]
      apply WithTop.coe_lt_coe.mpr
      have hM_lt : |(qx : ℝ)| / (r_1 - (s₀ : ℝ)) < (n : ℝ) := by
        have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
        linarith
      have hdiv : |(qx : ℝ)| / (n : ℝ) < r_1 - (s₀ : ℝ) :=
        (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hs₀)).mp hM_lt])
      have hq_lo : -((r_1 - (s₀ : ℝ))) < (qx : ℝ) / (n : ℝ) := by
        have := (abs_lt.mp (show |(qx : ℝ) / (n : ℝ)| < r_1 - (s₀ : ℝ) by
          rw [abs_div, abs_of_pos hn_pos]; exact hdiv)).1
        exact this
      have : (s₀ : ℝ) < (r_n m : ℝ) + (qx : ℝ) / (n : ℝ) := by linarith [hr_n_gt m]
      exact_mod_cast this
  have hmem_J : ∀ (x : FieldK F), x ∈ L.K0 →
      ∀ᶠ m in atTop, tPowK F (r_n m) * thetaK F (m + N₀) (by omega) x ∈ L.J := fun x hx =>
    (hν_gt x 0 (by simpa using hr1_pos)).mono fun m hm =>
      ⟨L.K0_mul (L.K0_tPow _) (L.K0_theta _ _ hx), hm⟩
  -- For `b_dir i`, eventually `(r_inf / n) < ν(t^{r_n m} θ_n(b_dir i))`
  have hinf_lt_ev : ∀ i : Fin r, ∀ᶠ m in atTop,
      ((r_inf / ((m + N₀ : ℕ) : ℚ) : ℚ) : WithTop ℚ) <
        L.ν (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)) := by
    intro i
    obtain ⟨s₀, hs₀_pos, hs₀_lt⟩ := exists_rat_btwn hr1_pos
    have h1 := hν_gt (b_dir i) s₀ hs₀_lt
    obtain ⟨M, hM⟩ := exists_nat_gt ((r_inf : ℝ) / (s₀ : ℝ))
    have h2 : ∀ᶠ m in atTop, r_inf / ((m + N₀ : ℕ) : ℚ) < s₀ := by
      rw [Filter.eventually_atTop]; refine ⟨M, fun m hm => ?_⟩
      have hn_pos : (0 : ℝ) < ((m + N₀ : ℕ) : ℝ) := by positivity
      have hlt : (r_inf : ℝ) / (s₀ : ℝ) < ((m + N₀ : ℕ) : ℝ) := by
        have : (M : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
        linarith
      have : (r_inf : ℝ) / ((m + N₀ : ℕ) : ℝ) < (s₀ : ℝ) :=
        (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hs₀_pos).mp hlt])
      exact_mod_cast this
    exact (h1.and h2).mono fun m ⟨h1m, h2m⟩ => lt_trans (WithTop.coe_lt_coe.mpr h2m) h1m
  -- Common eventually-good predicate at index `m`
  have hgood_base : ∀ᶠ m in atTop,
      (∀ i : Fin r, tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i) ∈ L.J ∧
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i) ∈ L.J) ∧
      (∀ i : Fin r, ((r_inf / ((m + N₀ : ℕ) : ℚ) : ℚ) : WithTop ℚ) <
        L.ν (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i))) ∧
      (∀ i : Fin r, (ι_safe m ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩).1 =
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i + b_dir i * L.uVar u)) ∧
      (∀ i : Fin r, (ι_safe m ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩).1 =
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i + b_dir i * (tPowK F (-r_inf) * L.uVar u))) := by
    have h1 : ∀ᶠ m in atTop, ∀ i : Fin r,
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i) ∈ L.J ∧
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i) ∈ L.J :=
      Filter.eventually_all.mpr fun i => (hmem_J (a i) (hab i).1).and (hmem_J (b_dir i) (hab i).2)
    have h2 : ∀ᶠ m in atTop, ∀ i : Fin r,
        ((r_inf / ((m + N₀ : ℕ) : ℚ) : ℚ) : WithTop ℚ) <
          L.ν (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)) :=
      Filter.eventually_all.mpr hinf_lt_ev
    have h3 : ∀ᶠ m in atTop, ∀ i : Fin r,
        (ι_safe m ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩).1 =
          tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i + b_dir i * L.uVar u) :=
      Filter.eventually_all.mpr fun i => hι_ev _
    have h4 : ∀ᶠ m in atTop, ∀ i : Fin r,
        (ι_safe m ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩).1 =
          tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i + b_dir i * (tPowK F (-r_inf) * L.uVar u)) :=
      Filter.eventually_all.mpr fun i => hι_ev _
    exact h1.and (h2.and (h3.and h4))
  -- Algebraic identity: `t^{r_n} θ_n(a + b c) = t^{r_n} θ_n(a) + (t^{r_n} θ_n(b)) * θ_n(c)`
  have halg : ∀ (m : ℕ) (i : Fin r) (c : FieldK F),
      tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i + b_dir i * c) =
        (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i)) +
        (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)) * thetaK F (m + N₀) (by omega) c := fun m i c => by
    rw [map_add, map_mul]; ring
  have hθ_O0 : ∀ (m : ℕ) (c : FieldK F), c ∈ L.O0 → thetaK F (m + N₀) (by omega) c ∈ L.O0 := fun m c hc => by
    refine ⟨L.K0_theta _ _ hc.1, ?_⟩
    rcases eq_or_ne c 0 with rfl | hne
    · rw [map_zero, L.ν_zero]; exact le_top
    · obtain ⟨qc, hqc⟩ := L.V.ν_eq_coe_of_ne_zero hne
      rw [L.ν_thetaK _ _ c qc hqc]
      have hqc_nn : (0 : ℚ) ≤ qc := WithTop.coe_le_coe.mp (hqc ▸ hc.2)
      exact WithTop.coe_le_coe.mpr (div_nonneg hqc_nn (by positivity))
  have hθ_uVar : ∀ m : ℕ, thetaK F (m + N₀) (by omega) (L.uVar u) = L.uVar u := fun m => thetaK_varU _ _ _
  have hθ_inf : ∀ m : ℕ, thetaK F (m + N₀) (by omega) (tPowK F (-r_inf) * L.uVar u) =
      tPowK F (-(r_inf / ((m + N₀ : ℕ) : ℚ))) * L.uVar u := fun m => by
    rw [map_mul, thetaK_tPow, hθ_uVar, neg_div]
  have hsupp_m : ∀ (m : ℕ) (i : Fin r) (π : Equiv.Perm (Option ℕ)), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i)) =
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i) ∧
      L.σ_K π (tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)) =
        tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i) := fun m i π hπ => by
    have hs := hab_supp i π hπ
    exact ⟨by rw [map_mul, L.σ_tPow, L.σ_K_comm_thetaK, hs.1],
           by rw [map_mul, L.σ_tPow, L.σ_K_comm_thetaK, hs.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `O_0`-max
    intro c hcO
    let z_c : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hcO.1)⟩
    let z_u : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩
    have htc := htend hr z_c T hT
    have htu := htend hr z_u T hT
    have hev_c : ∀ᶠ m in atTop, ∀ i : Fin r,
        (ι_safe m (z_c i)).1 = tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (z_c i).1 :=
      Filter.eventually_all.mpr fun i => hι_ev (z_c i)
    have hle_ev : ∀ᶠ m in atTop,
        (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_c i)) A)).eval T ≤
        (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T := by
      refine (hgood_base.and hev_c).mono fun m ⟨⟨habJ, hinf_lt, hiu, hiinf⟩, hic⟩ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let am : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i)
      let bm : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)
      have hu_J : ∀ i, am i + bm i * L.uVar u ∈ L.J := fun i => by
        rw [← hθ_uVar m, ← halg m i, ← hiu i]; exact (ι_safe m (z_u i)).2
      have hinf_J : ∀ i, am i + bm i * (tPowK F (-(r_inf / ((m + N₀ : ℕ) : ℚ))) * L.uVar u) ∈ L.J := fun i => by
        rw [← hθ_inf m, ← halg m i, ← hiinf i]; exact (ι_safe m _).2
      have hc_J : ∀ i, am i + bm i * thetaK F (m + N₀) (by omega) c ∈ L.J := fun i => by
        rw [← halg m i, ← hic i]; exact (ι_safe m (z_c i)).2
      have hst := (PS.star_at_γ_inv hBusProp A hA_hull hA_γ hr T hT am bm S_var
        (r_inf / ((m + N₀ : ℕ) : ℚ)) habJ (hsupp_m m) (div_pos hr_inf (by positivity))
        hinf_lt u hu_not hu_J hinf_J).1 (thetaK F (m + N₀) (by omega) c) (hθ_O0 m c hcO) hc_J
      have heq_c : (fun i => PS.g hBusProp (ι_safe m (z_c i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * thetaK F (m + N₀) (by omega) c, hc_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hic i, halg m i])
      have heq_u : (fun i => PS.g hBusProp (ι_safe m (z_u i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * L.uVar u, hu_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hiu i, halg m i, hθ_uVar m])
      rw [heq_c, heq_u]; exact hst
    exact le_of_tendsto_of_tendsto htc htu (h𝒰 hle_ev)
  · -- Part 2: outer lower bound
    let z_u : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩
    let z_inf : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
      L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩
    have htu := htend hr z_u T hT
    have htinf := htend hr z_inf T hT
    have hle_ev : ∀ᶠ m in atTop,
        (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T ≤
        (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A)).eval T := by
      refine hgood_base.mono fun m ⟨habJ, hinf_lt, hiu, hiinf⟩ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let am : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (a i)
      let bm : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (b_dir i)
      have hu_J : ∀ i, am i + bm i * L.uVar u ∈ L.J := fun i => by
        rw [← hθ_uVar m, ← halg m i, ← hiu i]; exact (ι_safe m (z_u i)).2
      have hinf_J : ∀ i, am i + bm i * (tPowK F (-(r_inf / ((m + N₀ : ℕ) : ℚ))) * L.uVar u) ∈ L.J := fun i => by
        rw [← hθ_inf m, ← halg m i, ← hiinf i]; exact (ι_safe m (z_inf i)).2
      have hst := (PS.star_at_γ_inv hBusProp A hA_hull hA_γ hr T hT am bm S_var
        (r_inf / ((m + N₀ : ℕ) : ℚ)) habJ (hsupp_m m) (div_pos hr_inf (by positivity))
        hinf_lt u hu_not hu_J hinf_J).2.1
      have heq_u : (fun i => PS.g hBusProp (ι_safe m (z_u i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * L.uVar u, hu_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hiu i, halg m i, hθ_uVar m])
      have heq_inf : (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * (tPowK F (-(r_inf / ((m + N₀ : ℕ) : ℚ))) * L.uVar u), hinf_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hiinf i, halg m i, hθ_inf m])
      rw [heq_u, heq_inf]; exact hst
    exact le_of_tendsto_of_tendsto htu htinf (h𝒰 hle_ev)
  · -- Part 3: `(eq:star)`
    intro k_e c r_j hc_O hc_supp hc_sep hr_j
    let z_u : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩
    let z_inf : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
      L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩
    let z_j (j : Fin k_e) : Fin r → L.K0Sub := fun i =>
      ⟨a i + b_dir i * (c j + tPowK F (r_j j) * L.uVar u),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩
    have htu := htend hr z_u T hT
    have htinf := htend hr z_inf T hT
    have htj : ∀ j : Fin k_e, Tendsto (fun m : ℕ => (2 * ((m + N₀ : ℕ) : ℝ) / k) *
        (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_j j i)) A)).eval T)
        𝒰 (𝓝 ((X_tree.price hr (Λ ∘ z_j j)).eval T)) := fun j => htend hr (z_j j) T hT
    have hL_tend : Tendsto (fun m : ℕ =>
        ∑ j : Fin k_e, ((2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T -
          (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_j j i)) A)).eval T) / (r_j j : ℝ))
        𝒰 (𝓝 (∑ j : Fin k_e, (evalΛ (L.uVar u) (L.K0_uVar u) -
          evalΛ (c j + tPowK F (r_j j) * L.uVar u) (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))) / (r_j j : ℝ))) :=
      tendsto_finsetSum _ fun j _ => ((htu.sub (htj j)).div_const (r_j j : ℝ))
    have hR_tend : Tendsto (fun m : ℕ =>
        ((2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A)).eval T -
          (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T) / (r_inf : ℝ))
        𝒰 (𝓝 ((evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)) -
          evalΛ (L.uVar u) (L.K0_uVar u)) / (r_inf : ℝ))) :=
      (htinf.sub htu).div_const (r_inf : ℝ)
    have hev_j : ∀ᶠ m in atTop, ∀ (j : Fin k_e) (i : Fin r),
        (ι_safe m (z_j j i)).1 = tPowK F (r_n m) * thetaK F (m + N₀) (by omega) (z_j j i).1 :=
      Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun i => hι_ev (z_j j i)
    have hle_ev : ∀ᶠ m in atTop,
        ∑ j : Fin k_e, ((2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T -
          (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_j j i)) A)).eval T) / (r_j j : ℝ) ≤
        ((2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A)).eval T -
          (2 * ((m + N₀ : ℕ) : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T) / (r_inf : ℝ) := by
      refine (hgood_base.and hev_j).mono fun m ⟨⟨habJ, hinf_lt, hiu, hiinf⟩, hij⟩ => ?_
      set n : ℕ := m + N₀
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let am : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F n (by omega) (a i)
      let bm : Fin r → FieldK F := fun i => tPowK F (r_n m) * thetaK F n (by omega) (b_dir i)
      have hu_J : ∀ i, am i + bm i * L.uVar u ∈ L.J := fun i => by
        rw [← hθ_uVar m, ← halg m i, ← hiu i]; exact (ι_safe m (z_u i)).2
      have hinf_J : ∀ i, am i + bm i * (tPowK F (-(r_inf / (n : ℚ))) * L.uVar u) ∈ L.J := fun i => by
        rw [← hθ_inf m, ← halg m i, ← hiinf i]; exact (ι_safe m (z_inf i)).2
      have hθ_cj : ∀ j : Fin k_e, thetaK F n (by omega) (c j + tPowK F (r_j j) * L.uVar u) =
          thetaK F n (by omega) (c j) + tPowK F (r_j j / (n : ℚ)) * L.uVar u := fun j => by
        rw [map_add, map_mul, thetaK_tPow, hθ_uVar]
      have hcj_J : ∀ j i, am i + bm i * (thetaK F n (by omega) (c j) + tPowK F (r_j j / (n : ℚ)) * L.uVar u) ∈ L.J := fun j i => by
        rw [← hθ_cj j, ← halg m i, ← hij j i]; exact (ι_safe m (z_j j i)).2
      have hst := (PS.star_at_γ_inv hBusProp A hA_hull hA_γ hr T hT am bm S_var
        (r_inf / (n : ℚ)) habJ (hsupp_m m) (div_pos hr_inf (by positivity))
        hinf_lt u hu_not hu_J hinf_J).2.2 k_e (fun j => thetaK F n (by omega) (c j))
        (fun j => r_j j / (n : ℚ)) (fun j => hθ_O0 m (c j) (hc_O j))
        (fun j π hπ => by rw [L.σ_K_comm_thetaK, hc_supp j π hπ])
        (fun i j hij' => by
          rw [← map_sub]; have := L.ν_thetaK n (by omega) (c i - c j) 0 (hc_sep i j hij')
          simpa using this)
        (fun j => div_pos (hr_j j) (by positivity)) hcj_J
      have heq_u : (fun i => PS.g hBusProp (ι_safe m (z_u i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * L.uVar u, hu_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hiu i, halg m i, hθ_uVar m])
      have heq_inf : (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * (tPowK F (-(r_inf / (n : ℚ))) * L.uVar u), hinf_J i⟩ A :=
        funext fun i => by congr 1; exact Subtype.ext (by rw [hiinf i, halg m i, hθ_inf m])
      have heq_j : ∀ j, (fun i => PS.g hBusProp (ι_safe m (z_j j i)) A) =
          fun i => PS.g hBusProp ⟨am i + bm i * (thetaK F n (by omega) (c j) + tPowK F (r_j j / (n : ℚ)) * L.uVar u), hcj_J j i⟩ A :=
        fun j => funext fun i => by congr 1; exact Subtype.ext (by rw [hij j i, halg m i, hθ_cj j])
      -- Multiply `hst` by `2 / k > 0`! Notice `(P / (r_j / n)) * (2 / k) = ((2 n / k) * P) / r_j`!
      have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (2 : ℝ) / k)
      rw [Finset.mul_sum] at hmul
      have halg_div : ∀ (x y r₀ : ℝ), r₀ ≠ 0 →
          (2 / k) * ((x - y) / (r₀ / (n : ℝ))) = ((2 * (n : ℝ) / k) * x - (2 * (n : ℝ) / k) * y) / r₀ := fun x y r₀ hr₀ => by
        field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos, hr₀]
      have hL_eq : (∑ j : Fin k_e, (2 / k) *
          (((PS.X₀.price hr (fun i => PS.g hBusProp ⟨am i + bm i * L.uVar u, hu_J i⟩ A)).eval T -
            (PS.X₀.price hr (fun i => PS.g hBusProp ⟨am i + bm i * (thetaK F n (by omega) (c j) + tPowK F (r_j j / (n : ℚ)) * L.uVar u), hcj_J j i⟩ A)).eval T) /
            ((r_j j / (n : ℚ) : ℚ) : ℝ))) =
          ∑ j : Fin k_e, ((2 * (n : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T -
            (2 * (n : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_j j i)) A)).eval T) / (r_j j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [heq_u, heq_j j]; push_cast
        exact halg_div _ _ _ (by exact_mod_cast (hr_j j).ne')
      have hR_eq : (2 / k) * (((PS.X₀.price hr (fun i => PS.g hBusProp ⟨am i + bm i * (tPowK F (-(r_inf / (n : ℚ))) * L.uVar u), hinf_J i⟩ A)).eval T -
            (PS.X₀.price hr (fun i => PS.g hBusProp ⟨am i + bm i * L.uVar u, hu_J i⟩ A)).eval T) / ((r_inf / (n : ℚ) : ℚ) : ℝ)) =
          ((2 * (n : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_inf i)) A)).eval T -
            (2 * (n : ℝ) / k) * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (z_u i)) A)).eval T) / (r_inf : ℝ) := by
        rw [heq_u, heq_inf]; push_cast
        exact halg_div _ _ _ (by exact_mod_cast hr_inf.ne')
      rw [hL_eq, hR_eq] at hmul; exact hmul
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (h𝒰 hle_ev)

/-- Uniform scale bound along the rescaled zoom sequence in Step 1. -/
private lemma zoom_scale_bdd {F : Type} [Field F] [Infinite F] {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star) (hk_pos : 0 < k)
    (hA_X : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    (hdis_lo : ∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star → k * (r_star - (q : ℝ)) ≤ PS.dis hBusProp A q hq)
    (hdis_hi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star → PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ)))
    (hdis_zero : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ)
    (hr_n_abs : ∀ m : ℕ, |(r_n m : ℝ) - (r_star - 1 / ((m + N₀ : ℕ) : ℝ))| ≤ 1 / ((m + N₀ : ℕ) : ℝ) ^ 2)
    (ι_safe : ℕ → L.K0Sub → L.JSub)
    (hι_ev_mem : ∀ z : L.K0Sub, ∀ᶠ m in atTop, tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1 ∈ L.J)
    (hι_ev : ∀ z : L.K0Sub, ∀ᶠ m in atTop, (ι_safe m z).1 = tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1)
    {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ,
      ((PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).rescale
        (2 * ((m + N₀ : ℕ) : ℝ) / k) (by positivity)).scale ≤ M := by
  let ι_raw (m : ℕ) (z : L.K0Sub) : FieldK F := tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1
  let lam_n (m : ℕ) : ℝ := 2 * ((m + N₀ : ℕ) : ℝ) / k
  have hlam_pos : ∀ m : ℕ, 0 < lam_n m := fun m => by dsimp only [lam_n]; positivity
  let P_seq (m : ℕ) : Price F r hr :=
    (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).rescale (lam_n m) (hlam_pos m)
  have hpair_bdd : ∀ z₁ z₂ : L.K0Sub, ∃ M_p : ℝ, 0 ≤ M_p ∧ ∀ᶠ m in atTop,
      lam_n m * dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A) ≤ M_p := by
    intro z₁ z₂
    rcases eq_or_ne (z₁.1 - z₂.1) 0 with h0 | hne0
    · refine ⟨0, le_refl 0, ((hι_ev z₁).and (hι_ev z₂)).mono fun m _ => ?_⟩
      have hzeq : z₁ = z₂ := Subtype.ext (sub_eq_zero.mp h0)
      rw [hzeq, dist_self, mul_zero]
    · obtain ⟨qd, hqd⟩ := L.V.ν_eq_coe_of_ne_zero hne0
      have htend := zoom_dis_tendsto PS hBusProp hr1_pos hr1_lt hk_pos hdis_lo hdis_hi hdis_zero
        N₀ hN₀ r_n hr_n_abs qd
      have hbd_ev : ∀ᶠ m in atTop,
          (if h : 0 < r_n m + qd / ((m + N₀ : ℕ) : ℚ) then
            lam_n m * PS.dis hBusProp A (r_n m + qd / ((m + N₀ : ℕ) : ℚ)) h else 0) ≤
          2 * max 0 (1 - (qd : ℝ)) + 1 := by
        rw [Metric.tendsto_atTop] at htend
        obtain ⟨M₁, hM₁⟩ := htend 1 zero_lt_one
        rw [Filter.eventually_atTop]; refine ⟨M₁, fun m hm => ?_⟩
        have := (abs_lt.mp (by rw [← Real.dist_eq]; exact hM₁ m hm)).2; linarith
      have hdiff_ev := hι_ev_mem ⟨z₁.1 - z₂.1, L.K0_sub z₁.2 z₂.2⟩
      refine ⟨2 * max 0 (1 - (qd : ℝ)) + 1, by linarith [le_max_left (0 : ℝ) (1 - (qd : ℝ))], ?_⟩
      refine ((hι_ev z₁).and ((hι_ev z₂).and (hdiff_ev.and hbd_ev))).mono fun m ⟨h1, h2, hdiff, hbd⟩ => ?_
      set n : ℕ := m + N₀
      have hν_diff : L.ν (ι_raw m ⟨z₁.1 - z₂.1, L.K0_sub z₁.2 z₂.2⟩) = ↑(r_n m + qd / (n : ℚ)) := by
        dsimp only [ι_raw]; rw [L.ν_mul, L.ν_tPow, L.ν_thetaK n (by omega) _ qd hqd, ← WithTop.coe_add]
      have hpos_s : 0 < r_n m + qd / (n : ℚ) := WithTop.coe_lt_coe.mp (hν_diff ▸ hdiff.2)
      rw [dif_pos hpos_s] at hbd
      let wdiff : L.JSub := ⟨ι_raw m ⟨z₁.1 - z₂.1, L.K0_sub z₁.2 z₂.2⟩, hdiff⟩
      have hsum_w : (⟨(ι_safe m z₂).1 + wdiff.1, L.J_add (ι_safe m z₂).2 wdiff.2⟩ : L.JSub) = ι_safe m z₁ :=
        Subtype.ext (by dsimp only [wdiff, ι_raw] at h1 h2 ⊢; rw [h1, h2, map_sub]; ring)
      have hdist_eq : dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A) =
          dist A (PS.g hBusProp wdiff A) := by
        rw [← hsum_w, ← PS.g_add hBusProp (ι_safe m z₂) wdiff hA_X,
          PS.g_dist hBusProp (ι_safe m z₂) (PS.g_mem hBusProp _ hA_X) hA_X, dist_comm]
      rw [hdist_eq]
      exact le_trans (mul_le_mul_of_nonneg_left
        (PS.dist_le_dis hBusProp hA_X hA_γ _ hpos_s wdiff (le_of_eq hν_diff.symm))
        (le_of_lt (hlam_pos m))) hbd
  choose Mp hMp_nn hMp_ev using fun i : Fin r => hpair_bdd (zs ⟨0, by omega⟩) (zs i)
  have hall_ev : ∀ᶠ m in atTop, ∀ i : Fin r,
      lam_n m * dist (PS.g hBusProp (ι_safe m (zs ⟨0, by omega⟩)) A) (PS.g hBusProp (ι_safe m (zs i)) A) ≤ Mp i :=
    Filter.eventually_all.mpr hMp_ev
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨M₀, hM₀⟩ := hall_ev
  let M_tail : ℝ := ∑ i : Fin r, Mp i
  let M_tot : ℝ := M_tail + ∑ m ∈ Finset.range M₀, (P_seq m).scale
  have hsc_nn : ∀ m : ℕ, 0 ≤ (P_seq m).scale := fun m => (price_basics.1 F hr (P_seq m)).1
  refine ⟨M_tot, add_nonneg (Finset.sum_nonneg fun i _ => hMp_nn i) (Finset.sum_nonneg fun m _ => hsc_nn m), fun m => ?_⟩
  by_cases hm : m < M₀
  · have h1 : (P_seq m).scale ≤ ∑ j ∈ Finset.range M₀, (P_seq j).scale :=
      Finset.single_le_sum (fun j _ => hsc_nn j) (Finset.mem_range.mpr hm)
    have h2 : 0 ≤ M_tail := Finset.sum_nonneg fun i _ => hMp_nn i
    dsimp only [M_tot]; linarith
  · have hle_sum : (P_seq m).scale ≤ ∑ i : Fin r, (P_seq m).dist ⟨0, by omega⟩ i :=
      price_scale_le_sum_dist hr (P_seq m)
    have hdist_sc : ∀ i : Fin r, (P_seq m).dist ⟨0, by omega⟩ i =
        lam_n m * dist (PS.g hBusProp (ι_safe m (zs ⟨0, by omega⟩)) A) (PS.g hBusProp (ι_safe m (zs i)) A) := fun i => by
      have h1 := (price_basics.2.2.1 F hr (P_seq m)).2.2.2.2.2 ⟨0, by omega⟩ i 2 (by omega)
      have h2 := (price_basics.2.2.2.2.2.2.2.1 F hr (PS.X₀.price hr (fun j => PS.g hBusProp (ι_safe m (zs j)) A))
        (lam_n m) (hlam_pos m) (edgeObj F r ⟨0, by omega⟩ i 2)).2
      have h3 := (price_basics.2.2.1 F hr (PS.X₀.price hr (fun j => PS.g hBusProp (ι_safe m (zs j)) A))).2.2.2.2.2 ⟨0, by omega⟩ i 2 (by omega)
      rw [PS.X₀.price_edge] at h3
      change (P_seq m).eval _ = lam_n m * _ at h2
      rw [h1, h3, Nat.cast_ofNat] at h2
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      exact mul_right_cancel₀ hlog2 (by rw [mul_assoc]; exact h2)
    have hsc_le : (P_seq m).scale ≤ M_tail :=
      le_trans hle_sum (Finset.sum_le_sum fun i _ => by rw [hdist_sc i]; exact hM₀ m (Nat.le_of_not_lt hm) i)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M₀, (P_seq j).scale := Finset.sum_nonneg fun j _ => hsc_nn j
    dsimp only [M_tot]; linarith

/-- Upper distance bound `d(Λ_{z₁}, Λ_{z₂}) ≤ 2 max 0 (1 - q)` along the zoom sequence. -/
private lemma zoom_dist_le {F : Type} [Field F] [Infinite F] {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    {r_1 r_star k : ℝ} {A : PS.X₀.carrier}
    (hr1_pos : 0 < r_1) (hr1_lt : r_1 < r_star) (hk_pos : 0 < k)
    (hA_X : A ∈ PS.X_hull) (hA_γ : ∀ π : Equiv.Perm ℕ, PS.γ hBusProp π A = A)
    (hdis_lo : ∀ (q : ℚ) (hq : 0 < q), r_1 < (q : ℝ) → (q : ℝ) < r_star → k * (r_star - (q : ℝ)) ≤ PS.dis hBusProp A q hq)
    (hdis_hi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℚ) (hq : 0 < q), r_star - δ < (q : ℝ) → (q : ℝ) < r_star → PS.dis hBusProp A q hq ≤ (k + ε) * (r_star - (q : ℝ)))
    (hdis_zero : ∀ (q : ℚ) (hq : 0 < q), r_star ≤ (q : ℝ) → PS.dis hBusProp A q hq = 0)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (r_n : ℕ → ℚ)
    (hr_n_abs : ∀ m : ℕ, |(r_n m : ℝ) - (r_star - 1 / ((m + N₀ : ℕ) : ℝ))| ≤ 1 / ((m + N₀ : ℕ) : ℝ) ^ 2)
    (hr_n_gt : ∀ m : ℕ, r_1 < (r_n m : ℝ))
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (X_tree : SpectralSpace F) (Λ : L.K0Sub → X_tree.carrier)
    (ι_safe : ℕ → L.K0Sub → L.JSub)
    (hι_ev_mem : ∀ z : L.K0Sub, ∀ᶠ m in atTop, tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1 ∈ L.J)
    (hι_ev : ∀ z : L.K0Sub, ∀ᶠ m in atTop, (ι_safe m z).1 = tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1)
    (hdist_tend : ∀ z₁ z₂ : L.K0Sub,
      Tendsto (fun m : ℕ => (2 * ((m + N₀ : ℕ) : ℝ) / k) * dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A))
        𝒰 (𝓝 (dist (Λ z₁) (Λ z₂))))
    (z₁ z₂ : L.K0Sub) (q : ℚ) (hq : (q : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1)) :
    dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ)) := by
  let ι_raw (m : ℕ) (z : L.K0Sub) : FieldK F := tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1
  let lam_n (m : ℕ) : ℝ := 2 * ((m + N₀ : ℕ) : ℝ) / k
  have hlam_pos : ∀ m : ℕ, 0 < lam_n m := fun m => by dsimp only [lam_n]; positivity
  have ht1 := hdist_tend z₁ z₂
  have ht2 := (zoom_dis_tendsto PS hBusProp hr1_pos hr1_lt hk_pos hdis_lo hdis_hi hdis_zero
    N₀ hN₀ r_n hr_n_abs q).mono_left h𝒰
  have hdiff_ev := hι_ev_mem ⟨z₁.1 - z₂.1, L.K0_sub z₁.2 z₂.2⟩
  have hpos_ev : ∀ᶠ m in atTop, 0 < r_n m + q / ((m + N₀ : ℕ) : ℚ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (|(q : ℝ)| / r_1)
    rw [Filter.eventually_atTop]; refine ⟨M, fun m hm => ?_⟩
    set n : ℕ := m + N₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt : |(q : ℝ)| / r_1 < (n : ℝ) := by
      have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
      linarith
    have hdiv : |(q : ℝ)| / (n : ℝ) < r_1 := (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hr1_pos).mp hlt])
    have hlo := (abs_lt.mp (show |(q : ℝ) / (n : ℝ)| < r_1 by rw [abs_div, abs_of_pos hn_pos]; exact hdiv)).1
    exact_mod_cast (show (0 : ℝ) < (r_n m : ℝ) + (q : ℝ) / (n : ℝ) by linarith [hr_n_gt m])
  have hle_ev : ∀ᶠ m in atTop,
      lam_n m * dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A) ≤
      if h : 0 < r_n m + q / ((m + N₀ : ℕ) : ℚ) then
        lam_n m * PS.dis hBusProp A (r_n m + q / ((m + N₀ : ℕ) : ℚ)) h
      else 0 := by
    refine ((hι_ev z₁).and ((hι_ev z₂).and (hdiff_ev.and hpos_ev))).mono fun m ⟨h1, h2, hdiff, hpos⟩ => ?_
    set n : ℕ := m + N₀
    rw [dif_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hlam_pos m))
    let wdiff : L.JSub := ⟨ι_raw m ⟨z₁.1 - z₂.1, L.K0_sub z₁.2 z₂.2⟩, hdiff⟩
    have hsum_w : (⟨(ι_safe m z₂).1 + wdiff.1, L.J_add (ι_safe m z₂).2 wdiff.2⟩ : L.JSub) = ι_safe m z₁ :=
      Subtype.ext (by dsimp only [wdiff, ι_raw] at h1 h2 ⊢; rw [h1, h2, map_sub]; ring)
    have hdist_eq : dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A) =
        dist A (PS.g hBusProp wdiff A) := by
      rw [← hsum_w, ← PS.g_add hBusProp (ι_safe m z₂) wdiff hA_X,
        PS.g_dist hBusProp (ι_safe m z₂) (PS.g_mem hBusProp _ hA_X) hA_X, dist_comm]
    rw [hdist_eq]
    refine PS.dist_le_dis hBusProp hA_X hA_γ _ hpos wdiff ?_
    rcases eq_or_ne (z₁.1 - z₂.1) 0 with hz0 | hzne
    · dsimp only [wdiff, ι_raw]; rw [hz0, map_zero, mul_zero, L.ν_zero]; exact le_top
    · obtain ⟨qd, hqd⟩ := L.V.ν_eq_coe_of_ne_zero hzne
      dsimp only [wdiff, ι_raw]; rw [L.ν_mul, L.ν_tPow, L.ν_thetaK n (by omega) _ qd hqd, ← WithTop.coe_add]
      have hqle : q ≤ qd := WithTop.coe_le_coe.mp (hqd ▸ hq)
      exact WithTop.coe_le_coe.mpr (add_le_add (le_refl (r_n m)) (div_le_div_of_nonneg_right hqle (Nat.cast_nonneg n)))
  exact le_of_tendsto_of_tendsto ht1 ht2 (h𝒰 hle_ev)

/-- **Step 1 (Ultrametric zoom-in):** Assuming `∃ z ∈ J, x_z ≠ x_0`, construct `TreeSpace L`. -/
private lemma PinningSpace.exists_treeSpace {F : Type} [Field F] [Infinite F] {L : LaurentCtx F} (PS : PinningSpace L) (hBusProp : BusPropType F)
    (hne : ∃ z : L.JSub, PS.x z ≠ PS.x L.z0) : Nonempty (TreeSpace L) := by
  obtain ⟨r_1, r_star, k, A, hr1_pos, hr1_lt, hk_pos, hA_Xr, hA_γ, hdis_lo, hdis_hi, hdis_zero⟩ :=
    PS.exists_zoom_base hBusProp hne
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / (r_star - r_1))
  let N₀ : ℕ := max 4 N₁
  have hN₀ : 4 ≤ N₀ := le_max_left _ _
  have hr_n_ex : ∀ m : ℕ, ∃ q : ℚ,
      r_star - 1 / ((m + N₀ : ℕ) : ℝ) - 1 / ((m + N₀ : ℕ) : ℝ) ^ 2 < (q : ℝ) ∧
      (q : ℝ) < r_star - 1 / ((m + N₀ : ℕ) : ℝ) + 1 / ((m + N₀ : ℕ) : ℝ) ^ 2 := fun m => by
    have hn_pos : (0 : ℝ) < ((m + N₀ : ℕ) : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < 1 / ((m + N₀ : ℕ) : ℝ) ^ 2 := by positivity
    exact exists_rat_btwn (by linarith)
  choose r_n hr_n_lo hr_n_hi using hr_n_ex
  have hr_n_abs : ∀ m : ℕ, |(r_n m : ℝ) - (r_star - 1 / ((m + N₀ : ℕ) : ℝ))| ≤ 1 / ((m + N₀ : ℕ) : ℝ) ^ 2 :=
    fun m => abs_le.mpr ⟨by linarith [hr_n_lo m], by linarith [hr_n_hi m]⟩
  have hr_n_gt : ∀ m : ℕ, r_1 < (r_n m : ℝ) := fun m => by
    set n : ℕ := m + N₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hn_gt : 2 / (r_star - r_1) < (n : ℝ) := by
      have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 4 N₁) (Nat.le_add_left N₀ m)
      linarith
    have h2n : 2 / (n : ℝ) < r_star - r_1 :=
      (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hr1_lt)).mp hn_gt])
    have h1n2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn_pos (by nlinarith)
    have h2eq : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
    have : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) := by linarith
    linarith [hr_n_lo m]
  let ι_raw (m : ℕ) (z : L.K0Sub) : FieldK F := tPowK F (r_n m) * thetaK F (m + N₀) (by omega) z.1
  let ι_safe (m : ℕ) (z : L.K0Sub) : L.JSub := if h : ι_raw m z ∈ L.J then ⟨ι_raw m z, h⟩ else L.z0
  have hι_ev_mem : ∀ z : L.K0Sub, ∀ᶠ m in atTop, ι_raw m z ∈ L.J := fun z => by
    rcases eq_or_ne z.1 0 with h0 | hne0
    · refine Eventually.of_forall fun m => ?_
      dsimp only [ι_raw]; rw [h0, map_zero, mul_zero]; exact L.J_zero
    · obtain ⟨qz, hqz⟩ := L.V.ν_eq_coe_of_ne_zero hne0
      obtain ⟨M, hM⟩ := exists_nat_gt (|(qz : ℝ)| / r_1)
      rw [Filter.eventually_atTop]; refine ⟨M, fun m hm => ?_⟩
      refine ⟨L.K0_mul (L.K0_tPow _) (L.K0_theta _ _ z.2), ?_⟩
      set n : ℕ := m + N₀
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      dsimp only [ι_raw]
      rw [L.ν_mul, L.ν_tPow, L.ν_thetaK n (by omega) z.1 qz hqz, ← WithTop.coe_add]
      apply WithTop.coe_lt_coe.mpr
      have hlt : |(qz : ℝ)| / r_1 < (n : ℝ) := by
        have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_right m N₀)
        linarith
      have hdiv : |(qz : ℝ)| / (n : ℝ) < r_1 :=
        (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hr1_pos).mp hlt])
      have hlo := (abs_lt.mp (show |(qz : ℝ) / (n : ℝ)| < r_1 by rw [abs_div, abs_of_pos hn_pos]; exact hdiv)).1
      exact_mod_cast (show (0 : ℝ) < (r_n m : ℝ) + (qz : ℝ) / (n : ℝ) by linarith [hr_n_gt m])
  have hι_ev : ∀ z : L.K0Sub, ∀ᶠ m in atTop, (ι_safe m z).1 = ι_raw m z := fun z =>
    (hι_ev_mem z).mono fun m hm => by dsimp only [ι_safe]; rw [dif_pos hm]
  let lam_n (m : ℕ) : ℝ := 2 * ((m + N₀ : ℕ) : ℝ) / k
  have hlam_pos : ∀ m : ℕ, 0 < lam_n m := fun m => by dsimp only [lam_n]; positivity
  let P_seq {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (m : ℕ) : Price F r hr :=
    (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).rescale (lam_n m) (hlam_pos m)
  have hscale_bdd : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, (P_seq hr zs m).scale ≤ M := fun hr zs =>
    zoom_scale_bdd PS hBusProp hr1_pos hr1_lt hk_pos hA_Xr.1 hA_γ hdis_lo hdis_hi hdis_zero
      N₀ hN₀ r_n hr_n_abs ι_safe hι_ev_mem hι_ev hr zs
  -- Take ultralimit along `𝒰 := Ultrafilter.of atTop` and embed into `(X_tree, Λ)` via `hBusProp.2.2.2.2.1`
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex_lim : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub),
      ∃ P_lim : Price F r hr, ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        Tendsto (fun m : ℕ => lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T)
          𝒰 (𝓝 (P_lim.eval T)) := fun {r} hr zs => by
    obtain ⟨M, hM_nn, hM_bd⟩ := hscale_bdd hr zs
    obtain ⟨P_lim, _, _, hPtend⟩ := price_basics.2.2.2.2.2.2.2.2 F hr 𝒰 (P_seq hr zs) M hM_nn hM_bd
    refine ⟨P_lim, fun T hT => ?_⟩
    have hfun : (fun m => (P_seq hr zs m).eval T) =
        fun m => lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T :=
      funext fun m => (price_basics.2.2.2.2.2.2.2.1 F hr _ (lam_n m) (hlam_pos m) T).2
    rw [← hfun]; exact hPtend T hT
  let P_lim {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) : Price F r hr := (hex_lim hr zs).choose
  have hP_lim_tend : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T)
        𝒰 (𝓝 ((P_lim hr zs).eval T)) := fun hr zs T hT => (hex_lim hr zs).choose_spec T hT
  have hP_compat : ∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
      (zs : Fin d₂ → L.K0Sub) (T : MME.TensorObj F d₁), T.t ≠ 0 →
      (P_lim hd₁ (zs ∘ f)).eval T = (P_lim hd₂ zs).eval (relabelObj F f T) := by
    intro d₁ d₂ hd₁ hd₂ f zs T hT
    have ht1 := hP_lim_tend hd₁ (zs ∘ f) T hT
    have hrel_ne : (relabelObj F f T).t ≠ 0 := by
      obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
      have hcT : (⟨nT, cT⟩ : CoordObj F d₁).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
        intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
      intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero f hcT)
      obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso f ⟨nT, cT⟩).2
        (LaurentCtx.relabelObj_map_restrict f hT_iso.2)
      rw [h0, map_zero] at hψ; exact hψ.symm
    have ht2 := hP_lim_tend hd₂ zs (relabelObj F f T) hrel_ne
    have heq_fn : (fun m : ℕ => lam_n m * (PS.X₀.price hd₁ (fun i => PS.g hBusProp (ι_safe m ((zs ∘ f) i)) A)).eval T) =
        fun m : ℕ => lam_n m * (PS.X₀.price hd₂ (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval (relabelObj F f T) :=
      funext fun m => by
        rw [← PS.X₀.price_relabel hd₁ hd₂ f (fun i => PS.g hBusProp (ι_safe m (zs i)) A) T hT]; rfl
    rw [heq_fn] at ht1
    exact tendsto_nhds_unique ht1 ht2
  obtain ⟨X_tree, Λ, hEmbed⟩ := hBusProp.2.2.2.2.1 L.K0Sub (@P_lim) (@hP_compat)
  have htend : ∀ {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T)
        𝒰 (𝓝 ((X_tree.price hr (Λ ∘ zs)).eval T)) := fun hr zs T hT => by
    rw [hEmbed hr zs T hT]; exact hP_lim_tend hr zs T hT
  have hdist_tend : ∀ z₁ z₂ : L.K0Sub,
      Tendsto (fun m : ℕ => lam_n m * dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A))
        𝒰 (𝓝 (dist (Λ z₁) (Λ z₂))) := fun z₁ z₂ => by
    have h1 := htend (by omega : 1 < 2) ![z₁, z₂] (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 := h1.div_const (Real.log 2)
    have hfn : (fun m : ℕ => lam_n m * (PS.X₀.price (by omega : 1 < 2) (fun i => PS.g hBusProp (ι_safe m (![z₁, z₂] i)) A)).eval (edgeObj F 2 0 1 2) / Real.log 2) =
        fun m : ℕ => lam_n m * dist (PS.g hBusProp (ι_safe m z₁) A) (PS.g hBusProp (ι_safe m z₂) A) := funext fun m => by
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), PS.X₀.price_edge]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Nat.cast_ofNat, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hlog2)]
    have hlim : (X_tree.price (by omega : 1 < 2) (Λ ∘ ![z₁, z₂])).eval (edgeObj F 2 0 1 2) / Real.log 2 =
        dist (Λ z₁) (Λ z₂) := by
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), X_tree.price_edge]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Nat.cast_ofNat]; exact mul_div_cancel_right₀ _ (ne_of_gt hlog2)
    rw [hfn, hlim] at h2; exact h2
  refine ⟨⟨X_tree, Λ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `hshift`
    intro w r hr zs T hT
    let zs' : Fin r → L.K0Sub := fun i => ⟨(zs i).1 + w.1, L.K0_add (zs i).2 w.2⟩
    have ht1 := htend hr zs' T hT
    have ht2 := htend hr zs T hT
    have hev : ∀ᶠ m in atTop,
        lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs' i)) A)).eval T =
        lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T := by
      have h1 : ∀ᶠ m in atTop, ∀ i : Fin r, (ι_safe m (zs' i)).1 = ι_raw m (zs' i) :=
        Filter.eventually_all.mpr fun i => hι_ev (zs' i)
      have h2 : ∀ᶠ m in atTop, ∀ i : Fin r, (ι_safe m (zs i)).1 = ι_raw m (zs i) :=
        Filter.eventually_all.mpr fun i => hι_ev (zs i)
      refine (h1.and (h2.and (hι_ev w))).mono fun m ⟨h1m, h2m, hwm⟩ => ?_
      congr 1
      have hfun : (fun i => PS.g hBusProp (ι_safe m (zs' i)) A) =
          PS.g hBusProp (ι_safe m w) ∘ (fun i => PS.g hBusProp (ι_safe m (zs i)) A) := funext fun i => by
        dsimp only [Function.comp_apply]
        rw [PS.g_add hBusProp (ι_safe m w) (ι_safe m (zs i)) hA_Xr.1]
        congr 1; exact Subtype.ext (by dsimp only [ι_raw, zs'] at h1m h2m hwm ⊢; rw [h1m i, h2m i, hwm, map_add]; ring)
      rw [hfun]
      exact PS.g_price hBusProp (ι_safe m w) hr _ (fun i => PS.g_mem hBusProp _ hA_Xr.1) T hT
    exact tendsto_nhds_unique ht1 (ht2.congr' (h𝒰 (hev.mono fun _ h => h.symm)))
  · -- `hperm`
    intro π r hr zs T hT
    let zs' : Fin r → L.K0Sub := fun i => ⟨L.σ_K (LaurentCtx.liftPerm π) (zs i).1, L.K0_perm π (zs i).2⟩
    have ht1 := htend hr zs' T hT
    have ht2 := htend hr zs T hT
    have hev : ∀ᶠ m in atTop,
        lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs' i)) A)).eval T =
        lam_n m * (PS.X₀.price hr (fun i => PS.g hBusProp (ι_safe m (zs i)) A)).eval T := by
      have h1 : ∀ᶠ m in atTop, ∀ i : Fin r, (ι_safe m (zs' i)).1 = ι_raw m (zs' i) :=
        Filter.eventually_all.mpr fun i => hι_ev (zs' i)
      have h2 : ∀ᶠ m in atTop, ∀ i : Fin r, (ι_safe m (zs i)).1 = ι_raw m (zs i) :=
        Filter.eventually_all.mpr fun i => hι_ev (zs i)
      refine (h1.and h2).mono fun m ⟨h1m, h2m⟩ => ?_
      congr 1
      have hfun : (fun i => PS.g hBusProp (ι_safe m (zs' i)) A) =
          PS.γ hBusProp π ∘ (fun i => PS.g hBusProp (ι_safe m (zs i)) A) := funext fun i => by
        dsimp only [Function.comp_apply]
        rw [PS.γ_g_comm hBusProp π (ι_safe m (zs i)) hA_Xr.1, hA_γ π]
        congr 1; exact Subtype.ext (by
          dsimp only [ι_raw, zs'] at h1m h2m ⊢
          rw [h1m i, h2m i, map_mul, L.σ_tPow, L.σ_K_comm_thetaK])
      rw [hfun]
      exact PS.γ_price hBusProp π hr _ (fun i => PS.g_mem hBusProp _ hA_Xr.1) T hT
    exact tendsto_nhds_unique ht1 (ht2.congr' (h𝒰 (hev.mono fun _ h => h.symm)))
  · -- `hdist_uVar`
    intro q u
    let z_q : L.K0Sub := ⟨tPowK F q * L.uVar u, L.K0_mul (L.K0_tPow q) (L.K0_uVar u)⟩
    have ht1 := hdist_tend L.k0Zero z_q
    have ht2 := (zoom_dis_tendsto PS hBusProp hr1_pos hr1_lt hk_pos hdis_lo hdis_hi hdis_zero
      N₀ hN₀ r_n hr_n_abs q).mono_left h𝒰
    have hev : ∀ᶠ m in atTop,
        lam_n m * dist (PS.g hBusProp (ι_safe m L.k0Zero) A) (PS.g hBusProp (ι_safe m z_q) A) =
        if h : 0 < r_n m + q / ((m + N₀ : ℕ) : ℚ) then
          lam_n m * PS.dis hBusProp A (r_n m + q / ((m + N₀ : ℕ) : ℚ)) h
        else 0 := by
      refine ((hι_ev L.k0Zero).and (hι_ev z_q)).mono fun m ⟨h0, hq⟩ => ?_
      set n : ℕ := m + N₀
      have h0_eq : ι_safe m L.k0Zero = L.z0 := Subtype.ext (by rw [h0]; dsimp only [ι_raw, LaurentCtx.k0Zero]; simp [LaurentCtx.z0])
      have hq_raw : (ι_safe m z_q).1 = tPowK F (r_n m + q / (n : ℚ)) * L.uVar u := by
        rw [hq]; dsimp only [ι_raw, z_q, LaurentCtx.uVar]
        rw [map_mul, thetaK_tPow, thetaK_varU, ← mul_assoc, ← tPowK_add]
      have hq_pos : 0 < r_n m + q / (n : ℚ) := by
        have hν : L.ν (ι_safe m z_q).1 = ↑(r_n m + q / (n : ℚ)) := by rw [hq_raw, L.ν_tPow_uVar]
        exact WithTop.coe_lt_coe.mp (hν ▸ (ι_safe m z_q).2.2)
      rw [dif_pos hq_pos, h0_eq, PS.g_zero hBusProp hA_Xr.1]
      congr 1
      have heq_sub : ι_safe m z_q = ⟨tPowK F (r_n m + q / (n : ℚ)) * L.uVar u, L.tPow_uVar_mem_J _ hq_pos u⟩ :=
        Subtype.ext hq_raw
      rw [heq_sub]; exact PS.dis_eq_uVar hBusProp hA_Xr.1 hA_γ _ hq_pos u
    exact tendsto_nhds_unique ht1 (ht2.congr' (h𝒰 (hev.mono fun _ h => h.symm)))
  · -- `hdist_le`
    intro z₁ z₂ q hq
    exact zoom_dist_le PS hBusProp hr1_pos hr1_lt hk_pos hA_Xr.1 hA_γ hdis_lo hdis_hi hdis_zero
      N₀ hN₀ r_n hr_n_abs hr_n_gt 𝒰 h𝒰 X_tree Λ ι_safe hι_ev_mem hι_ev hdist_tend z₁ z₂ q hq
  · -- `hstar`
    intro r hr T hT a b_dir S_var r_inf hab hab_supp hr_inf u hu_not
    exact zoom_hstar PS hBusProp hr1_pos hk_pos hA_Xr.1 hA_γ N₀ hN₀ r_n hr_n_gt
      𝒰 h𝒰 X_tree Λ ι_safe hι_ev htend hr T hT a b_dir S_var r_inf hab hab_supp hr_inf u hu_not


end SimpleOmega94.FrozenTreeZoom

open SimpleOmega94 in
theorem solution :
    ∀ (F : Type) [Field F] [Infinite F],
      let E := FractionRing (MvPolynomial (Option ℕ) F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : Option ℕ) : K :=
        algebraMap E K (algebraMap (MvPolynomial (Option ℕ) F) E (MvPolynomial.X u))
      let uVar (n : ℕ) : K := varU (some n)
      ∀ (ν : K → WithTop ℚ)
        (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hBusProp :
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
              (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
        (D : ℝ) (_hD : 0 < D),
        let K0 : Set K :=
          { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
        let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
        let J : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) < ν x }
        ∀ (X₀ : SpectralSpace F) (x : { z : K // z ∈ J } → X₀.carrier),
          -- Shift invariance on `J`
          (∀ (w : { z : K // z ∈ J }) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ J }) (hz_add : ∀ k, (zs k).1 + w.1 ∈ J)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, hz_add k⟩)).eval T =
              (X₀.price hr (x ∘ zs)).eval T) →
          -- `Sym(ℕ)` invariance on `J`
          (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ J }) (hz_perm : ∀ k, σ_K (Equiv.optionCongr π) (zs k).1 ∈ J)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X₀.price hr (fun k => x ⟨σ_K (Equiv.optionCongr π) (zs k).1, hz_perm k⟩)).eval T =
              (X₀.price hr (x ∘ zs)).eval T) →
          -- Star inequality on `J`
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
                        (evalAt (tPow (-r_inf) * uVar u) hinf_J - evalAt (uVar u) hu_J) / (r_inf : ℝ))) →
          -- Valuation continuity at `0`
          (∀ (h0J : (0 : K) ∈ J) (ε : ℝ), 0 < ε →
            ∃ R : ℚ, ∀ z : { z : K // z ∈ J }, (R : WithTop ℚ) ≤ ν z.1 →
              dist (x ⟨0, h0J⟩) (x z) ≤ ε) →
          -- Diameter bound
          (∀ z₁ z₂ : { z : K // z ∈ J }, dist (x z₁) (x z₂) ≤ D) →
          -- Non-constancy assumption
          (∀ h0J : (0 : K) ∈ J, ∃ z : { z : K // z ∈ J }, x z ≠ x ⟨0, h0J⟩) →
          -- Output: ultrametric leaf space `(X, Λ)` indexed by `K0`
          ∃ (X : SpectralSpace F) (Λ : { z : K // z ∈ K0 } → X.carrier),
            (∀ (w : { z : K // z ∈ K0 }) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ K0 }) (hz_add : ∀ i, (zs i).1 + w.1 ∈ K0)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, hz_add i⟩)).eval T =
                (X.price hr (Λ ∘ zs)).eval T) ∧
            (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ K0 }) (hz_perm : ∀ i, σ_K (Equiv.optionCongr π) (zs i).1 ∈ K0)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X.price hr (fun i => Λ ⟨σ_K (Equiv.optionCongr π) (zs i).1, hz_perm i⟩)).eval T =
                (X.price hr (Λ ∘ zs)).eval T) ∧
            (∀ (h0K : (0 : K) ∈ K0) (q : ℚ) (u : ℕ) (hqu : tPow q * uVar u ∈ K0),
              dist (Λ ⟨0, h0K⟩) (Λ ⟨tPow q * uVar u, hqu⟩) = 2 * max 0 (1 - (q : ℝ))) ∧
            (∀ (z₁ z₂ : { z : K // z ∈ K0 }) (q : ℚ), (q : WithTop ℚ) ≤ ν (z₁.1 - z₂.1) →
              dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))) ∧
            (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
              ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
                (∀ i, a i ∈ K0 ∧ b_dir i ∈ K0) →
                (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                  σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
                0 < r_inf →
                ∀ (u : ℕ), u ∉ S_var →
                let evalΛ (c : K) (hc : ∀ i, a i + b_dir i * c ∈ K0) : ℝ :=
                  (X.price hr (fun i => Λ ⟨a i + b_dir i * c, hc i⟩)).eval T
                ∀ (hu_K : ∀ i, a i + b_dir i * uVar u ∈ K0)
                  (hinf_K : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ K0),
                  (∀ c : K, c ∈ O0 → ∀ hc_K : ∀ i, a i + b_dir i * c ∈ K0,
                    evalΛ c hc_K ≤ evalΛ (uVar u) hu_K) ∧
                  evalΛ (uVar u) hu_K ≤ evalΛ (tPow (-r_inf) * uVar u) hinf_K ∧
                  (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                    (∀ j, c j ∈ O0) →
                    (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                    (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                    (∀ j, 0 < r_j j) →
                    ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ K0,
                      ∑ j : Fin k, (evalΛ (uVar u) hu_K - evalΛ (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                        (evalΛ (tPow (-r_inf) * uVar u) hinf_K - evalΛ (uVar u) hu_K) / (r_inf : ℝ))) := by

  intro F _ _ E R K tPow varU uVar ν hν σ_K hσ hBusProp D hD K0 O0 J X₀ x hshift hperm hstar hcont hdist_le hNonConst
  let L : SimpleOmega94.FrozenTreeZoom.LaurentCtx F := {
    D := D, hD := hD, ν := ν, σ_K := σ_K
    ν_zero := hν.1, ν_eq_top := hν.2.1, ν_R := hν.2.2.1, ν_mul := hν.2.2.2.1
    ν_add := hν.2.2.2.2.1, ν_neg := hν.2.2.2.2.2.1, ν_tPow := hν.2.2.2.2.2.2.1
    ν_E := hν.2.2.2.2.2.2.2.1, ν_varU := hν.2.2.2.2.2.2.2.2
    σ_F := hσ.1, σ_tPow := hσ.2.1, σ_varU := hσ.2.2.1, σ_ν := hσ.2.2.2.1
    σ_one := hσ.2.2.2.2.1, σ_mul := hσ.2.2.2.2.2.1, σ_fin_supp := hσ.2.2.2.2.2.2 }
  let PS : SimpleOmega94.FrozenTreeZoom.PinningSpace L := {
    X₀ := X₀, x := x
    hshift := fun w _ hr zs T hT => hshift w hr zs (fun k => L.J_add (zs k).2 w.2) T hT
    hperm := fun π _ hr zs T hT => hperm π hr zs (fun k => L.J_perm π (zs k).2) T hT
    hstar := fun hr T hT a b_dir S_var r_inf hab hfix hr_inf hb_gt u hu hu_J hinf_J =>
      hstar hr T hT a b_dir S_var r_inf hab hfix hr_inf hb_gt u hu hu_J hinf_J
    hcont := fun ε hε => hcont L.J_zero ε hε
    hdist_le := hdist_le }
  obtain ⟨TS⟩ := PS.exists_treeSpace hBusProp (hNonConst L.J_zero)
  refine ⟨TS.X, TS.Λ, ?_, ?_, ?_, ?_, ?_⟩
  · intro w r hr zs hz_add T hT
    exact TS.hshift w hr zs T hT
  · intro π r hr zs hz_perm T hT
    exact TS.hperm π hr zs T hT
  · intro h0K q u hqu
    exact TS.hdist_uVar q u
  · exact TS.hdist_le
  · intro r hr T hT a b_dir S_var r_inf hab hfix hr_inf u hu evalΛ hu_K hinf_K
    have hst := TS.hstar hr T hT a b_dir S_var r_inf hab hfix hr_inf u hu
    refine ⟨fun c hcO hc_K => hst.1 c hcO, hst.2.1, ?_⟩
    intro k c r_j hc_O hc_fix hdiff hr_j hc_j
    exact hst.2.2 k c r_j hc_O hc_fix hdiff hr_j
