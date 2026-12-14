-- Prove2me | solution 1 for SimpleOmega94.frozen_valued_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:54:58.147935+00:00
-- url     : https://prove2.me/submissions/2460ba72-6466-4c4c-aa36-1ed650c2b811

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenValuedExt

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

/-- `OIso` via an injection on each mode preserving nonzero entries. -/
private lemma oIso_of_subblock [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {X Y : CoordObj K d}
    (e : ∀ s : Fin d, Fin (X.dims s) → Fin (Y.dims s))
    (he_inj : ∀ s, Function.Injective (e s))
    (hent : ∀ idx, X.entry idx = Y.entry (fun s => e s (idx s)))
    (hzero : ∀ idx₂, (¬ ∃ idx₁ : ∀ s : Fin d, Fin (X.dims s), (fun s => e s (idx₁ s)) = idx₂) →
      Y.entry idx₂ = 0) :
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
  · refine ⟨fun s j i => if e s i = j then 1 else 0,
      fun s j i => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₂
    by_cases hex : ∃ idx₁ : ∀ s : Fin d, Fin (X.dims s), (fun s => e s (idx₁ s)) = idx₂
    · obtain ⟨idx₁, rfl⟩ := hex
      rw [Finset.sum_eq_single idx₁]
      · simp [hent idx₁]
      · intro idx' _ hne
        have hnot : ∃ s, idx' s ≠ idx₁ s := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨s₀, hs₀⟩ := hnot
        have hne_e : e s₀ (idx' s₀) ≠ e s₀ (idx₁ s₀) := fun h => hs₀ (he_inj s₀ h)
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne_e]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hzero idx₂ hex]
      symm
      refine Finset.sum_eq_zero fun idx₁ _ => ?_
      have hnot : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra h; push Not at h; exact hex ⟨idx₁, funext h⟩
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]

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

/-- Left and right inclusions into direct sum `X ≤_O X ⊕ Y` and `Y ≤_O X ⊕ Y`. -/
private lemma oRestrict_add_left [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (X Y : CoordObj K d) :
    ORestrict O X (add X Y) := by
  let M : ∀ s : Fin d, Fin (X.dims s) → Fin (X.dims s + Y.dims s) → K :=
    fun s i j => if j.1 = i.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  let p : ∀ s, Fin (X.dims s + Y.dims s) := fun s => ⟨(idx₁ s).1, by have := (idx₁ s).2; omega⟩
  change X.entry idx₁ = ∑ idx₂ : ∀ s, Fin (X.dims s + Y.dims s), addCoord X.entry Y.entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single p]
  · have h1' : ∀ s, (p s).1 < X.dims s := fun s => (idx₁ s).2
    have hM1 : (∏ s : Fin d, M s (idx₁ s) (p s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p]
    rw [hM1, mul_one]
    simp only [addCoord, dif_pos h1', p]
  · intro idx₂ _ hne
    have hex : ∃ s, (idx₂ s).1 ≠ (idx₁ s).1 := by
      by_contra h; push Not at h; exact hne (funext fun s => Fin.ext (h s))
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [M, hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma oRestrict_add_right [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d) (X Y : CoordObj K d) :
    ORestrict O Y (add X Y) := by
  let M : ∀ s : Fin d, Fin (Y.dims s) → Fin (X.dims s + Y.dims s) → K :=
    fun s i j => if j.1 = X.dims s + i.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  let p : ∀ s, Fin (X.dims s + Y.dims s) :=
    fun s => ⟨X.dims s + (idx₁ s).1, by have := (idx₁ s).2; omega⟩
  change Y.entry idx₁ = ∑ idx₂ : ∀ s, Fin (X.dims s + Y.dims s), addCoord X.entry Y.entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single p]
  · have h1' : ¬ ∀ s, (p s).1 < X.dims s := fun hall => by
      have := hall ⟨0, hd⟩; dsimp only [p] at this; omega
    have h2' : ∀ s, X.dims s ≤ (p s).1 := fun s => Nat.le_add_right _ _
    have hM1 : (∏ s : Fin d, M s (idx₁ s) (p s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p]
    rw [hM1, mul_one]
    simp only [addCoord, dif_neg h1', dif_pos h2', p]
    congr 1; funext s; apply Fin.ext; simp
  · intro idx₂ _ hne
    have hex : ∃ s, (idx₂ s).1 ≠ X.dims s + (idx₁ s).1 := by
      by_contra h; push Not at h; exact hne (funext fun s => Fin.ext (h s))
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [M, hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Basic `O`-isomorphisms for `kron` (`comm`, `assoc`, `one_left`, `one_right`). -/
private lemma oIso_kron_comm [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (X Y : CoordObj K d) :
    OIso O (kron X Y) (kron Y X) := by
  refine oIso_of_modeEquivs h0 h1
    (fun s => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)) ?_
  intro idx
  change X.entry _ * Y.entry _ = Y.entry _ * X.entry _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, mul_comm]

private lemma oIso_kron_assoc [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (X Y Z : CoordObj K d) :
    OIso O (kron (kron X Y) Z) (kron X (kron Y Z)) := by
  let e : ∀ s, Fin (X.dims s * Y.dims s * Z.dims s) ≃ Fin (X.dims s * (Y.dims s * Z.dims s)) :=
    fun s =>
      (finProdFinEquiv.symm.trans
        ((Equiv.prodCongrLeft (fun _ => finProdFinEquiv.symm)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.prodCongrRight (fun _ => finProdFinEquiv)).trans finProdFinEquiv))))
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change (X.entry _ * Y.entry _) * Z.entry _ = X.entry _ * (Y.entry _ * Z.entry _)
  rw [mul_assoc]
  have hf1 : ∀ s, (finProdFinEquiv.symm (e s (idx s))).1 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).1).1 := fun s => by
    simp [e]
  have hf2 : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv.symm (e s (idx s))).2).1 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).1).2 := fun s => by
    simp [e]
  have hf3 : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv.symm (e s (idx s))).2).2 =
      (finProdFinEquiv.symm (idx s)).2 := fun s => by
    simp [e]
  congr 1
  · congr 1; funext s; exact (hf1 s).symm
  · congr 1
    · congr 1; funext s; exact (hf2 s).symm
    · congr 1; funext s; exact (hf3 s).symm

private lemma oIso_kron_one_left [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (X : CoordObj K d) :
    OIso O (kron one X) X := by
  let e : ∀ s, Fin (1 * X.dims s) ≃ Fin (X.dims s) := fun s =>
    { toFun := fun i => (finProdFinEquiv.symm i).2
      invFun := fun j => finProdFinEquiv (0, j)
      left_inv := fun i => by
        have hfst : (finProdFinEquiv.symm i).1 = 0 := Fin.eq_zero _
        calc finProdFinEquiv ((0 : Fin 1), (finProdFinEquiv.symm i).2)
            = finProdFinEquiv (finProdFinEquiv.symm i) :=
              congrArg finProdFinEquiv (Prod.ext hfst.symm rfl)
          _ = i := finProdFinEquiv.apply_symm_apply i
      right_inv := fun j => by simp }
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change (1 : K) * X.entry _ = X.entry _
  simp [e]

private lemma oIso_kron_one_right [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (X : CoordObj K d) :
    OIso O (kron X one) X := by
  let e : ∀ s, Fin (X.dims s * 1) ≃ Fin (X.dims s) := fun s =>
    { toFun := fun i => (finProdFinEquiv.symm i).1
      invFun := fun j => finProdFinEquiv (j, 0)
      left_inv := fun i => by
        have hsnd : (finProdFinEquiv.symm i).2 = 0 := Fin.eq_zero _
        calc finProdFinEquiv ((finProdFinEquiv.symm i).1, (0 : Fin 1))
            = finProdFinEquiv (finProdFinEquiv.symm i) :=
              congrArg finProdFinEquiv (Prod.ext rfl hsnd.symm)
          _ = i := finProdFinEquiv.apply_symm_apply i
      right_inv := fun j => by simp }
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change X.entry _ * (1 : K) = X.entry _
  simp [e]

/-- `O`-isomorphism for direct-sum commutativity `add X Y ≅ add Y X`. -/
private lemma oIso_add_comm [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d) (X Y : CoordObj K d) :
    OIso O (add X Y) (add Y X) := by
  let e : ∀ s, Fin (X.dims s + Y.dims s) ≃ Fin (Y.dims s + X.dims s) := fun s =>
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have he_lt : ∀ s (i : Fin (X.dims s + Y.dims s)) (h : i.1 < X.dims s),
      (e s i).1 = Y.dims s + i.1 := fun s i h => by
    have h1' : finSumFinEquiv.symm i = Sum.inl ⟨i.1, h⟩ := by
      apply finSumFinEquiv.injective; simp
    simp [e, h1']
  have he_ge : ∀ s (i : Fin (X.dims s + Y.dims s)) (h : X.dims s ≤ i.1),
      (e s i).1 = i.1 - X.dims s := fun s i h => by
    have h1' : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - X.dims s, by have := i.2; omega⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    simp [e, h1']
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  have hlt_all : ∀ s, (idx s).1 < X.dims s + Y.dims s := fun s => (idx s).2
  change addCoord X.entry Y.entry idx = addCoord Y.entry X.entry (fun s => e s (idx s))
  dsimp only [addCoord]
  by_cases h1a : ∀ s, (idx s).1 < X.dims s
  · have h1b : ¬ ∀ s, (e s (idx s)).1 < Y.dims s := fun hall => by
      have h := hall ⟨0, hd⟩; rw [he_lt _ _ (h1a ⟨0, hd⟩)] at h; omega
    have h2b : ∀ s, Y.dims s ≤ (e s (idx s)).1 := fun s => by
      rw [he_lt _ _ (h1a s)]; omega
    rw [dif_pos h1a, dif_neg h1b, dif_pos h2b]
    congr 1; funext s; apply Fin.ext; dsimp only []
    rw [he_lt _ _ (h1a s)]; omega
  · by_cases h2a : ∀ s, X.dims s ≤ (idx s).1
    · have h1b : ∀ s, (e s (idx s)).1 < Y.dims s := fun s => by
        rw [he_ge _ _ (h2a s)]; have := hlt_all s; have := h2a s; omega
      rw [dif_neg h1a, dif_pos h2a, dif_pos h1b]
      congr 1; funext s; apply Fin.ext; dsimp only []
      exact (he_ge _ _ (h2a s)).symm
    · rw [dif_neg h1a, dif_neg h2a]
      push Not at h1a h2a
      obtain ⟨s₁, hs₁⟩ := h1a
      obtain ⟨s₂, hs₂⟩ := h2a
      have h1b : ¬ ∀ s, (e s (idx s)).1 < Y.dims s := fun hall => by
        have h := hall s₂; rw [he_lt _ _ hs₂] at h; omega
      have h2b : ¬ ∀ s, Y.dims s ≤ (e s (idx s)).1 := fun hall => by
        have h := hall s₁; have hlt := hlt_all s₁; rw [he_ge _ _ hs₁] at h; omega
      rw [dif_neg h1b, dif_neg h2b]

/-- Left distributivity `add (kron X Y) (kron X Z) ≅ kron X (add Y Z)`. -/
private lemma oIso_kron_add_left [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d) (X Y Z : CoordObj K d) :
    OIso O (add (kron X Y) (kron X Z)) (kron X (add Y Z)) := by
  let e : ∀ s, Fin (X.dims s * Y.dims s + X.dims s * Z.dims s) ≃
      Fin (X.dims s * (Y.dims s + Z.dims s)) := fun s =>
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
        ((Equiv.prodSumDistrib (Fin (X.dims s)) (Fin (Y.dims s)) (Fin (Z.dims s))).symm.trans
          ((Equiv.prodCongrRight (fun _ => finSumFinEquiv)).trans finProdFinEquiv)))
  have hps_inl : ∀ (s : Fin d) (a : Fin (X.dims s)) (b : Fin (Y.dims s)),
      (Equiv.prodSumDistrib (Fin (X.dims s)) (Fin (Y.dims s)) (Fin (Z.dims s))).symm
        (Sum.inl (a, b)) = (a, Sum.inl b) := fun _ _ _ => rfl
  have hps_inr : ∀ (s : Fin d) (a : Fin (X.dims s)) (c : Fin (Z.dims s)),
      (Equiv.prodSumDistrib (Fin (X.dims s)) (Fin (Y.dims s)) (Fin (Z.dims s))).symm
        (Sum.inr (a, c)) = (a, Sum.inr c) := fun _ _ _ => rfl
  have he_lt : ∀ s (i : Fin (X.dims s * Y.dims s + X.dims s * Z.dims s))
      (h : i.1 < X.dims s * Y.dims s),
      finProdFinEquiv.symm (e s i) =
        ((finProdFinEquiv.symm ⟨i.1, h⟩).1,
         ⟨(finProdFinEquiv.symm ⟨i.1, h⟩).2.1,
           by have := (finProdFinEquiv.symm ⟨i.1, h⟩).2.2; omega⟩) := fun s i h => by
    have hs : finSumFinEquiv.symm i = Sum.inl ⟨i.1, h⟩ := by
      apply finSumFinEquiv.injective; simp
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, hs, Equiv.sumCongr_apply,
      Sum.map_inl, hps_inl, Equiv.prodCongrRight_apply]
    exact Prod.ext rfl (Fin.ext (by simp))
  have he_ge : ∀ s (i : Fin (X.dims s * Y.dims s + X.dims s * Z.dims s))
      (h : X.dims s * Y.dims s ≤ i.1),
      have hsub : i.1 - X.dims s * Y.dims s < X.dims s * Z.dims s := by have := i.2; omega
      finProdFinEquiv.symm (e s i) =
        ((finProdFinEquiv.symm (⟨i.1 - X.dims s * Y.dims s, hsub⟩ : Fin (X.dims s * Z.dims s))).1,
         ⟨Y.dims s + (finProdFinEquiv.symm (⟨i.1 - X.dims s * Y.dims s, hsub⟩ : Fin (X.dims s * Z.dims s))).2.1,
           by have := (finProdFinEquiv.symm (⟨i.1 - X.dims s * Y.dims s, hsub⟩ : Fin (X.dims s * Z.dims s))).2.2
              omega⟩) := fun s i h => by
    intro hsub
    have hs : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - X.dims s * Y.dims s, hsub⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, hs, Equiv.sumCongr_apply,
      Sum.map_inr, hps_inr, Equiv.prodCongrRight_apply]
    exact Prod.ext rfl (Fin.ext (by simp))
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change addCoord (kronCoord X.entry Y.entry) (kronCoord X.entry Z.entry) idx =
    X.entry (fun s => (finProdFinEquiv.symm (e s (idx s))).1) *
    addCoord Y.entry Z.entry (fun s => (finProdFinEquiv.symm (e s (idx s))).2)
  dsimp only [addCoord]
  by_cases h1a : ∀ s, (idx s).1 < X.dims s * Y.dims s
  · have hY : ∀ s, ((finProdFinEquiv.symm (e s (idx s))).2).1 < Y.dims s := fun s => by
      rw [he_lt s (idx s) (h1a s)]
      exact (finProdFinEquiv.symm ⟨(idx s).1, h1a s⟩).2.2
    rw [dif_pos h1a, dif_pos hY]
    change X.entry _ * Y.entry _ = X.entry _ * Y.entry _
    congr 1
    · congr 1; funext s; rw [he_lt s (idx s) (h1a s)]
    · congr 1; funext s; apply Fin.ext; dsimp only []; rw [he_lt s (idx s) (h1a s)]
  · by_cases h2a : ∀ s, X.dims s * Y.dims s ≤ (idx s).1
    · have hnotY : ¬ ∀ s, ((finProdFinEquiv.symm (e s (idx s))).2).1 < Y.dims s := fun hall => by
        have h := hall ⟨0, hd⟩; rw [he_ge _ _ (h2a ⟨0, hd⟩)] at h; dsimp only [] at h; omega
      have hZ : ∀ s, Y.dims s ≤ ((finProdFinEquiv.symm (e s (idx s))).2).1 := fun s => by
        rw [he_ge _ _ (h2a s)]; dsimp only []; omega
      rw [dif_neg h1a, dif_pos h2a, dif_neg hnotY, dif_pos hZ]
      change X.entry _ * Z.entry _ = X.entry _ * Z.entry _
      congr 1
      · congr 1; funext s; rw [he_ge s (idx s) (h2a s)]
      · congr 1; funext s; apply Fin.ext; dsimp only []; rw [he_ge s (idx s) (h2a s)]; dsimp only []; omega
    · rw [dif_neg h1a, dif_neg h2a]
      push Not at h1a h2a
      obtain ⟨s₁, hs₁⟩ := h1a
      obtain ⟨s₂, hs₂⟩ := h2a
      have hnotY : ¬ ∀ s, ((finProdFinEquiv.symm (e s (idx s))).2).1 < Y.dims s := fun hall => by
        have h := hall s₁; rw [he_ge _ _ hs₁] at h; dsimp only [] at h; omega
      have hnotZ : ¬ ∀ s, Y.dims s ≤ ((finProdFinEquiv.symm (e s (idx s))).2).1 := fun hall => by
        have h := hall s₂; rw [he_lt _ _ hs₂] at h
        have := (finProdFinEquiv.symm ⟨(idx s₂).1, hs₂⟩).2.2
        dsimp only [] at h; omega
      rw [dif_neg hnotY, dif_neg hnotZ, mul_zero]

/-- `one ≤_O X` whenever `X` has an entry with an inverse in `O`. -/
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

/-- `diag (q₁ * q₂) ≅ kron (diag q₁) (diag q₂)` and `diag (q₁ + q₂) ≅ add (diag q₁) (diag q₂)`. -/
private lemma oIso_diag_mul [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (q₁ q₂ : ℕ) :
    OIso O (diag (K := K) (d := d) (q₁ * q₂)) (kron (diag q₁) (diag q₂)) := by
  refine oIso_of_modeEquivs h0 h1 (fun _ => Equiv.refl _) ?_
  intro idx
  change diagCoord (q₁ * q₂) idx =
    diagCoord q₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    diagCoord q₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
  dsimp only [diagCoord]
  by_cases h : ∀ s t : Fin d, idx s = idx t
  · have h1' : ∀ s t : Fin d, (finProdFinEquiv.symm (idx s)).1 = (finProdFinEquiv.symm (idx t)).1 :=
      fun s t => congrArg (fun x => (finProdFinEquiv.symm x).1) (h s t)
    have h2' : ∀ s t : Fin d, (finProdFinEquiv.symm (idx s)).2 = (finProdFinEquiv.symm (idx t)).2 :=
      fun s t => congrArg (fun x => (finProdFinEquiv.symm x).2) (h s t)
    rw [if_pos h, if_pos h1', if_pos h2', mul_one]
  · rw [if_neg h]
    by_cases h1' : ∀ s t : Fin d, (finProdFinEquiv.symm (idx s)).1 = (finProdFinEquiv.symm (idx t)).1
    · have h2' : ¬ ∀ s t : Fin d, (finProdFinEquiv.symm (idx s)).2 = (finProdFinEquiv.symm (idx t)).2 := by
        intro h2'; apply h; intro s t
        exact finProdFinEquiv.symm.injective (Prod.ext (h1' s t) (h2' s t))
      rw [if_pos h1', if_neg h2', mul_zero]
    · rw [if_neg h1', zero_mul]

private lemma oIso_diag_add [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d) (q₁ q₂ : ℕ) :
    OIso O (diag (K := K) (d := d) (q₁ + q₂)) (add (diag q₁) (diag q₂)) := by
  refine oIso_of_modeEquivs h0 h1 (fun _ => Equiv.refl _) ?_
  intro idx
  change diagCoord (q₁ + q₂) idx = addCoord (diagCoord q₁) (diagCoord q₂) idx
  dsimp only [diagCoord, addCoord]
  by_cases h : ∀ s t : Fin d, idx s = idx t
  · rw [if_pos h]
    by_cases hlt : (idx ⟨0, hd⟩).1 < q₁
    · have h1' : ∀ s, (idx s).1 < q₁ := fun s => by rw [h s ⟨0, hd⟩]; exact hlt
      rw [dif_pos h1']
      exact (if_pos (fun s t => Fin.ext (by dsimp only []; exact congrArg Fin.val (h s t)))).symm
    · have h1' : ¬ ∀ s, (idx s).1 < q₁ := fun hall => hlt (hall ⟨0, hd⟩)
      have h2' : ∀ s, q₁ ≤ (idx s).1 := fun s => by rw [h s ⟨0, hd⟩]; omega
      rw [dif_neg h1', dif_pos h2']
      exact (if_pos (fun s t => Fin.ext (by dsimp only []; rw [congrArg Fin.val (h s t)]))).symm
  · rw [if_neg h]
    by_cases h1' : ∀ s, (idx s).1 < q₁
    · rw [dif_pos h1']
      symm; rw [if_neg]; intro hall; apply h; intro s t
      have hv := congrArg Fin.val (hall s t)
      exact Fin.ext (by simpa using hv)
    · by_cases h2' : ∀ s, q₁ ≤ (idx s).1
      · rw [dif_neg h1', dif_pos h2']
        symm; rw [if_neg]; intro hall; apply h; intro s t
        have hval := congrArg Fin.val (hall s t)
        have hs := h2' s; have ht := h2' t
        exact Fin.ext (by dsimp only [] at hval; omega)
      · rw [dif_neg h1', dif_neg h2']

/-- `relabel` is functorial under `ORestrict`. -/
private lemma oRestrict_relabel [CommSemiring K] {O : Set K}
    (h1 : (1 : K) ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) {X Y : CoordObj K d₁} (hXY : ORestrict O X Y) :
    ORestrict O (relabel f X) (relabel f Y) := by
  obtain ⟨M, hMO, hM⟩ := hXY
  have hprodO : ∀ {ι : Type} (t : Finset ι) (g : ι → K), (∀ i ∈ t, g i ∈ O) → (∏ i ∈ t, g i) ∈ O := by
    intro ι t g hg
    induction t using Finset.induction_on with
    | empty => simpa using h1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact hmul _ (hg a (Finset.mem_insert_self _ _)) _
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  let M' : ∀ j : Fin d₂, Fin ((relabel f X).dims j) → Fin ((relabel f Y).dims j) → K :=
    fun j a b =>
      ∏ i : { i : Fin d₁ // f i = j },
        M i.1 ((fiberEquiv f X.dims j).symm a i) ((fiberEquiv f Y.dims j).symm b i)
  refine ⟨M', fun j a b => hprodO _ _ fun i _ => hMO i.1 _ _, ?_⟩
  intro idx₁
  change X.entry ((relabelIdxEquiv f X.dims).symm idx₁) =
    ∑ idx₂, Y.entry ((relabelIdxEquiv f Y.dims).symm idx₂) * ∏ j, M' j (idx₁ j) (idx₂ j)
  rw [hM]
  refine Fintype.sum_equiv (relabelIdxEquiv f Y.dims) _ _ fun idx₂ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  have hfib : (∏ j : Fin d₂, ∏ i : { i : Fin d₁ // f i = j },
      M i.1 ((relabelIdxEquiv f X.dims).symm idx₁ i.1) (idx₂ i.1)) =
      ∏ i : Fin d₁, M i ((relabelIdxEquiv f X.dims).symm idx₁ i) (idx₂ i) := by
    rw [← Fintype.prod_sigma']
    let eSig : (Σ j : Fin d₂, { i : Fin d₁ // f i = j }) ≃ Fin d₁ :=
      { toFun := fun p => p.2.1
        invFun := fun i => ⟨f i, ⟨i, rfl⟩⟩
        left_inv := fun ⟨j, ⟨i, hi⟩⟩ => by subst hi; rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv eSig _ _ (fun _ => rfl)
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [M', relabelIdxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
  subst hi
  simp only [Equiv.symm_apply_apply]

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

/-- For surjective `f`, `diag q ≅_O relabel f (diag q)`. -/
private lemma oIso_relabel_diag_of_surj [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {d₁ d₂ : ℕ} {f : Fin d₁ → Fin d₂} (hf : Function.Surjective f) (q : ℕ) :
    OIso O (diag (K := K) (d := d₂) q) (relabel f (diag (K := K) (d := d₁) q)) := by
  let emb : ∀ j : Fin d₂, Fin q → Fin ((relabel f (diag (K := K) q)).dims j) :=
    fun j a => fiberEquiv f (fun _ => q) j (fun _ => a)
  have hemb_inj : ∀ j : Fin d₂, Function.Injective (emb j) := fun j a b hab => by
    have hfun := (fiberEquiv f (fun _ => q) j).injective hab
    obtain ⟨i₀, hi₀⟩ := hf j
    exact congrFun hfun ⟨i₀, hi₀⟩
  refine oIso_of_subblock h0 h1 emb hemb_inj ?_ ?_
  · intro idx
    change diagCoord q idx = diagCoord q ((relabelIdxEquiv f (fun _ => q)).symm (fun j => emb j (idx j)))
    have hsimp : ∀ i : Fin d₁, (relabelIdxEquiv f (fun _ => q)).symm (fun j => emb j (idx j)) i = idx (f i) := by
      intro i; simp [relabelIdxEquiv, emb]
    simp only [diagCoord, hsimp]
    by_cases h1' : ∀ s t : Fin d₂, idx s = idx t
    · rw [if_pos h1', if_pos (fun s t => h1' (f s) (f t))]
    · rw [if_neg h1', if_neg]
      intro h2'; apply h1'; intro j₁ j₂
      obtain ⟨i₁, rfl⟩ := hf j₁
      obtain ⟨i₂, rfl⟩ := hf j₂
      exact h2' i₁ i₂
  · intro idx₂ hnot
    change diagCoord q ((relabelIdxEquiv f (fun _ => q)).symm idx₂) = 0
    dsimp only [diagCoord]
    rw [if_neg]
    intro hall
    apply hnot
    have hconst : ∀ (j : Fin d₂) (a b : { i : Fin d₁ // f i = j }),
        (fiberEquiv f (fun _ => q) j).symm (idx₂ j) a =
        (fiberEquiv f (fun _ => q) j).symm (idx₂ j) b := fun j a b => by
      rcases a with ⟨ia, hia⟩
      rcases b with ⟨ib, hib⟩
      have ha := hall ia ib
      dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at ha
      have h1 : (fiberEquiv f (fun _ => q) (f ia)).symm (idx₂ (f ia)) ⟨ia, rfl⟩ =
          (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨ia, hia⟩ := by cases hia; rfl
      have h2 : (fiberEquiv f (fun _ => q) (f ib)).symm (idx₂ (f ib)) ⟨ib, rfl⟩ =
          (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨ib, hib⟩ := by cases hib; rfl
      exact h1.symm.trans (ha.trans h2)
    refine ⟨fun j => (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨(hf j).choose, (hf j).choose_spec⟩, ?_⟩
    funext j
    dsimp only [emb]
    conv_rhs => rw [← (fiberEquiv f (fun _ => q) j).apply_symm_apply (idx₂ j)]
    congr 1; funext a
    exact hconst j ⟨(hf j).choose, (hf j).choose_spec⟩ a

/-- For surjective `f`, `add (relabel f X) (relabel f Y) ≅_O relabel f (add X Y)`. -/
private lemma oIso_relabel_add_of_surj [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    {f : Fin d₁ → Fin d₂} (hf : Function.Surjective f) (X Y : CoordObj K d₁) :
    OIso O (add (relabel f X) (relabel f Y)) (relabel f (add X Y)) := by
  let emb : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) →
      Fin ((relabel f (add X Y)).dims j) := fun j a =>
    if h : a.1 < (relabel f X).dims j then
      fiberEquiv f (add X Y).dims j (fun i =>
        ⟨((fiberEquiv f X.dims j).symm ⟨a.1, h⟩ i).1,
          by have := ((fiberEquiv f X.dims j).symm ⟨a.1, h⟩ i).2
             change _ < X.dims i.1 + Y.dims i.1; omega⟩)
    else
      fiberEquiv f (add X Y).dims j (fun i =>
        let idxY : Fin (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) :=
          ⟨a.1 - (relabel f X).dims j, by have := a.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩
        ⟨X.dims i.1 + ((fiberEquiv f Y.dims j).symm idxY i).1,
          by have := ((fiberEquiv f Y.dims j).symm idxY i).2
             change _ < X.dims i.1 + Y.dims i.1; omega⟩)
  have hemb_inj : ∀ j : Fin d₂, Function.Injective (emb j) := fun j a b hab => by
    obtain ⟨i₀, hi₀⟩ := hf j
    dsimp only [emb] at hab
    by_cases ha : a.1 < (relabel f X).dims j <;> by_cases hb : b.1 < (relabel f X).dims j
    · rw [dif_pos ha, dif_pos hb] at hab
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hXeq : (fiberEquiv f X.dims j).symm ⟨a.1, ha⟩ = (fiberEquiv f X.dims j).symm ⟨b.1, hb⟩ := by
        funext i; apply Fin.ext
        have hv := congrArg Fin.val (congrFun hfun i)
        simpa using hv
      have hmk := (fiberEquiv f X.dims j).symm.injective hXeq
      exact Fin.ext (by simpa using congrArg Fin.val hmk)
    · rw [dif_pos ha, dif_neg hb] at hab
      exfalso
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hval := congrArg Fin.val (congrFun hfun ⟨i₀, hi₀⟩)
      have hlt := ((fiberEquiv f X.dims j).symm ⟨a.1, ha⟩ ⟨i₀, hi₀⟩).2
      dsimp only [] at hval; omega
    · rw [dif_neg ha, dif_pos hb] at hab
      exfalso
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hval := congrArg Fin.val (congrFun hfun ⟨i₀, hi₀⟩)
      have hlt := ((fiberEquiv f X.dims j).symm ⟨b.1, hb⟩ ⟨i₀, hi₀⟩).2
      dsimp only [] at hval; omega
    · rw [dif_neg ha, dif_neg hb] at hab
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hYeq : (fiberEquiv f Y.dims j).symm
            ⟨a.1 - (relabel f X).dims j, by have := a.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩ =
          (fiberEquiv f Y.dims j).symm
            ⟨b.1 - (relabel f X).dims j, by have := b.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩ := by
        funext i; apply Fin.ext
        have hval := congrArg Fin.val (congrFun hfun i)
        dsimp only [relabel] at hval ⊢
        omega
      have hval := congrArg Fin.val ((fiberEquiv f Y.dims j).symm.injective hYeq)
      dsimp only [relabel] at ha hb hval
      exact Fin.ext (by omega)
  refine oIso_of_subblock h0 h1 emb hemb_inj ?_ ?_
  · intro idx
    change addCoord (relabel f X).entry (relabel f Y).entry idx =
      addCoord X.entry Y.entry ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)))
    dsimp only [addCoord]
    by_cases h1a : ∀ j, (idx j).1 < (relabel f X).dims j
    · have h1b : ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
        intro i
        simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos (h1a (f i)), Equiv.symm_apply_apply]
        exact ((fiberEquiv f X.dims (f i)).symm ⟨(idx (f i)).1, h1a (f i)⟩ ⟨i, rfl⟩).2
      rw [dif_pos h1a, dif_pos h1b]
      congr 1; funext i; apply Fin.ext
      simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos (h1a (f i)), Equiv.symm_apply_apply]
    · by_cases h2a : ∀ j, (relabel f X).dims j ≤ (idx j).1
      · have h1b : ¬ ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
          intro hall
          obtain ⟨i₀, hi₀⟩ := hf ⟨0, hd₂⟩
          have h := hall i₀
          have hge0 : (relabel f X).dims (f i₀) ≤ (idx (f i₀)).1 := hi₀.symm ▸ h2a ⟨0, hd₂⟩
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_neg (not_lt.mpr hge0),
            Equiv.symm_apply_apply] at h
          omega
        have h2b : ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 := by
          intro i
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb,
            dif_neg (not_lt.mpr (h2a (f i))), Equiv.symm_apply_apply]
          omega
        rw [dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_pos h2b]
        congr 1; funext i; apply Fin.ext
        simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb,
          dif_neg (not_lt.mpr (h2a (f i))), Equiv.symm_apply_apply]; omega
      · rw [dif_neg h1a, dif_neg h2a]
        push Not at h1a h2a
        obtain ⟨j₁, hj₁⟩ := h1a
        obtain ⟨j₂, hj₂⟩ := h2a
        obtain ⟨i₁, hi₁⟩ := hf j₁
        obtain ⟨i₂, hi₂⟩ := hf j₂
        have h1b : ¬ ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
          intro hall
          have h := hall i₁
          have hge1 : (relabel f X).dims (f i₁) ≤ (idx (f i₁)).1 := hi₁.symm ▸ hj₁
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_neg (not_lt.mpr hge1),
            Equiv.symm_apply_apply] at h; omega
        have h2b : ¬ ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 := by
          intro hall
          have h := hall i₂
          have hlt2 : (idx (f i₂)).1 < (relabel f X).dims (f i₂) := hi₂.symm ▸ hj₂
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos hlt2, Equiv.symm_apply_apply] at h
          have hlt := ((fiberEquiv f X.dims (f i₂)).symm ⟨(idx (f i₂)).1, hlt2⟩ ⟨i₂, rfl⟩).2
          omega
        rw [dif_neg h1b, dif_neg h2b]
  · intro idx₂ hnot
    change addCoord X.entry Y.entry ((relabelIdxEquiv f (add X Y).dims).symm idx₂) = 0
    dsimp only [addCoord]
    by_cases h1b : ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm idx₂ i).1 < X.dims i
    · exfalso; apply hnot
      let vX : ∀ j : Fin d₂, Fin ((relabel f X).dims j) := fun j =>
        fiberEquiv f X.dims j (fun i =>
          ⟨((fiberEquiv f (add X Y).dims j).symm (idx₂ j) i).1,
            by have := h1b i.1; dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at this
               rcases i with ⟨ii, rfl⟩; exact this⟩)
      let idx₁ : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) := fun j =>
        ⟨(vX j).1, by have := (vX j).2; omega⟩
      refine ⟨idx₁, funext fun j => ?_⟩
      have hlt : (idx₁ j).1 < (relabel f X).dims j := (vX j).2
      dsimp only [emb]
      rw [dif_pos hlt]
      have hmk : (⟨(idx₁ j).1, hlt⟩ : Fin ((relabel f X).dims j)) = vX j := Fin.ext rfl
      conv_rhs => rw [← (fiberEquiv f (add X Y).dims j).apply_symm_apply (idx₂ j)]
      congr 1; funext i; apply Fin.ext; dsimp only []
      rw [hmk]; simp [vX]
    · by_cases h2b : ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm idx₂ i).1
      · exfalso; apply hnot
        let vY : ∀ j : Fin d₂, Fin ((relabel f Y).dims j) := fun j =>
          fiberEquiv f Y.dims j (fun i =>
            ⟨((fiberEquiv f (add X Y).dims j).symm (idx₂ j) i).1 - X.dims i.1,
              by rcases i with ⟨ii, hii⟩
                 subst hii
                 have hge := h2b ii
                 have hlt := ((fiberEquiv f (add X Y).dims (f ii)).symm (idx₂ (f ii)) ⟨ii, rfl⟩).2
                 dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, add] at hge hlt ⊢
                 omega⟩)
        let idx₁ : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) := fun j =>
          ⟨(relabel f X).dims j + (vY j).1, by have := (vY j).2; omega⟩
        refine ⟨idx₁, funext fun j => ?_⟩
        have hge : ¬ (idx₁ j).1 < (relabel f X).dims j := by dsimp only [idx₁]; omega
        dsimp only [emb]
        rw [dif_neg hge]
        have hmk : (⟨(idx₁ j).1 - ∏ i : { i : Fin d₁ // f i = j }, X.dims i.1,
            by have := (vY j).2; dsimp only [idx₁, relabel] at this ⊢; omega⟩ :
            Fin (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1)) = vY j := by
          apply Fin.ext; dsimp only [idx₁, relabel]; omega
        conv_rhs => rw [← (fiberEquiv f (add X Y).dims j).apply_symm_apply (idx₂ j)]
        congr 1; funext ⟨ii, hii⟩; subst hii; apply Fin.ext; dsimp only []
        rw [hmk]; simp only [vY, Equiv.symm_apply_apply]
        have hge' := h2b ii; dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at hge'; omega
      · rw [dif_neg h1b, dif_neg h2b]

/-! ### Closure lemmas and site-moving restriction on `CoordObj` -/

/-- Functoriality of `close` under `ORestrict`: if `X ≤_O Y`, then `close X ξ ≤_O close Y ξ'`. -/
private lemma oRestrict_close [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (hadd : ∀ a ∈ O, ∀ b ∈ O, a + b ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {m : ℕ} {X Y : CoordObj K (d + m)} (hXY : ORestrict O X Y)
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K) (hξO : ∀ r j, ξ r j ∈ O) :
    ∃ ξ' : ∀ r : Fin m, Fin (Y.dims (Fin.natAdd d r)) → K,
      (∀ r j, ξ' r j ∈ O) ∧ ORestrict O (close X ξ) (close Y ξ') := by
  obtain ⟨M, hMO, hM⟩ := hXY
  have hsumO : ∀ {ι : Type} (t : Finset ι) (g : ι → K), (∀ i ∈ t, g i ∈ O) → (∑ i ∈ t, g i) ∈ O := by
    intro ι t g hg
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ (hg a (Finset.mem_insert_self _ _)) _
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  let ξ' : ∀ r : Fin m, Fin (Y.dims (Fin.natAdd d r)) → K :=
    fun r j => ∑ i : Fin (X.dims (Fin.natAdd d r)), M (Fin.natAdd d r) i j * ξ r i
  refine ⟨ξ', fun r j => hsumO _ _ fun i _ => hmul _ (hMO _ _ _) _ (hξO r i),
    fun i => M (Fin.castAdd m i), fun i a b => hMO (Fin.castAdd m i) a b, ?_⟩
  intro idx_d
  change ∑ idx_m, X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m) *
      ∏ r, ξ r (idx_m r) =
    ∑ idx_d', (∑ idx_m', Y.entry (Fin.addCases (motive := fun s => Fin (Y.dims s)) idx_d' idx_m') *
      ∏ r, ξ' r (idx_m' r)) * ∏ i, M (Fin.castAdd m i) (idx_d i) (idx_d' i)
  let eY : ((∀ i : Fin d, Fin (Y.dims (Fin.castAdd m i))) ×
      (∀ r : Fin m, Fin (Y.dims (Fin.natAdd d r)))) ≃ (∀ s : Fin (d + m), Fin (Y.dims s)) :=
    { toFun := fun p => Fin.addCases (motive := fun s => Fin (Y.dims s)) p.1 p.2
      invFun := fun idx => (fun i => idx (Fin.castAdd m i), fun r => idx (Fin.natAdd d r))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by simp) (funext fun r => by simp)
      right_inv := fun idx => funext fun s =>
        Fin.addCases (motive := fun s =>
          Fin.addCases (motive := fun s => Fin (Y.dims s))
            (fun i => idx (Fin.castAdd m i)) (fun r => idx (Fin.natAdd d r)) s = idx s)
          (fun i => by simp) (fun r => by simp) s }
  have hLHS : (∑ idx_m : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)),
      X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m) *
        ∏ r : Fin m, ξ r (idx_m r)) =
      ∑ idx₂ : ∀ s : Fin (d + m), Fin (Y.dims s),
        Y.entry idx₂ * (∏ i : Fin d, M (Fin.castAdd m i) (idx_d i) (idx₂ (Fin.castAdd m i))) *
        ∏ r : Fin m, ξ' r (idx₂ (Fin.natAdd d r)) := by
    simp_rw [hM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    have hsplit : ∀ idx_m : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)),
        (Y.entry idx₂ * ∏ s : Fin (d + m),
          M s (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m s) (idx₂ s)) *
          ∏ r : Fin m, ξ r (idx_m r) =
        Y.entry idx₂ * (∏ i : Fin d, M (Fin.castAdd m i) (idx_d i) (idx₂ (Fin.castAdd m i))) *
          ∏ r : Fin m, (M (Fin.natAdd d r) (idx_m r) (idx₂ (Fin.natAdd d r)) * ξ r (idx_m r)) := by
      intro idx_m
      rw [Fin.prod_univ_add (b := m) (f := fun s : Fin (d + m) =>
        M s (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m s) (idx₂ s))]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum (fun r i => M (Fin.natAdd d r) i (idx₂ (Fin.natAdd d r)) * ξ r i)).symm
  rw [hLHS]
  symm
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eY _ _ fun ⟨idx_d', idx_m'⟩ => ?_
  simp only [eY, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right]
  ring

/-- `relabel (Fin.castAdd m) (close X ξ) ≤_O X` for every `O`-closure `ξ`. -/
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

/-- Closure of a Kronecker product via tensor-product functionals equals Kronecker product of closures. -/
private lemma close_kron [CommSemiring K] {m : ℕ}
    (X Y : CoordObj K (d + m))
    (ξ₁ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K)
    (ξ₂ : ∀ r : Fin m, Fin (Y.dims (Fin.natAdd d r)) → K) :
    close (kron X Y) (fun r j =>
        ξ₁ r (finProdFinEquiv.symm j).1 * ξ₂ r (finProdFinEquiv.symm j).2) =
      kron (close X ξ₁) (close Y ξ₂) := by
  cases X with | mk n₁ c₁ =>
  cases Y with | mk n₂ c₂ =>
  dsimp only [close, kron]
  congr 1
  funext idx_d
  change ∑ idx_m : ∀ r : Fin m, Fin (n₁ (Fin.natAdd d r) * n₂ (Fin.natAdd d r)),
      kronCoord c₁ c₂ (Fin.addCases (motive := fun s => Fin (n₁ s * n₂ s)) idx_d idx_m) *
      ∏ r : Fin m, (ξ₁ r (finProdFinEquiv.symm (idx_m r)).1 * ξ₂ r (finProdFinEquiv.symm (idx_m r)).2) =
    (∑ idx_m₁, c₁ (Fin.addCases (motive := fun s => Fin (n₁ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).1) idx_m₁) * ∏ r, ξ₁ r (idx_m₁ r)) *
    (∑ idx_m₂, c₂ (Fin.addCases (motive := fun s => Fin (n₂ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).2) idx_m₂) * ∏ r, ξ₂ r (idx_m₂ r))
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : ((∀ r : Fin m, Fin (n₁ (Fin.natAdd d r))) ×
      (∀ r : Fin m, Fin (n₂ (Fin.natAdd d r)))) ≃
      (∀ r : Fin m, Fin (n₁ (Fin.natAdd d r) * n₂ (Fin.natAdd d r))) :=
    { toFun := fun p r => finProdFinEquiv (p.1 r, p.2 r)
      invFun := fun idx_m => (fun r => (finProdFinEquiv.symm (idx_m r)).1,
        fun r => (finProdFinEquiv.symm (idx_m r)).2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun r => by simp) (funext fun r => by simp)
      right_inv := fun idx_m => funext fun r => finProdFinEquiv.apply_symm_apply _ }
  symm
  refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
  have h1 : (fun s : Fin (d + m) =>
      (finProdFinEquiv.symm (Fin.addCases (motive := fun s => Fin (n₁ s * n₂ s))
        idx_d (e (a, b)) s)).1) =
      Fin.addCases (motive := fun s => Fin (n₁ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).1) a := funext fun s =>
    Fin.addCases (motive := fun s => (finProdFinEquiv.symm
        (Fin.addCases (motive := fun s => Fin (n₁ s * n₂ s)) idx_d (e (a, b)) s)).1 =
      Fin.addCases (motive := fun s => Fin (n₁ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).1) a s)
      (fun i => by simp) (fun r => by simp [e]) s
  have h2 : (fun s : Fin (d + m) =>
      (finProdFinEquiv.symm (Fin.addCases (motive := fun s => Fin (n₁ s * n₂ s))
        idx_d (e (a, b)) s)).2) =
      Fin.addCases (motive := fun s => Fin (n₂ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).2) b := funext fun s =>
    Fin.addCases (motive := fun s => (finProdFinEquiv.symm
        (Fin.addCases (motive := fun s => Fin (n₁ s * n₂ s)) idx_d (e (a, b)) s)).2 =
      Fin.addCases (motive := fun s => Fin (n₂ s))
        (fun i => (finProdFinEquiv.symm (idx_d i)).2) b s)
      (fun i => by simp) (fun r => by simp [e]) s
  change (c₁ _ * ∏ r, ξ₁ r (a r)) * (c₂ _ * ∏ r, ξ₂ r (b r)) =
    (c₁ _ * c₂ _) * ∏ r, (ξ₁ r (finProdFinEquiv.symm (e (a, b) r)).1 *
      ξ₂ r (finProdFinEquiv.symm (e (a, b) r)).2)
  rw [h1, h2]
  simp only [e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib]
  ring

/-- Closure of a direct sum splits EXACTLY as the direct sum of the two closures! -/
private lemma close_add [CommSemiring K] (hd : 0 < d) {m : ℕ}
    (X Y : CoordObj K (d + m))
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r) + Y.dims (Fin.natAdd d r)) → K) :
    let ξ₁ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K :=
      fun r j => ξ r ⟨j.1, by have := j.2; omega⟩
    let ξ₂ : ∀ r : Fin m, Fin (Y.dims (Fin.natAdd d r)) → K :=
      fun r j => ξ r ⟨X.dims (Fin.natAdd d r) + j.1, by have := j.2; omega⟩
    close (add X Y) ξ = add (close X ξ₁) (close Y ξ₂) := by
  intro ξ₁ ξ₂
  cases X with | mk n₁ c₁ =>
  cases Y with | mk n₂ c₂ =>
  dsimp only [close, add]
  congr 1
  funext idx_d
  change ∑ idx_m : ∀ r : Fin m, Fin (n₁ (Fin.natAdd d r) + n₂ (Fin.natAdd d r)),
      addCoord c₁ c₂ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m) *
      ∏ r, ξ r (idx_m r) =
    addCoord (closeCoord c₁ ξ₁) (closeCoord c₂ ξ₂) idx_d
  dsimp only [addCoord]
  by_cases h1d : ∀ i : Fin d, (idx_d i).1 < n₁ (Fin.castAdd m i)
  · rw [dif_pos h1d]
    let emb : (∀ r : Fin m, Fin (n₁ (Fin.natAdd d r))) →
        (∀ r : Fin m, Fin (n₁ (Fin.natAdd d r) + n₂ (Fin.natAdd d r))) :=
      fun a r => ⟨(a r).1, by have := (a r).2; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => funext fun r =>
      Fin.ext (congrArg (fun f => (f r).1) h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1all : ∀ s : Fin (d + m),
          (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1 < n₁ s :=
        Fin.addCases (motive := fun s =>
            (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1 < n₁ s)
          (fun i => by simp [h1d i]) (fun r => by simp [emb])
      rw [dif_pos h1all]
      congr 1
      · congr 1; funext s
        refine Fin.addCases (motive := fun s =>
            (⟨(Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1, h1all s⟩ : Fin (n₁ s)) =
            Fin.addCases (motive := fun s => Fin (n₁ s)) (fun i => ⟨(idx_d i).1, h1d i⟩) a s)
          (fun i => by apply Fin.ext; simp) (fun r => by apply Fin.ext; simp [emb]) s
    · intro idx_m _ hnot
      have hnot1 : ¬ ∀ s : Fin (d + m),
          (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 < n₁ s := by
        intro hall; apply hnot
        refine Finset.mem_image.mpr ⟨fun r => ⟨(idx_m r).1, ?_⟩, Finset.mem_univ _,
          funext fun r => Fin.ext rfl⟩
        simpa using hall (Fin.natAdd d r)
      have hnot2 : ¬ ∀ s : Fin (d + m),
          n₁ s ≤ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 := by
        intro hall
        have h := hall (Fin.castAdd m ⟨0, hd⟩)
        simp only [Fin.addCases_left] at h
        have := h1d ⟨0, hd⟩; omega
      rw [dif_neg hnot1, dif_neg hnot2, zero_mul]
  · by_cases h2d : ∀ i : Fin d, n₁ (Fin.castAdd m i) ≤ (idx_d i).1
    · rw [dif_neg h1d, dif_pos h2d]
      let emb : (∀ r : Fin m, Fin (n₂ (Fin.natAdd d r))) →
          (∀ r : Fin m, Fin (n₁ (Fin.natAdd d r) + n₂ (Fin.natAdd d r))) :=
        fun a r => ⟨n₁ (Fin.natAdd d r) + (a r).1, by have := (a r).2; omega⟩
      have hemb_inj : Function.Injective emb := fun a b h => funext fun r =>
        Fin.ext (by have := congrArg (fun f => (f r).1) h; dsimp only [emb] at this; omega)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1not : ¬ ∀ s : Fin (d + m),
            (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1 < n₁ s := by
          intro hall; have h := hall (Fin.castAdd m ⟨0, hd⟩); simp only [Fin.addCases_left] at h
          have := h2d ⟨0, hd⟩; omega
        have h2all : ∀ s : Fin (d + m),
            n₁ s ≤ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1 :=
          Fin.addCases (motive := fun s =>
              n₁ s ≤ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1)
            (fun i => by simp [h2d i]) (fun r => by simp [emb])
        rw [dif_neg h1not, dif_pos h2all]
        congr 1
        · congr 1; funext s; apply Fin.ext
          refine Fin.addCases (motive := fun s =>
              (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d (emb a) s).1 - n₁ s =
              (Fin.addCases (motive := fun s => Fin (n₂ s))
                (fun i => ⟨(idx_d i).1 - n₁ (Fin.castAdd m i),
                  by have := (idx_d i).2; have := h2d i; omega⟩) a s).1)
            (fun i => by simp) (fun r => by simp [emb]) s
      · intro idx_m _ hnot
        have hnot1 : ¬ ∀ s : Fin (d + m),
            (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 < n₁ s := by
          intro hall; have h := hall (Fin.castAdd m ⟨0, hd⟩); simp only [Fin.addCases_left] at h
          have := h2d ⟨0, hd⟩; omega
        have hnot2 : ¬ ∀ s : Fin (d + m),
            n₁ s ≤ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 := by
          intro hall; apply hnot
          refine Finset.mem_image.mpr ⟨fun r => ⟨(idx_m r).1 - n₁ (Fin.natAdd d r), by
              have h := hall (Fin.natAdd d r); simp only [Fin.addCases_right] at h
              have := (idx_m r).2; omega⟩, Finset.mem_univ _, funext fun r => Fin.ext (by
              have h := hall (Fin.natAdd d r); simp only [Fin.addCases_right] at h
              dsimp only [emb]; omega)⟩
        rw [dif_neg hnot1, dif_neg hnot2, zero_mul]
    · rw [dif_neg h1d, dif_neg h2d]
      push Not at h1d h2d
      obtain ⟨i₁, hi₁⟩ := h1d
      obtain ⟨i₂, hi₂⟩ := h2d
      refine Finset.sum_eq_zero fun idx_m _ => ?_
      have hnot1 : ¬ ∀ s : Fin (d + m),
          (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 < n₁ s := by
        intro hall; have h := hall (Fin.castAdd m i₁); simp only [Fin.addCases_left] at h; omega
      have hnot2 : ¬ ∀ s : Fin (d + m),
          n₁ s ≤ (Fin.addCases (motive := fun s => Fin (n₁ s + n₂ s)) idx_d idx_m s).1 := by
        intro hall; have h := hall (Fin.castAdd m i₂); simp only [Fin.addCases_left] at h; omega
      rw [dif_neg hnot1, dif_neg hnot2, zero_mul]

/-- Moving one leg of `X` from site `b` to site `a` restricts from `X ⊗ edge a b q` via `{0, 1}`-matrices!
Here `a ≠ b`, `X` has dimension `1` at `a` and dimension `q` at `b`, and `X_moved` swaps `a` and `b`. -/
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

/-! ### Valued fields and `ValuedPrice` on `CoordObj` -/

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

private lemma neg_mem_O {a : K} (ha : a ∈ V.O) : -a ∈ V.O := by
  change (0 : WithTop ℚ) ≤ V.ν (-a); rw [V.ν_neg]; exact ha

private lemma inv_mem_O_of_ν_zero {a : K} (ha : V.ν a = 0) : a ≠ 0 ∧ a⁻¹ ∈ V.O := by
  have hne : a ≠ 0 := fun h => by rw [h, V.ν_zero] at ha; exact WithTop.top_ne_coe ha
  refine ⟨hne, ?_⟩
  have hinv_ne : V.ν a⁻¹ ≠ ⊤ := fun h => inv_ne_zero hne ((V.ν_eq_top_iff _).mp h)
  cases h : V.ν a⁻¹ with
  | top => exact absurd h hinv_ne
  | coe q =>
    have hmul := V.ν_mul a a⁻¹
    rw [mul_inv_cancel₀ hne, V.ν_one, ha, h, zero_add] at hmul
    have hq : q = 0 := WithTop.coe_injective hmul.symm
    change (0 : WithTop ℚ) ≤ V.ν a⁻¹
    rw [h, hq]; exact le_rfl

private lemma ν_eq_coe_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ q : ℚ, V.ν a = ↑q := by
  have hne : V.ν a ≠ ⊤ := fun h => ha ((V.ν_eq_top_iff a).mp h)
  cases h : V.ν a with
  | top => exact absurd h hne
  | coe q => exact ⟨q, rfl⟩

/-- Minimum entry valuation of a nonzero coordinate tensor. -/
private lemma exists_min_ν {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) :
    ∃ q : ℚ, (∀ idx, (q : WithTop ℚ) ≤ V.ν (X.entry idx)) ∧
      ∃ idx₀, V.ν (X.entry idx₀) = ↑q := by
  let S : Finset (WithTop ℚ) := Finset.univ.image (fun idx => V.ν (X.entry idx))
  obtain ⟨idx₁, hidx₁⟩ := hX
  have hS_ne : S.Nonempty := ⟨V.ν (X.entry idx₁), Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, rfl⟩⟩
  let m := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨idx₀, _, hidx₀⟩ := Finset.mem_image.mp hm_mem
  have hm_le : ∀ idx, m ≤ V.ν (X.entry idx) := fun idx =>
    Finset.min'_le S _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩)
  obtain ⟨q₁, hq₁⟩ := V.ν_eq_coe_of_ne_zero hidx₁
  have hm_lt_top : m ≠ ⊤ := by
    intro htop
    have hle := hm_le idx₁
    rw [htop, hq₁] at hle
    exact not_lt_of_ge hle (WithTop.coe_lt_top q₁)
  cases hm : m with
  | top => exact absurd hm hm_lt_top
  | coe q =>
    refine ⟨q, fun idx => ?_, idx₀, ?_⟩
    · have := hm_le idx; rwa [hm] at this
    · rw [hidx₀, hm]

/-- Concrete choice of minimum entry valuation `νMin V hX : ℚ` for a nonzero `CoordObj`. -/
private noncomputable def νMin {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) : ℚ :=
  (V.exists_min_ν hX).choose

private lemma νMin_le {d : ℕ} {X : CoordObj K d} (hX : X.NeZero)
    (idx : ∀ s : Fin d, Fin (X.dims s)) :
    (V.νMin hX : WithTop ℚ) ≤ V.ν (X.entry idx) :=
  (V.exists_min_ν hX).choose_spec.1 idx

private lemma νMin_attained {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) :
    ∃ idx₀, V.ν (X.entry idx₀) = ↑(V.νMin hX) :=
  (V.exists_min_ν hX).choose_spec.2

/-- After rescaling by `tPow (-νMin X)`, `X` has all entries in `O` and a unit entry,
so `one ≤_O tPow (-νMin X) • X ≤_O diag (∏ dims)`. -/
private lemma normalized_sandwiched {d : ℕ} (hd : 0 < d) {X : CoordObj K d} (hX : X.NeZero) :
    let X' := CoordObj.smul (V.tPow (-V.νMin hX)) X
    (∀ idx, X'.entry idx ∈ V.O) ∧
    CoordObj.ORestrict V.O CoordObj.one X' ∧
    CoordObj.ORestrict V.O X' (CoordObj.diag (∏ s : Fin d, X.dims s)) := by
  intro X'
  have hO : ∀ idx, X'.entry idx ∈ V.O := fun idx => by
    change (0 : WithTop ℚ) ≤ V.ν (V.tPow (-V.νMin hX) * X.entry idx)
    rw [V.ν_mul, V.ν_tPow]
    have hle := V.νMin_le hX idx
    cases h : V.ν (X.entry idx) with
    | top => simp
    | coe r =>
      rw [h] at hle
      have hqr : V.νMin hX ≤ r := WithTop.coe_le_coe.mp hle
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
  obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained hX
  have hν0 : V.ν (X'.entry idx₀) = 0 := by
    change V.ν (V.tPow (-V.νMin hX) * X.entry idx₀) = 0
    rw [V.ν_mul, V.ν_tPow, hidx₀, ← WithTop.coe_add, neg_add_cancel]; rfl
  obtain ⟨hne, hinvO⟩ := V.inv_mem_O_of_ν_zero hν0
  refine ⟨hO, CoordObj.oRestrict_one_of_unit V.zero_mem_O V.one_mem_O hd hinvO (mul_inv_cancel₀ hne),
    CoordObj.oRestrict_le_diag_of_O V.zero_mem_O V.one_mem_O hd hO⟩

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

/-- Bounds `-νMin X ≤ P.val X ≤ -νMin X + D * ∑ log dims` for every nonzero `CoordObj`. -/
private lemma val_bounds (P : ValuedPrice V D d) (hd : 0 < d)
    {X : CoordObj K d} (hX : X.NeZero) :
    -(V.νMin hX : ℝ) ≤ P.val X ∧
      P.val X ≤ -(V.νMin hX : ℝ) + D * ∑ s : Fin d, Real.log (X.dims s : ℝ) := by
  obtain ⟨_, h1, h2⟩ := V.normalized_sandwiched hd hX
  let q := V.νMin hX
  have hX'_ne : (CoordObj.smul (V.tPow (-q)) X).NeZero := by
    obtain ⟨idx, hidx⟩ := hX
    have ht_ne : V.tPow (-q) ≠ 0 := fun h => by
      have := V.ν_tPow (-q); rw [h, V.ν_zero] at this; exact WithTop.top_ne_coe this
    exact ⟨idx, mul_ne_zero ht_ne hidx⟩
  have hval' : P.val (CoordObj.smul (V.tPow (-q)) X) = P.val X + (q : ℝ) := by
    rw [P.smul_val (V.tPow (-q)) (-q) (V.ν_tPow (-q)) hX]; push_cast; ring
  have hlow : 0 ≤ P.val (CoordObj.smul (V.tPow (-q)) X) := by
    rw [← P.val_one]
    exact P.mono ⟨fun _ => 0, one_ne_zero⟩ h1
  have hN_pos : 0 < ∏ s : Fin d, X.dims s := by
    obtain ⟨idx, _⟩ := hX
    exact Finset.prod_pos fun s _ => Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ idx s)
  have hhigh : P.val (CoordObj.smul (V.tPow (-q)) X) ≤
      D * Real.log ((∏ s : Fin d, X.dims s : ℕ) : ℝ) := by
    rw [← P.diag_val (∏ s : Fin d, X.dims s) hN_pos]
    exact P.mono hX'_ne h2
  have hlog : Real.log ((∏ s : Fin d, X.dims s : ℕ) : ℝ) = ∑ s : Fin d, Real.log (X.dims s : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro s _
    obtain ⟨idx, _⟩ := hX
    exact Nat.cast_ne_zero.mpr (fun h0 => Fin.elim0 (h0 ▸ idx s))
  rw [hlog] at hhigh
  constructor <;> linarith

/-- Pull back a `ValuedPrice V D d₂` along a SURJECTIVE map `f : Fin d₁ → Fin d₂`. -/
private noncomputable def pullback {d₂ : ℕ} (P : ValuedPrice V D d₂) (hd₂ : 0 < d₂)
    {d₁ : ℕ} (f : Fin d₁ → Fin d₂) (hf : Function.Surjective f) : ValuedPrice V D d₁ where
  val X := P.val (CoordObj.relabel f X)
  mono hX hXY := P.mono (CoordObj.relabel_neZero f hX)
    (CoordObj.oRestrict_relabel V.one_mem_O (fun _ ha _ hb => V.mul_mem_O ha hb) f hXY)
  kron_add {X Y} hX hY := by
    have hk_ne : (CoordObj.kron X Y).NeZero := by
      obtain ⟨i₁, h₁⟩ := hX; obtain ⟨i₂, h₂⟩ := hY
      exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
        change X.entry _ * Y.entry _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩
    have hkr_ne : (CoordObj.kron (CoordObj.relabel f X) (CoordObj.relabel f Y)).NeZero := by
      obtain ⟨i₁, h₁⟩ := CoordObj.relabel_neZero f hX
      obtain ⟨i₂, h₂⟩ := CoordObj.relabel_neZero f hY
      exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
        change _ * _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩
    rw [P.val_congr_oIso (CoordObj.relabel_neZero f hk_ne) hkr_ne
      (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f X Y)]
    exact P.kron_add (CoordObj.relabel_neZero f hX) (CoordObj.relabel_neZero f hY)
  direct_add {X Y} hX hY := by
    have ha_ne : (CoordObj.add X Y).NeZero := by
      obtain ⟨i₁, h₁⟩ := hX
      refine ⟨fun s => ⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩, ?_⟩
      change CoordObj.addCoord X.entry Y.entry _ ≠ 0
      have hlt : ∀ s, (⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩ :
          Fin (X.dims s + Y.dims s)).1 < X.dims s := fun s => (i₁ s).2
      dsimp only [CoordObj.addCoord]
      rw [dif_pos hlt]
      exact h₁
    have har_ne : (CoordObj.add (CoordObj.relabel f X) (CoordObj.relabel f Y)).NeZero := by
      obtain ⟨i₁, h₁⟩ := CoordObj.relabel_neZero f hX
      refine ⟨fun s => ⟨(i₁ s).1, by have hlt := (i₁ s).2; dsimp only [CoordObj.add] at hlt ⊢; omega⟩, ?_⟩
      change CoordObj.addCoord _ _ _ ≠ 0
      have hlt : ∀ s, (⟨(i₁ s).1, by have h := (i₁ s).2; dsimp only [CoordObj.add] at h ⊢; omega⟩ :
          Fin ((CoordObj.relabel f X).dims s + (CoordObj.relabel f Y).dims s)).1 <
          (CoordObj.relabel f X).dims s := fun s => (i₁ s).2
      simp only [CoordObj.addCoord, dif_pos hlt]; exact h₁
    rw [← P.val_congr_oIso har_ne (CoordObj.relabel_neZero f ha_ne)
      (CoordObj.oIso_relabel_add_of_surj V.zero_mem_O V.one_mem_O hd₂ hf X Y)]
    exact P.direct_add (CoordObj.relabel_neZero f hX) (CoordObj.relabel_neZero f hY)
  diag_val q hq := by
    have hd_ne : ∀ k, (CoordObj.diag (K := K) (d := k) q).NeZero := fun k =>
      ⟨fun _ => ⟨0, hq⟩, by simp [CoordObj.diag, CoordObj.diagCoord]⟩
    rw [← P.val_congr_oIso (hd_ne d₂) (CoordObj.relabel_neZero f (hd_ne d₁))
      (CoordObj.oIso_relabel_diag_of_surj V.zero_mem_O V.one_mem_O hf q)]
    exact P.diag_val q hq
  smul_val a q hq {X} hX := by
    have heq : CoordObj.relabel f (CoordObj.smul a X) = CoordObj.smul a (CoordObj.relabel f X) := rfl
    rw [heq]
    exact P.smul_val a q hq (CoordObj.relabel_neZero f hX)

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

private lemma add_neZero_right (hd : 0 < d) {X Y : CoordObj K d} (hY : Y.NeZero) :
    (CoordObj.add X Y).NeZero := by
  obtain ⟨i₂, h₂⟩ := hY
  refine ⟨fun s => ⟨X.dims s + (i₂ s).1, by show X.dims s + (i₂ s).1 < X.dims s + Y.dims s; have := (i₂ s).2; omega⟩, ?_⟩
  change CoordObj.addCoord X.entry Y.entry _ ≠ 0
  have h1 : ¬ ∀ s, (⟨X.dims s + (i₂ s).1, by show X.dims s + (i₂ s).1 < X.dims s + Y.dims s; have := (i₂ s).2; omega⟩ :
      Fin (X.dims s + Y.dims s)).1 < X.dims s := fun hall => by
    have := hall ⟨0, hd⟩; dsimp only [] at this; omega
  have h2 : ∀ s, X.dims s ≤ (⟨X.dims s + (i₂ s).1, by show X.dims s + (i₂ s).1 < X.dims s + Y.dims s; have := (i₂ s).2; omega⟩ :
      Fin (X.dims s + Y.dims s)).1 := fun s => Nat.le_add_right _ _
  dsimp only [CoordObj.addCoord]; rw [dif_neg h1, dif_pos h2]
  convert h₂ using 1; congr 1; funext s; apply Fin.ext; simp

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

/-- Every `O`-closure of `kronPow X n` has minimum valuation `≥ n * νMin X`, hence bounded `P.val / n`. -/
private lemma val_close_kronPow_le (P : ValuedPrice V D d) (_hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) {n : ℕ} (hn : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K) (hξO : ∀ j i, ξ j i ∈ V.O)
    (hcl_ne : (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero) :
    P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) ≤
      -(V.νMin hX : ℝ) + D * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let q := V.νMin hX
  have hpow_ν : ∀ (k : ℕ) (idx : ∀ s : Fin (d + m), Fin (X.dims s ^ k)),
      ((k * q : ℚ) : WithTop ℚ) ≤ V.ν ((CoordObj.kronPow X k).entry idx) := by
    intro k; induction k with
    | zero =>
      intro idx
      change _ ≤ V.ν (1 : K)
      rw [V.ν_one]; simp
    | succ k ih =>
      intro idx
      change _ ≤ V.ν ((CoordObj.kronPow X k).entry _ * X.entry _)
      rw [V.ν_mul]
      have h1 := ih (fun s => (finProdFinEquiv.symm (idx s)).1)
      have h2 := V.νMin_le hX (fun s => (finProdFinEquiv.symm (idx s)).2)
      have hsum := add_le_add h1 h2
      rw [← WithTop.coe_add] at hsum
      have hqeq : ((k + 1 : ℕ) : ℚ) * q = (k : ℚ) * q + q := by push_cast; ring
      rwa [hqeq]
  have hcl_ν : ∀ idx_d, (((n : ℚ) * q : ℚ) : WithTop ℚ) ≤
      V.ν ((CoordObj.close (CoordObj.kronPow X n) ξ).entry idx_d) := by
    intro idx_d
    change _ ≤ V.ν (∑ idx_m : (∀ r : Fin m, Fin (X.dims (Fin.natAdd d r) ^ n)),
      (CoordObj.kronPow X n).entry (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m) *
        ∏ r, ξ r (idx_m r))
    have hsum_ge : ∀ {ι : Type} (t : Finset ι) (g : ι → K) (b : WithTop ℚ),
        (∀ i ∈ t, b ≤ V.ν (g i)) → b ≤ V.ν (∑ i ∈ t, g i) := by
      intro ι t g b hg
      induction t using Finset.induction_on with
      | empty => simp [V.ν_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (le_min (hg a (Finset.mem_insert_self _ _))
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))) (V.ν_add _ _)
    refine hsum_ge Finset.univ _ _ fun idx_m _ => ?_
    rw [V.ν_mul]
    have hprod_O : (0 : WithTop ℚ) ≤ V.ν (∏ r : Fin m, ξ r (idx_m r)) := by
      have hprodO : ∀ {ι : Type} (t : Finset ι) (g : ι → K),
          (∀ i ∈ t, g i ∈ V.O) → (∏ i ∈ t, g i) ∈ V.O := by
        intro ι t g hg
        induction t using Finset.induction_on with
        | empty => simpa using V.one_mem_O
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          exact V.mul_mem_O (hg a (Finset.mem_insert_self _ _))
            (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      exact hprodO Finset.univ (fun r => ξ r (idx_m r)) (fun r _ => hξO r _)
    have h1 := hpow_ν n (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m)
    simpa only [add_zero] using add_le_add h1 hprod_O
  have hmin_ge : (n : ℚ) * q ≤ V.νMin hcl_ne := by
    obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained hcl_ne
    have h := hcl_ν idx₀
    rw [hidx₀] at h
    exact WithTop.coe_le_coe.mp h
  have hbd := (P.val_bounds hd hcl_ne).2
  have hlog_eq : ∑ i : Fin d, Real.log ((CoordObj.close (CoordObj.kronPow X n) ξ).dims i : ℝ) =
      (n : ℝ) * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Real.log ((X.dims (Fin.castAdd m i) ^ n : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_eq] at hbd
  have hmin_r : (n : ℝ) * (q : ℝ) ≤ (V.νMin hcl_ne : ℝ) := by exact_mod_cast hmin_ge
  rw [div_le_iff₀ hn_pos]
  nlinarith

private lemma betaVal_set_nonempty (P : ValuedPrice V D d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }.Nonempty := by
  obtain ⟨idx₀, hidx₀⟩ := kronPow_neZero hX 1
  obtain ⟨ξ, hξO, hξeq⟩ := exists_O_close_at_entry (V := V) (CoordObj.kronPow X 1) idx₀
  exact ⟨_, 1, Nat.one_pos, ξ, hξO, ⟨fun i => idx₀ (Fin.castAdd m i), by rw [hξeq]; exact hidx₀⟩, rfl⟩

private lemma betaVal_set_bddAbove (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) } :=
  ⟨-(V.νMin hX : ℝ) + D * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ), by
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    exact P.val_close_kronPow_le hD hd hX hn ξ hξO hcl_ne⟩

private lemma le_betaVal (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) {n : ℕ} (hn : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K) (hξO : ∀ j i, ξ j i ∈ V.O)
    (hcl_ne : (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero) :
    P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) ≤ P.betaVal X :=
  le_csSup (P.betaVal_set_bddAbove hD hd hX) ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩

private lemma betaVal_bounds (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    -(V.νMin hX : ℝ) ≤ P.betaVal X ∧
      P.betaVal X ≤ -(V.νMin hX : ℝ) + D * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ) := by
  constructor
  · obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained hX
    have hidx1_eq : ∃ idx₁, V.ν ((CoordObj.kronPow X 1).entry idx₁) = ↑(V.νMin hX) := by
      refine ⟨fun s => finProdFinEquiv (⟨0, by simp⟩, idx₀ s), ?_⟩
      change V.ν ((1 : K) * X.entry _) = _
      simp only [one_mul, Equiv.symm_apply_apply]; exact hidx₀
    obtain ⟨idx₁, hidx₁⟩ := hidx1_eq
    obtain ⟨ξ, hξO, hξeq⟩ := exists_O_close_at_entry (V := V) (CoordObj.kronPow X 1) idx₁
    have hne : (CoordObj.close (CoordObj.kronPow X 1) ξ).NeZero := by
      refine ⟨fun i => idx₁ (Fin.castAdd m i), ?_⟩
      rw [hξeq]
      intro h0; rw [h0, V.ν_zero] at hidx₁; exact WithTop.top_ne_coe hidx₁
    have hmin_le : V.νMin hne ≤ V.νMin hX := by
      have hle := V.νMin_le hne (fun i => idx₁ (Fin.castAdd m i))
      rw [hξeq, hidx₁] at hle
      exact WithTop.coe_le_coe.mp hle
    have hlow := (P.val_bounds hd hne).1
    have hle := P.le_betaVal hD hd hX Nat.one_pos ξ hξO hne
    rw [Nat.cast_one, div_one] at hle
    have hmin_r : (V.νMin hne : ℝ) ≤ (V.νMin hX : ℝ) := by exact_mod_cast hmin_le
    linarith
  · exact csSup_le (P.betaVal_set_nonempty hX) (by
      rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
      exact P.val_close_kronPow_le hD hd hX hn ξ hξO hcl_ne)

private lemma oIso_kronPow_one (X : CoordObj K d) :
    CoordObj.OIso V.O (CoordObj.kronPow X 1) X := by
  refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
    (fun s => (finCongr (pow_one (X.dims s)))) (fun idx => ?_)
  change (1 : K) * X.entry (fun s => (finProdFinEquiv.symm (idx s)).2) = X.entry (fun s => finCongr (pow_one (X.dims s)) (idx s))
  rw [one_mul]
  congr 1; funext s; apply Fin.ext
  have hval : ((finProdFinEquiv.symm (idx s)).1).1 = 0 := by
    have hlt : ((finProdFinEquiv.symm (idx s)).1).1 < 1 := ((finProdFinEquiv.symm (idx s)).1).2
    omega
  have happ : (idx s).1 = ((finProdFinEquiv.symm (idx s)).2).1 := by
    have h1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (idx s))
    have h2 : (finProdFinEquiv (finProdFinEquiv.symm (idx s))).1 =
        ((finProdFinEquiv.symm (idx s)).2).1 := by
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
      simp
    omega
  simp only [finCongr_apply, Fin.val_cast]
  omega

private lemma oRestrict_kronPow {X Y : CoordObj K d} (hXY : CoordObj.ORestrict V.O X Y) (n : ℕ) :
    CoordObj.ORestrict V.O (CoordObj.kronPow X n) (CoordObj.kronPow Y n) := by
  induction n with
  | zero => exact CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _
  | succ n ih => exact CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih hXY

private lemma betaVal_mono (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X Y : CoordObj K (d + m)} (hX : X.NeZero) (hY : Y.NeZero)
    (hXY : CoordObj.ORestrict V.O X Y) : P.betaVal X ≤ P.betaVal Y := by
  refine csSup_le (P.betaVal_set_nonempty hX) ?_
  rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
  obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
    (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb)
    (oRestrict_kronPow (V := V) hXY n) ξ hξO
  have hcl'_ne : (CoordObj.close (CoordObj.kronPow Y n) ξ').NeZero := by
    obtain ⟨idx₁, hidx₁⟩ := hcl_ne
    obtain ⟨M, _, hM⟩ := hcl_R
    by_contra hall; push Not at hall
    apply hidx₁; rw [hM idx₁]
    exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
  have hle := P.mono hcl_ne hcl_R
  exact le_trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n))
    (P.le_betaVal hD hd hY hn ξ' hξ'O hcl'_ne)

private lemma betaVal_congr_oIso (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X Y : CoordObj K (d + m)} (hX : X.NeZero) (hY : Y.NeZero)
    (hXY : CoordObj.OIso V.O X Y) : P.betaVal X = P.betaVal Y :=
  le_antisymm (P.betaVal_mono hD hd hX hY hXY.1) (P.betaVal_mono hD hd hY hX hXY.2)

/-- `kronPow (kron X Y) n ≅_O kron (kronPow X n) (kronPow Y n)`. -/
private lemma oIso_kronPow_kron (X Y : CoordObj K d) (n : ℕ) :
    CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.kron X Y) n)
      (CoordObj.kron (CoordObj.kronPow X n) (CoordObj.kronPow Y n)) := by
  have htrans : ∀ {A B C : CoordObj K d},
      CoordObj.OIso V.O A B → CoordObj.OIso V.O B C → CoordObj.OIso V.O A C := fun h1 h2 =>
    ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h2.2 h1.2⟩
  have hk_iso : ∀ {A₁ B₁ A₂ B₂ : CoordObj K d},
      CoordObj.OIso V.O A₁ B₁ → CoordObj.OIso V.O A₂ B₂ →
      CoordObj.OIso V.O (CoordObj.kron A₁ A₂) (CoordObj.kron B₁ B₂) := fun h1 h2 =>
    ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.2 h2.2⟩
  induction n with
  | zero =>
    have h0 : ∀ Z : CoordObj K d, CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun s : Fin d => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    rw [h0, h0, h0]
    exact ⟨(CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).2,
      (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1⟩
  | succ n ih =>
    let A := CoordObj.kronPow X n
    let B := CoordObj.kronPow Y n
    have h1 := hk_iso ih ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O (CoordObj.kron X Y),
      CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O (CoordObj.kron X Y)⟩
    have h2 := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O A B (CoordObj.kron X Y)
    have h3a := (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O B X Y)
    have h3b := hk_iso (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O B X)
      ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O Y,
       CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O Y⟩
    have h3c := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O X B Y
    have h3 := htrans ⟨h3a.2, h3a.1⟩ (htrans h3b h3c)
    have h4 := hk_iso ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A,
      CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A⟩ h3
    have h5 := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O A X (CoordObj.kron B Y)
    exact htrans h1 (htrans h2 (htrans h4 ⟨h5.2, h5.1⟩))

/-- `kronPow X (n₁ + n₂) ≅_O kron (kronPow X n₁) (kronPow X n₂)` and `kronPow (kronPow X a) b ≅_O kronPow X (a * b)`. -/
private lemma oIso_kronPow_add (X : CoordObj K d) (n₁ n₂ : ℕ) :
    CoordObj.OIso V.O (CoordObj.kronPow X (n₁ + n₂))
      (CoordObj.kron (CoordObj.kronPow X n₁) (CoordObj.kronPow X n₂)) := by
  have htrans : ∀ {A B C : CoordObj K d},
      CoordObj.OIso V.O A B → CoordObj.OIso V.O B C → CoordObj.OIso V.O A C := fun h1 h2 =>
    ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h2.2 h1.2⟩
  have hk_iso : ∀ {A₁ B₁ A₂ B₂ : CoordObj K d},
      CoordObj.OIso V.O A₁ B₁ → CoordObj.OIso V.O A₂ B₂ →
      CoordObj.OIso V.O (CoordObj.kron A₁ A₂) (CoordObj.kron B₁ B₂) := fun h1 h2 =>
    ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.2 h2.2⟩
  induction n₂ with
  | zero =>
    have h0 : CoordObj.kronPow X 0 = CoordObj.one := by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun s : Fin d => X.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    rw [Nat.add_zero, h0]
    exact ⟨(CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _).2,
      (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _).1⟩
  | succ n₂ ih =>
    have h1 : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow X (n₁ + n₂)) X)
        (CoordObj.kron (CoordObj.kron (CoordObj.kronPow X n₁) (CoordObj.kronPow X n₂)) X) :=
      hk_iso ih ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O X,
        CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O X⟩
    exact htrans h1 (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ _)

private lemma oIso_kronPow_mul (X : CoordObj K d) (a b : ℕ) :
    CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.kronPow X a) b) (CoordObj.kronPow X (a * b)) := by
  have htrans : ∀ {A B C : CoordObj K d},
      CoordObj.OIso V.O A B → CoordObj.OIso V.O B C → CoordObj.OIso V.O A C := fun h1 h2 =>
    ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h2.2 h1.2⟩
  have hk_iso : ∀ {A₁ B₁ A₂ B₂ : CoordObj K d},
      CoordObj.OIso V.O A₁ B₁ → CoordObj.OIso V.O A₂ B₂ →
      CoordObj.OIso V.O (CoordObj.kron A₁ A₂) (CoordObj.kron B₁ B₂) := fun h1 h2 =>
    ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
     CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.2 h2.2⟩
  induction b with
  | zero =>
    have h0 : ∀ Z : CoordObj K d, CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun s : Fin d => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    rw [Nat.mul_zero, h0, h0]
    exact ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _,
      CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _⟩
  | succ b ih =>
    rw [Nat.mul_succ]
    have h1 := hk_iso ih ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O (CoordObj.kronPow X a),
      CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O (CoordObj.kronPow X a)⟩
    have h2 := oIso_kronPow_add (V := V) X (a * b) a
    exact htrans h1 ⟨h2.2, h2.1⟩

/-- Superadditivity of `betaVal`: `betaVal P X + betaVal P Y ≤ betaVal P (kron X Y)`. -/
private lemma betaVal_kron_ge (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X Y : CoordObj K (d + m)} (hX : X.NeZero) (hY : Y.NeZero) :
    P.betaVal X + P.betaVal Y ≤ P.betaVal (CoordObj.kron X Y) := by
  have hstep : ∀ (n₁ n₂ : ℕ), 0 < n₁ → 0 < n₂ →
      ∀ (ξ₁ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n₁) → K)
        (ξ₂ : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n₂) → K),
        (∀ j i, ξ₁ j i ∈ V.O) → (∀ j i, ξ₂ j i ∈ V.O) →
        (CoordObj.close (CoordObj.kronPow X n₁) ξ₁).NeZero →
        (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂).NeZero →
        P.val (CoordObj.close (CoordObj.kronPow X n₁) ξ₁) / (n₁ : ℝ) +
          P.val (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂) / (n₂ : ℝ) ≤
          P.betaVal (CoordObj.kron X Y) := by
    intro n₁ n₂ hn₁ hn₂ ξ₁ ξ₂ hξ₁O hξ₂O hcl₁ hcl₂
    -- Take `n₂`-fold power of the first closure and `n₁`-fold power of the second closure!
    have hpow_close : ∀ {A : CoordObj K (d + m)} (ξ : ∀ j : Fin m, Fin (A.dims (Fin.natAdd d j)) → K)
        (_ : ∀ j i, ξ j i ∈ V.O) (k : ℕ),
        ∃ ξk : ∀ j : Fin m, Fin (A.dims (Fin.natAdd d j) ^ k) → K,
          (∀ j i, ξk j i ∈ V.O) ∧
          CoordObj.close (CoordObj.kronPow A k) ξk = CoordObj.kronPow (CoordObj.close A ξ) k := by
      intro A ξ hξO k
      induction k with
      | zero =>
        refine ⟨fun _ _ => 1, fun _ _ => V.one_mem_O, ?_⟩
        dsimp only [CoordObj.close, CoordObj.kronPow, CoordObj.kronPowCoord]
        have hd1 : (fun i : Fin d => A.dims (Fin.castAdd m i) ^ 0) =
            fun i : Fin d => A.dims (Fin.castAdd m i) ^ 0 := rfl
        congr 1; funext idx_d
        change ∑ idx_m : ∀ r : Fin m, Fin (A.dims (Fin.natAdd d r) ^ 0), (1 : K) * ∏ r, (1 : K) = 1
        rw [Finset.sum_eq_single (fun r : Fin m => (⟨0, by simp⟩ : Fin (A.dims (Fin.natAdd d r) ^ 0)))]
        · simp
        · intro idx_m _ hne; exfalso; apply hne; funext r; apply Fin.ext
          have hlt : (idx_m r).1 < 1 := by simpa only [pow_zero] using (idx_m r).2
          dsimp only []; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k ih =>
        obtain ⟨ξk, hξkO, hξkeq⟩ := ih
        refine ⟨fun r j => ξk r (finProdFinEquiv.symm j).1 * ξ r (finProdFinEquiv.symm j).2,
          fun r j => V.mul_mem_O (hξkO r _) (hξO r _), ?_⟩
        have hstep := CoordObj.close_kron (X := CoordObj.kronPow A k) (Y := A) ξk ξ
        rw [hξkeq] at hstep
        exact hstep
    obtain ⟨η₁, hη₁O, hη₁eq⟩ := hpow_close (A := CoordObj.kronPow X n₁) ξ₁ hξ₁O n₂
    obtain ⟨η₂, hη₂O, hη₂eq⟩ := hpow_close (A := CoordObj.kronPow Y n₂) ξ₂ hξ₂O n₁
    let η : ∀ j : Fin m, Fin (((CoordObj.kronPow (CoordObj.kronPow X n₁) n₂).dims (Fin.natAdd d j)) *
        ((CoordObj.kronPow (CoordObj.kronPow Y n₂) n₁).dims (Fin.natAdd d j))) → K :=
      fun r j => η₁ r (finProdFinEquiv.symm j).1 * η₂ r (finProdFinEquiv.symm j).2
    have hηO : ∀ r j, η r j ∈ V.O := fun r j => V.mul_mem_O (hη₁O r _) (hη₂O r _)
    have hcl_eq : CoordObj.close
        (CoordObj.kron (CoordObj.kronPow (CoordObj.kronPow X n₁) n₂)
          (CoordObj.kronPow (CoordObj.kronPow Y n₂) n₁)) η =
        CoordObj.kron (CoordObj.kronPow (CoordObj.close (CoordObj.kronPow X n₁) ξ₁) n₂)
          (CoordObj.kronPow (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂) n₁) := by
      rw [CoordObj.close_kron, hη₁eq, hη₂eq]
    have hcl_ne : (CoordObj.close
        (CoordObj.kron (CoordObj.kronPow (CoordObj.kronPow X n₁) n₂)
          (CoordObj.kronPow (CoordObj.kronPow Y n₂) n₁)) η).NeZero := by
      rw [hcl_eq]; exact kron_neZero (kronPow_neZero hcl₁ n₂) (kronPow_neZero hcl₂ n₁)
    have hR : CoordObj.ORestrict V.O
        (CoordObj.kron (CoordObj.kronPow (CoordObj.kronPow X n₁) n₂)
          (CoordObj.kronPow (CoordObj.kronPow Y n₂) n₁))
        (CoordObj.kronPow (CoordObj.kron X Y) (n₁ * n₂)) := by
      have h1 := CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
        (oIso_kronPow_mul (V := V) X n₁ n₂).1
        (show CoordObj.ORestrict V.O (CoordObj.kronPow (CoordObj.kronPow Y n₂) n₁)
            (CoordObj.kronPow Y (n₁ * n₂)) by
          rw [Nat.mul_comm n₁ n₂]; exact (oIso_kronPow_mul (V := V) Y n₂ n₁).1)
      exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1 (oIso_kronPow_kron (V := V) X Y (n₁ * n₂)).2
    obtain ⟨η', hη'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hR η hηO
    have hcl'_ne : (CoordObj.close (CoordObj.kronPow (CoordObj.kron X Y) (n₁ * n₂)) η').NeZero := by
      obtain ⟨idx₁, hidx₁⟩ := hcl_ne
      obtain ⟨M, _, hM⟩ := hcl_R
      by_contra hall; push Not at hall
      apply hidx₁; rw [hM idx₁]
      exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
    have hval_le := P.mono hcl_ne hcl_R
    rw [hcl_eq, P.kron_add (kronPow_neZero hcl₁ n₂) (kronPow_neZero hcl₂ n₁),
      P.val_kronPow hcl₁ n₂, P.val_kronPow hcl₂ n₁] at hval_le
    have hle := P.le_betaVal hD hd (kron_neZero hX hY) (Nat.mul_pos hn₁ hn₂) η' hη'O hcl'_ne
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
    have hmul_pos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hval_le (le_of_lt hmul_pos)
    have hLHS : ((n₂ : ℝ) * P.val (CoordObj.close (CoordObj.kronPow X n₁) ξ₁) +
        (n₁ : ℝ) * P.val (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂)) / ((n₁ * n₂ : ℕ) : ℝ) =
        P.val (CoordObj.close (CoordObj.kronPow X n₁) ξ₁) / (n₁ : ℝ) +
        P.val (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂) / (n₂ : ℝ) := by
      push_cast; field_simp [ne_of_gt hn₁_pos, ne_of_gt hn₂_pos]
    linarith
  have h1 : ∀ y ∈ { r : ℝ | ∃ (n₂ : ℕ) (_ : 0 < n₂)
      (ξ₂ : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n₂) → K),
      (∀ j i, ξ₂ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂) / (n₂ : ℝ) },
      P.betaVal X + y ≤ P.betaVal (CoordObj.kron X Y) := by
    rintro y ⟨n₂, hn₂, ξ₂, hξ₂O, hcl₂, rfl⟩
    have : P.betaVal X ≤ P.betaVal (CoordObj.kron X Y) -
        P.val (CoordObj.close (CoordObj.kronPow Y n₂) ξ₂) / (n₂ : ℝ) := by
      refine csSup_le (P.betaVal_set_nonempty hX) ?_
      rintro x ⟨n₁, hn₁, ξ₁, hξ₁O, hcl₁, rfl⟩
      linarith [hstep n₁ n₂ hn₁ hn₂ ξ₁ ξ₂ hξ₁O hξ₂O hcl₁ hcl₂]
    linarith
  have h2 : P.betaVal Y ≤ P.betaVal (CoordObj.kron X Y) - P.betaVal X := by
    refine csSup_le (P.betaVal_set_nonempty hY) ?_
    intro y hy; linarith [h1 y hy]
  linarith

/-- Positive homogeneity of `betaVal`: `betaVal P (kronPow X k) = k * betaVal P X`. -/
private lemma betaVal_kronPow (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) (k : ℕ) :
    P.betaVal (CoordObj.kronPow X k) = (k : ℝ) * P.betaVal X := by
  by_cases hk : k = 0
  · subst hk
    have h0 : CoordObj.kronPow X 0 = CoordObj.one := by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun s : Fin (d + m) => X.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    rw [h0, Nat.cast_zero, zero_mul]
    have hbd := P.betaVal_bounds hD hd (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
    have hν0 : V.νMin (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩ = 0 := by
      obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
      change V.ν (1 : K) = _ at hidx₀
      rw [V.ν_one] at hidx₀
      exact (WithTop.coe_injective hidx₀).symm
    have hsum0 : ∑ i : Fin d, Real.log ((CoordObj.one : CoordObj K (d + m)).dims (Fin.castAdd m i) : ℝ) = 0 := by
      simp
    rw [hν0, hsum0] at hbd; norm_num at hbd; linarith
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    apply le_antisymm
    · refine csSup_le (P.betaVal_set_nonempty (kronPow_neZero hX k)) ?_
      rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
      obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
        (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb)
        (oIso_kronPow_mul (V := V) X k n).1 ξ hξO
      have hcl'_ne : (CoordObj.close (CoordObj.kronPow X (k * n)) ξ').NeZero := by
        obtain ⟨idx₁, hidx₁⟩ := hcl_ne
        obtain ⟨M, _, hM⟩ := hcl_R
        by_contra hall; push Not at hall
        apply hidx₁; rw [hM idx₁]
        exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
      have hle1 := P.mono hcl_ne hcl_R
      have hle2 := P.le_betaVal hD hd hX (Nat.mul_pos hk_pos hn) ξ' hξ'O hcl'_ne
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k * n : ℕ) : ℝ))] at hle2
      rw [div_le_iff₀ hn_r]
      push_cast at hle2; nlinarith
    · induction k with
      | zero => exact absurd rfl hk
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have h1 := P.betaVal_congr_oIso hD hd (kronPow_neZero hX 1) hX
            (oIso_kronPow_one (V := V) X)
          rw [h1]; simp
        · have ih' := ih hk0 (Nat.pos_of_ne_zero hk0)
          have hge := P.betaVal_kron_ge hD hd (kronPow_neZero hX k) hX
          have hstep : P.betaVal (CoordObj.kronPow X (k + 1)) =
              P.betaVal (CoordObj.kron (CoordObj.kronPow X k) X) := rfl
          rw [hstep, Nat.cast_add, Nat.cast_one]
          linarith

/-- Valuation scaling of `betaVal`: `ν a = ↑q → betaVal P (smul a X) = betaVal P X - q`. -/
private lemma betaVal_smul (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {a : K} {q : ℚ} (ha : V.ν a = ↑q) {X : CoordObj K (d + m)} (hX : X.NeZero) :
    P.betaVal (CoordObj.smul a X) = P.betaVal X - (q : ℝ) := by
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, V.ν_zero] at ha; exact WithTop.top_ne_coe ha
  have hsmul_ne : (CoordObj.smul a X).NeZero := smul_neZero ha_ne hX
  have hpow_smul_entry : ∀ (k : ℕ) (idx : ∀ s : Fin (d + m), Fin (X.dims s ^ k)),
      (CoordObj.kronPow (CoordObj.smul a X) k).entry idx =
        a ^ k * (CoordObj.kronPow X k).entry idx := by
    intro k; induction k with
    | zero => intro idx; change (1 : K) = a ^ 0 * 1; simp
    | succ k ih =>
      intro idx
      change (CoordObj.kronPow (CoordObj.smul a X) k).entry _ * (a * X.entry _) =
        a ^ (k + 1) * ((CoordObj.kronPow X k).entry _ * X.entry _)
      rw [ih, pow_succ]; ring
  have hclose_smul : ∀ (k : ℕ) (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ k) → K),
      CoordObj.close (CoordObj.kronPow (CoordObj.smul a X) k) ξ =
        CoordObj.smul (a ^ k) (CoordObj.close (CoordObj.kronPow X k) ξ) := by
    intro k ξ
    dsimp only [CoordObj.close, CoordObj.closeCoord, CoordObj.smul]
    congr 1; funext idx_d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx_m _ => ?_
    have hsm := hpow_smul_entry k (Fin.addCases (motive := fun s => Fin (X.dims s ^ k)) idx_d idx_m)
    change ((CoordObj.smul a X).kronPow k).entry (Fin.addCases (motive := fun s => Fin (X.dims s ^ k)) idx_d idx_m) * _ =
      a ^ k * ((CoordObj.kronPow X k).entry (Fin.addCases (motive := fun s => Fin (X.dims s ^ k)) idx_d idx_m) * _)
    rw [hsm]; ring
  have hν_pow : ∀ k : ℕ, V.ν (a ^ k) = ↑((k : ℚ) * q) := by
    intro k; induction k with
    | zero => simp [V.ν_one]
    | succ k ih =>
      rw [pow_succ, V.ν_mul, ih, ha, ← WithTop.coe_add]
      congr 1; push_cast; ring
  apply le_antisymm
  · refine csSup_le (P.betaVal_set_nonempty hsmul_ne) ?_
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    rw [hclose_smul n ξ] at hcl_ne ⊢
    have hcl_ne' : (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero := by
      obtain ⟨idx, hidx⟩ := hcl_ne
      exact ⟨idx, right_ne_zero_of_mul hidx⟩
    rw [P.smul_val (a ^ n) ((n : ℚ) * q) (hν_pow n) hcl_ne']
    have hle := P.le_betaVal hD hd hX hn ξ hξO hcl_ne'
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    push_cast; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]; linarith
  · have : P.betaVal X ≤ P.betaVal (CoordObj.smul a X) + (q : ℝ) := by
      refine csSup_le (P.betaVal_set_nonempty hX) ?_
      rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
      have hcl_s_ne : (CoordObj.close (CoordObj.kronPow (CoordObj.smul a X) n) ξ).NeZero := by
        rw [hclose_smul n ξ]
        exact smul_neZero (pow_ne_zero n ha_ne) hcl_ne
      have hle := P.le_betaVal hD hd hsmul_ne hn ξ hξO hcl_s_ne
      rw [hclose_smul n ξ, P.smul_val (a ^ n) ((n : ℚ) * q) (hν_pow n) hcl_ne] at hle
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      push_cast at hle; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hle; linarith
    linarith

/-- `betaVal P (kron (relabel (Fin.castAdd m) X) Y) = P.val X + betaVal P Y`. -/
private lemma betaVal_relabel_castAdd_kron (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m : ℕ} {X : CoordObj K d} (hX : X.NeZero) {Y : CoordObj K (d + m)} (hY : Y.NeZero) :
    P.betaVal (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) X) Y) = P.val X + P.betaVal Y := by
  have hrel_ne : (CoordObj.relabel (Fin.castAdd m) X).NeZero :=
    CoordObj.relabel_neZero (Fin.castAdd m) hX
  -- On `kron (relabel (castAdd m) Z) W`, any closure splits because `relabel (castAdd m) Z` has dim 1 on `Fin m`!
  have hclose_rel_kron : ∀ (Z : CoordObj K d) (W : CoordObj K (d + m))
      (ξ : ∀ r : Fin m, Fin ((CoordObj.relabel (Fin.castAdd m) Z).dims (Fin.natAdd d r) *
        W.dims (Fin.natAdd d r)) → K),
      (∀ r j, ξ r j ∈ V.O) →
      ∃ η : ∀ r : Fin m, Fin (W.dims (Fin.natAdd d r)) → K,
        (∀ r j, η r j ∈ V.O) ∧
        CoordObj.OIso V.O (CoordObj.close (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) Z) W) ξ)
          (CoordObj.kron Z (CoordObj.close W η)) := by
    intro Z W ξ hξO
    have hR : ∀ r : Fin m, IsEmpty { i : Fin d // Fin.castAdd m i = Fin.natAdd d r } := fun r =>
      ⟨fun ⟨i, hi⟩ => by
        have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
    have hdim1 : ∀ r : Fin m, (CoordObj.relabel (Fin.castAdd m) Z).dims (Fin.natAdd d r) = 1 := fun r => by
      change ∏ i : { i : Fin d // Fin.castAdd m i = Fin.natAdd d r }, Z.dims i.1 = 1
      have := hR r; exact Fintype.prod_empty _
    let z0 : ∀ r : Fin m, Fin ((CoordObj.relabel (Fin.castAdd m) Z).dims (Fin.natAdd d r)) :=
      fun r => ⟨0, by rw [hdim1 r]; omega⟩
    let η : ∀ r : Fin m, Fin (W.dims (Fin.natAdd d r)) → K :=
      fun r j => ξ r (finProdFinEquiv (z0 r, j))
    refine ⟨η, fun r j => hξO r _, ?_⟩
    have hξ_eq : ξ = fun (r : Fin m) j =>
        (fun (_ : Fin m) _ => (1 : K)) r (finProdFinEquiv.symm j).1 * η r (finProdFinEquiv.symm j).2 := by
      funext r j
      simp only [one_mul, η]
      congr 1
      have hfst : (finProdFinEquiv.symm j).1 = z0 r := by
        apply Fin.ext
        have hlt : ((finProdFinEquiv.symm j).1).1 < 1 := by
          rw [← hdim1 r]; exact ((finProdFinEquiv.symm j).1).2
        dsimp only [z0]; omega
      calc j = finProdFinEquiv (finProdFinEquiv.symm j) := (finProdFinEquiv.apply_symm_apply j).symm
        _ = finProdFinEquiv (z0 r, (finProdFinEquiv.symm j).2) := congrArg finProdFinEquiv (Prod.ext hfst rfl)
    rw [hξ_eq, CoordObj.close_kron (X := CoordObj.relabel (Fin.castAdd m) Z) (Y := W) (fun _ _ => (1 : K)) η]
    have hZ_iso : CoordObj.OIso V.O (CoordObj.close (CoordObj.relabel (Fin.castAdd m) Z) (fun _ _ => 1)) Z := by
      let eZ : ∀ i : Fin d, Fin ((CoordObj.relabel (Fin.castAdd m) Z).dims (Fin.castAdd m i)) ≃
          Fin (Z.dims i) := fun i =>
        { toFun := fun a => (CoordObj.fiberEquiv (Fin.castAdd m) Z.dims (Fin.castAdd m i)).symm a ⟨i, rfl⟩
          invFun := fun b => CoordObj.fiberEquiv (Fin.castAdd m) Z.dims (Fin.castAdd m i)
            (fun ⟨k, hk⟩ => Fin.cast (congrArg Z.dims (Fin.castAdd_injective d m hk).symm) b)
          left_inv := fun a => by
            conv_rhs => rw [← (CoordObj.fiberEquiv (Fin.castAdd m) Z.dims (Fin.castAdd m i)).apply_symm_apply a]
            dsimp only []
            congr 1; funext ⟨k, hk⟩
            have hki : k = i := Fin.castAdd_injective d m hk
            subst hki; rfl
          right_inv := fun b => by simp }
      refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O eZ ?_
      intro idx_d
      change ∑ idx_m, Z.entry ((CoordObj.relabelIdxEquiv (Fin.castAdd m) Z.dims).symm
          (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel (Fin.castAdd m) Z).dims s)) idx_d idx_m)) *
          ∏ r, (1 : K) = Z.entry (fun i => eZ i (idx_d i))
      rw [Finset.sum_eq_single z0]
      · simp only [Finset.prod_const_one, mul_one]
        congr 1; funext i; simp [CoordObj.relabelIdxEquiv, eZ]
      · intro idx_m _ hne; exfalso; apply hne; funext r; apply Fin.ext
        have hlt : (idx_m r).1 < 1 := by rw [← hdim1 r]; exact (idx_m r).2
        dsimp only [z0]; omega
      · intro h; exact absurd (Finset.mem_univ z0) h
    exact ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) hZ_iso.1
        (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _),
      CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) hZ_iso.2
        (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _)⟩
  apply le_antisymm
  · refine csSup_le (P.betaVal_set_nonempty (kron_neZero hrel_ne hY)) ?_
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    have hrel_pow_all : ∀ k : ℕ, CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.relabel (Fin.castAdd m) X) k)
        (CoordObj.relabel (Fin.castAdd m) (CoordObj.kronPow X k)) := fun k => by
      induction k with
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
              right_inv := fun j => Fin.ext (by
                have hlt : j.1 < 1 := by simpa using j.2
                dsimp only []; omega) })
          (fun _ => rfl)
      | succ k ih =>
        have h1 : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow (CoordObj.relabel (Fin.castAdd m) X) k)
            (CoordObj.relabel (Fin.castAdd m) X))
            (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) (CoordObj.kronPow X k))
              (CoordObj.relabel (Fin.castAdd m) X)) :=
          ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih.1
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _),
           CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih.2
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _)⟩
        have h2 := CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O (Fin.castAdd m)
          (CoordObj.kronPow X k) X
        exact ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.2,
          CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) h2.1 h1.2⟩
    have hrel_pow := hrel_pow_all n
    have hR : CoordObj.ORestrict V.O
        (CoordObj.kronPow (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) X) Y) n)
        (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) (CoordObj.kronPow X n)) (CoordObj.kronPow Y n)) :=
      CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb)
        (oIso_kronPow_kron (V := V) _ Y n).1
        (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) hrel_pow.1
          (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _))
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hR ξ hξO
    obtain ⟨η, hηO, hcl_iso⟩ := hclose_rel_kron (CoordObj.kronPow X n) (CoordObj.kronPow Y n) ξ' hξ'O
    have hcl'_ne : (CoordObj.close (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) (CoordObj.kronPow X n))
        (CoordObj.kronPow Y n)) ξ').NeZero := by
      obtain ⟨idx₁, hidx₁⟩ := hcl_ne
      obtain ⟨M, _, hM⟩ := hcl_R
      by_contra hall; push Not at hall
      apply hidx₁; rw [hM idx₁]
      exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
    have hk_ne : (CoordObj.kron (CoordObj.kronPow X n) (CoordObj.close (CoordObj.kronPow Y n) η)).NeZero := by
      obtain ⟨idx₁, hidx₁⟩ := hcl'_ne
      obtain ⟨M, _, hM⟩ := hcl_iso.1
      by_contra hall; push Not at hall
      apply hidx₁; rw [hM idx₁]
      exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
    have hclY_ne : (CoordObj.close (CoordObj.kronPow Y n) η).NeZero := by
      obtain ⟨idx, hidx⟩ := hk_ne
      exact ⟨fun i => (finProdFinEquiv.symm (idx i)).2, right_ne_zero_of_mul hidx⟩
    have hle1 : P.val (CoordObj.close (CoordObj.kronPow (CoordObj.kron (CoordObj.relabel (Fin.castAdd m) X) Y) n) ξ) ≤
        P.val (CoordObj.kron (CoordObj.kronPow X n) (CoordObj.close (CoordObj.kronPow Y n) η)) :=
      le_trans (P.mono hcl_ne hcl_R) (P.mono hcl'_ne hcl_iso.1)
    rw [P.kron_add (kronPow_neZero hX n) hclY_ne, P.val_kronPow hX n] at hle1
    have hleY := P.le_betaVal hD hd hY hn η hηO hclY_ne
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos] at hleY ⊢
    linarith
  · have hlow : P.val X ≤ P.betaVal (CoordObj.relabel (Fin.castAdd m) X) := by
      have h1_iso := oIso_kronPow_one (V := V) (CoordObj.relabel (Fin.castAdd m) X)
      have hR : ∀ r : Fin m, IsEmpty { i : Fin d // Fin.castAdd m i = Fin.natAdd d r } := fun r =>
        ⟨fun ⟨i, hi⟩ => by
          have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
      have hdim1 : ∀ r : Fin m, (CoordObj.relabel (Fin.castAdd m) X).dims (Fin.natAdd d r) = 1 := fun r => by
        change ∏ i : { i : Fin d // Fin.castAdd m i = Fin.natAdd d r }, X.dims i.1 = 1
        have := hR r; exact Fintype.prod_empty _
      have hX_iso : CoordObj.OIso V.O
          (CoordObj.close (CoordObj.relabel (Fin.castAdd m) X) (fun _ _ => 1)) X := by
        let eX : ∀ i : Fin d, Fin ((CoordObj.relabel (Fin.castAdd m) X).dims (Fin.castAdd m i)) ≃
            Fin (X.dims i) := fun i =>
          { toFun := fun a => (CoordObj.fiberEquiv (Fin.castAdd m) X.dims (Fin.castAdd m i)).symm a ⟨i, rfl⟩
            invFun := fun b => CoordObj.fiberEquiv (Fin.castAdd m) X.dims (Fin.castAdd m i)
              (fun ⟨k, hk⟩ => Fin.cast (congrArg X.dims (Fin.castAdd_injective d m hk).symm) b)
            left_inv := fun a => by
              conv_rhs => rw [← (CoordObj.fiberEquiv (Fin.castAdd m) X.dims (Fin.castAdd m i)).apply_symm_apply a]
              dsimp only []
              congr 1; funext ⟨k, hk⟩
              have hki : k = i := Fin.castAdd_injective d m hk
              subst hki; rfl
            right_inv := fun b => by simp }
        refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O eX ?_
        intro idx_d
        let z0 : ∀ r : Fin m, Fin ((CoordObj.relabel (Fin.castAdd m) X).dims (Fin.natAdd d r)) :=
          fun r => ⟨0, by rw [hdim1 r]; omega⟩
        change ∑ idx_m, X.entry ((CoordObj.relabelIdxEquiv (Fin.castAdd m) X.dims).symm
            (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel (Fin.castAdd m) X).dims s)) idx_d idx_m)) *
            ∏ r, (1 : K) = X.entry (fun i => eX i (idx_d i))
        rw [Finset.sum_eq_single z0]
        · simp only [Finset.prod_const_one, mul_one]
          congr 1; funext i; simp [CoordObj.relabelIdxEquiv, eX]
        · intro idx_m _ hne; exfalso; apply hne; funext r; apply Fin.ext
          have hlt : (idx_m r).1 < 1 := by rw [← hdim1 r]; exact (idx_m r).2
          dsimp only [z0]; omega
        · intro h; exact absurd (Finset.mem_univ z0) h
      obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
        (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb)
        h1_iso.2 (fun _ _ => 1) (fun _ _ => V.one_mem_O)
      have hcl1_ne : (CoordObj.close (CoordObj.relabel (Fin.castAdd m) X) (fun _ _ => 1)).NeZero := by
        obtain ⟨idx, hidx⟩ := hX
        obtain ⟨M, _, hM⟩ := hX_iso.2
        by_contra hall; push Not at hall; apply hidx; rw [hM idx]
        exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
      have hcl'_ne : (CoordObj.close (CoordObj.kronPow (CoordObj.relabel (Fin.castAdd m) X) 1) ξ').NeZero := by
        obtain ⟨idx, hidx⟩ := hcl1_ne
        obtain ⟨M, _, hM⟩ := hcl_R
        by_contra hall; push Not at hall; apply hidx; rw [hM idx]
        exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
      have hle := P.le_betaVal hD hd hrel_ne Nat.one_pos ξ' hξ'O hcl'_ne
      rw [Nat.cast_one, div_one] at hle
      have hEq := P.val_congr_oIso hcl1_ne hX hX_iso
      linarith [P.mono hcl1_ne hcl_R]
    exact le_trans (add_le_add hlow le_rfl) (P.betaVal_kron_ge hD hd hrel_ne hY)

/-- `betaVal P (kron (diag q) Y) = D * log q + betaVal P Y`. -/
private lemma betaVal_diag_kron (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {q : ℕ} (hq : 0 < q) {Y : CoordObj K (d + m)} (hY : Y.NeZero) :
    P.betaVal (CoordObj.kron (CoordObj.diag q) Y) = D * Real.log (q : ℝ) + P.betaVal Y := by
  have hd_le_rel : CoordObj.ORestrict V.O (CoordObj.relabel (Fin.castAdd m) (CoordObj.diag q))
      (CoordObj.diag (K := K) (d := d + m) q) := by
    have hR : ∀ r : Fin m, IsEmpty { i : Fin d // Fin.castAdd m i = Fin.natAdd d r } := fun r =>
      ⟨fun ⟨i, hi⟩ => by
        have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
    let ML : ∀ i : Fin d, Fin ((CoordObj.relabel (Fin.castAdd m) (CoordObj.diag (K := K) q)).dims (Fin.castAdd m i)) →
        Fin q → K := fun i a b =>
      if (CoordObj.fiberEquiv (Fin.castAdd m) (fun _ => q) (Fin.castAdd m i)).symm a ⟨i, rfl⟩ = b then 1 else 0
    let MR : ∀ r : Fin m, Fin ((CoordObj.relabel (Fin.castAdd m) (CoordObj.diag (K := K) q)).dims (Fin.natAdd d r)) →
        Fin q → K := fun _ _ _ => 1
    let M : ∀ s : Fin (d + m),
        Fin ((CoordObj.relabel (Fin.castAdd m) (CoordObj.diag (K := K) q)).dims s) → Fin q → K :=
      Fin.addCases (motive := fun s =>
        Fin ((CoordObj.relabel (Fin.castAdd m) (CoordObj.diag (K := K) q)).dims s) → Fin q → K) ML MR
    refine ⟨M, fun s => Fin.addCases (motive := fun s => ∀ a b, M s a b ∈ V.O)
      (fun i a b => by simp only [M, Fin.addCases_left, ML]; split_ifs; exact V.one_mem_O; exact V.zero_mem_O)
      (fun r a b => by simp only [M, Fin.addCases_right, MR]; exact V.one_mem_O) s, ?_⟩
    intro idx₁
    let idx_d : ∀ i : Fin d, Fin q :=
      (CoordObj.relabelIdxEquiv (Fin.castAdd m) (fun _ => q)).symm idx₁
    change CoordObj.diagCoord q idx_d = ∑ idx₂ : ∀ _ : Fin (d + m), Fin q,
      CoordObj.diagCoord q idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
    symm
    let diagEmb : Fin q → (∀ _ : Fin (d + m), Fin q) := fun a _ => a
    have hdiag_inj : Function.Injective diagEmb := fun a b h => congrFun h (Fin.castAdd m ⟨0, hd⟩)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image diagEmb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hdiag_inj h)]
      dsimp only [CoordObj.diagCoord]
      by_cases hconst : ∀ i j : Fin d, idx_d i = idx_d j
      · rw [if_pos hconst]
        let a₀ : Fin q := idx_d ⟨0, hd⟩
        rw [Finset.sum_eq_single a₀]
        · rw [if_pos (fun _ _ => rfl), one_mul, Fin.prod_univ_add (b := m)]
          have h1 : (∏ i : Fin d, M (Fin.castAdd m i) (idx₁ (Fin.castAdd m i)) (diagEmb a₀ (Fin.castAdd m i))) = 1 :=
            Finset.prod_eq_one fun i _ => by
              simp only [M, Fin.addCases_left, ML, diagEmb]
              have hEq : (CoordObj.fiberEquiv (Fin.castAdd m) (fun _ => q) (Fin.castAdd m i)).symm
                  (idx₁ (Fin.castAdd m i)) ⟨i, rfl⟩ = a₀ := hconst i ⟨0, hd⟩
              rw [if_pos hEq]
          have h2 : (∏ r : Fin m, M (Fin.natAdd d r) (idx₁ (Fin.natAdd d r)) (diagEmb a₀ (Fin.natAdd d r))) = 1 :=
            Finset.prod_eq_one fun r _ => by simp [M, MR]
          rw [h1, h2, mul_one]
        · intro a _ hne
          have hM0 : M (Fin.castAdd m ⟨0, hd⟩) (idx₁ (Fin.castAdd m ⟨0, hd⟩)) (diagEmb a (Fin.castAdd m ⟨0, hd⟩)) = 0 := by
            simp only [M, Fin.addCases_left, ML, diagEmb]
            rw [if_neg]; exact Ne.symm hne
          rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd m ⟨0, hd⟩)) hM0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      · rw [if_neg hconst]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hex : ∃ i : Fin d, idx_d i ≠ a := by
          by_contra hall; push Not at hall; exact hconst (fun i j => (hall i).trans (hall j).symm)
        obtain ⟨i₀, hi₀⟩ := hex
        have hM0 : M (Fin.castAdd m i₀) (idx₁ (Fin.castAdd m i₀)) (diagEmb a (Fin.castAdd m i₀)) = 0 := by
          simp only [M, Fin.addCases_left, ML, diagEmb]
          rw [if_neg]; exact hi₀
        rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd m i₀)) hM0, mul_zero]
    · intro idx₂ _ hnot
      dsimp only [CoordObj.diagCoord]
      rw [if_neg]; rw [zero_mul]
      intro hall; apply hnot
      exact Finset.mem_image.mpr ⟨idx₂ (Fin.castAdd m ⟨0, hd⟩), Finset.mem_univ _,
        funext fun s => hall (Fin.castAdd m ⟨0, hd⟩) s⟩
  -- For the upper bound, notice `close (kron (diag q) W) ξ` is a sum of `q` closures of `W` (or `add` of `q` copies)!
  have hdiag_split : ∀ (r : ℕ) (W : CoordObj K (d + m)), 0 < r → W.NeZero →
      ∀ (ξ : ∀ j : Fin m, Fin (r * W.dims (Fin.natAdd d j)) → K),
        (∀ j i, ξ j i ∈ V.O) →
        (CoordObj.close (CoordObj.kron (CoordObj.diag r) W) ξ).NeZero →
        Real.exp (P.val (CoordObj.close (CoordObj.kron (CoordObj.diag r) W) ξ) / D) ≤
          (r : ℝ) * Real.exp (P.betaVal W / D) := by
    intro r
    induction r with
    | zero => intro _ h0; exact absurd h0 (lt_irrefl 0)
    | succ r ih =>
      intro W _ hW ξ hξO hcl_ne
      by_cases hr : r = 0
      · subst hr
        have h1 : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag 1) W) W := by
          have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
            dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx
            simp [CoordObj.diagCoord, Fin.eq_zero]
          rw [hd1]; exact CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O W
        obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
          (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 ξ hξO
        have hcl'_ne : (CoordObj.close W ξ').NeZero := by
          obtain ⟨idx₁, hidx₁⟩ := hcl_ne; obtain ⟨M, _, hM⟩ := hcl_R
          by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
          exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
        have hW1 : CoordObj.OIso V.O W (CoordObj.kronPow W 1) :=
          ⟨(oIso_kronPow_one (V := V) W).2, (oIso_kronPow_one (V := V) W).1⟩
        obtain ⟨ξ'', hξ''O, hcl_R2⟩ := CoordObj.oRestrict_close V.zero_mem_O
          (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hW1.1 ξ' hξ'O
        have hcl''_ne : (CoordObj.close (CoordObj.kronPow W 1) ξ'').NeZero := by
          obtain ⟨idx₁, hidx₁⟩ := hcl'_ne; obtain ⟨M, _, hM⟩ := hcl_R2
          by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
          exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
        have hle := P.le_betaVal hD hd hW Nat.one_pos ξ'' hξ''O hcl''_ne
        rw [Nat.cast_one, div_one] at hle
        have hval := le_trans (P.mono hcl_ne hcl_R) (le_trans (P.mono hcl'_ne hcl_R2) hle)
        rw [Nat.cast_one, one_mul]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hval (le_of_lt hD))
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
        have hd_add : CoordObj.OIso V.O (CoordObj.diag (K := K) (d := d + m) (r + 1))
            (CoordObj.add (CoordObj.diag r) (CoordObj.diag 1)) :=
          CoordObj.oIso_diag_add V.zero_mem_O V.one_mem_O (by omega) r 1
        have hk_iso : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag (r + 1)) W)
            (CoordObj.add (CoordObj.kron (CoordObj.diag r) W) (CoordObj.kron (CoordObj.diag 1) W)) := by
          have h1 := CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O (CoordObj.diag (r + 1)) W
          have h2 : CoordObj.OIso V.O (CoordObj.kron W (CoordObj.diag (r + 1)))
              (CoordObj.kron W (CoordObj.add (CoordObj.diag r) (CoordObj.diag 1))) :=
            ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
                (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O W) hd_add.1,
             CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
                (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O W) hd_add.2⟩
          have h3 := CoordObj.oIso_kron_add_left V.zero_mem_O V.one_mem_O (by omega)
            W (CoordObj.diag r) (CoordObj.diag 1)
          have h4 : CoordObj.OIso V.O
              (CoordObj.add (CoordObj.kron W (CoordObj.diag r)) (CoordObj.kron W (CoordObj.diag 1)))
              (CoordObj.add (CoordObj.kron (CoordObj.diag r) W) (CoordObj.kron (CoordObj.diag 1) W)) :=
            ⟨CoordObj.oRestrict_add V.zero_mem_O
                (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O W _).1
                (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O W _).1,
             CoordObj.oRestrict_add V.zero_mem_O
                (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O W _).2
                (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O W _).2⟩
          have htr : ∀ {A B C : CoordObj K (d + m)},
              CoordObj.OIso V.O A B → CoordObj.OIso V.O B C → CoordObj.OIso V.O A C := fun a b =>
            ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
                (fun _ ha _ hb => V.mul_mem_O ha hb) a.1 b.1,
             CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
                (fun _ ha _ hb => V.mul_mem_O ha hb) b.2 a.2⟩
          exact htr h1 (htr h2 (htr ⟨h3.2, h3.1⟩ h4))
        obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
          (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hk_iso.1 ξ hξO
        have hcl'_ne : (CoordObj.close (CoordObj.add (CoordObj.kron (CoordObj.diag r) W)
            (CoordObj.kron (CoordObj.diag 1) W)) ξ').NeZero := by
          obtain ⟨idx₁, hidx₁⟩ := hcl_ne; obtain ⟨M, _, hM⟩ := hcl_R
          by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
          exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
        rw [CoordObj.close_add hd] at hcl'_ne hcl_R
        let ξ₁ := fun j (i : Fin ((CoordObj.kron (CoordObj.diag r) W).dims (Fin.natAdd d j))) =>
          ξ' j ⟨i.1, by
            dsimp only [CoordObj.add, CoordObj.kron, CoordObj.diag]
            have := i.2; dsimp only [CoordObj.kron, CoordObj.diag] at this; omega⟩
        let ξ₂ := fun j (i : Fin ((CoordObj.kron (CoordObj.diag 1) W).dims (Fin.natAdd d j))) =>
          ξ' j ⟨(CoordObj.kron (CoordObj.diag r) W).dims (Fin.natAdd d j) + i.1, by
            dsimp only [CoordObj.add, CoordObj.kron, CoordObj.diag]
            have := i.2; dsimp only [CoordObj.kron, CoordObj.diag] at this; omega⟩
        let A₁ := CoordObj.close (CoordObj.kron (CoordObj.diag r) W) ξ₁
        let A₂ := CoordObj.close (CoordObj.kron (CoordObj.diag 1) W) ξ₂
        have hval_le : P.val (CoordObj.close (CoordObj.kron (CoordObj.diag (r + 1)) W) ξ) ≤
            P.val (CoordObj.add A₁ A₂) := P.mono hcl_ne hcl_R
        have hexp_add : Real.exp (P.val (CoordObj.add A₁ A₂) / D) ≤
            (r : ℝ) * Real.exp (P.betaVal W / D) + 1 * Real.exp (P.betaVal W / D) := by
          by_cases hA₁ : A₁.NeZero <;> by_cases hA₂ : A₂.NeZero
          · rw [P.direct_add hA₁ hA₂, mul_div_cancel_left₀ _ (ne_of_gt hD),
              Real.exp_log (by positivity)]
            have h1 := ih W hr_pos hW ξ₁ (fun j i => hξ'O j _) hA₁
            have h2 : Real.exp (P.val A₂ / D) ≤ 1 * Real.exp (P.betaVal W / D) := by
              -- exact same 1-copy bound
              have h1i : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag 1) W) W := by
                have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
                  dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx
                  simp [CoordObj.diagCoord, Fin.eq_zero]
                rw [hd1]; exact CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O W
              obtain ⟨η₁, hη₁O, hR1⟩ := CoordObj.oRestrict_close V.zero_mem_O
                (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) h1i.1 ξ₂ (fun j i => hξ'O j _)
              have hη₁_ne : (CoordObj.close W η₁).NeZero := by
                obtain ⟨idx₁, hidx₁⟩ := hA₂; obtain ⟨M, _, hM⟩ := hR1
                by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
                exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
              have hW1 := (oIso_kronPow_one (V := V) W).2
              obtain ⟨η₂, hη₂O, hR2⟩ := CoordObj.oRestrict_close V.zero_mem_O
                (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hW1 η₁ hη₁O
              have hη₂_ne : (CoordObj.close (CoordObj.kronPow W 1) η₂).NeZero := by
                obtain ⟨idx₁, hidx₁⟩ := hη₁_ne; obtain ⟨M, _, hM⟩ := hR2
                by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
                exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
              have hle := P.le_betaVal hD hd hW Nat.one_pos η₂ hη₂O hη₂_ne
              rw [Nat.cast_one, div_one] at hle
              rw [one_mul]
              exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (le_trans (P.mono hA₂ hR1) (le_trans (P.mono hη₁_ne hR2) hle)) (le_of_lt hD))
            linarith
          · have hA2_zero : ∀ idx, A₂.entry idx = 0 := by push Not at hA₂; exact hA₂
            have hadd_le : CoordObj.ORestrict V.O (CoordObj.add A₁ A₂) A₁ := by
              refine ⟨fun s i j => if i.1 = j.1 then 1 else 0,
                fun s i j => by dsimp only []; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
              intro idx₁
              change CoordObj.addCoord A₁.entry A₂.entry idx₁ = _
              dsimp only [CoordObj.addCoord]
              by_cases h1a : ∀ s, (idx₁ s).1 < A₁.dims s
              · rw [dif_pos h1a]
                symm
                rw [Finset.sum_eq_single (fun s => ⟨(idx₁ s).1, h1a s⟩)]
                · simp
                · intro idx₂ _ hne
                  have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
                    by_contra hall; push Not at hall; exact hne (funext fun s => Fin.ext (hall s).symm)
                  obtain ⟨s₀, hs₀⟩ := hex
                  rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [dif_neg h1a]
                have hzero_lhs : (if h2 : ∀ s, A₁.dims s ≤ (idx₁ s).1 then
                    A₂.entry (fun s => ⟨(idx₁ s).1 - A₁.dims s, by
                      have hlt := (idx₁ s).2; dsimp only [CoordObj.add] at hlt
                      have hge := h2 s; omega⟩) else 0) = 0 := by
                  split_ifs; exact hA2_zero _; rfl
                rw [hzero_lhs]
                push Not at h1a; obtain ⟨s₀, hs₀⟩ := h1a
                symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
                have hne : (idx₁ s₀).1 ≠ (idx₂ s₀).1 := by have := (idx₂ s₀).2; omega
                rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne]), mul_zero]
            have h1 := ih W hr_pos hW ξ₁ (fun j i => hξ'O j _) hA₁
            have hmono := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl'_ne hadd_le) (le_of_lt hD))
            have hpos : 0 ≤ 1 * Real.exp (P.betaVal W / D) := by positivity
            linarith
          · have hA1_zero : ∀ idx, A₁.entry idx = 0 := by push Not at hA₁; exact hA₁
            have hadd_le : CoordObj.ORestrict V.O (CoordObj.add A₁ A₂) A₂ := by
              refine ⟨fun s i j => if i.1 = A₁.dims s + j.1 then 1 else 0,
                fun s i j => by dsimp only []; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
              intro idx₁
              change CoordObj.addCoord A₁.entry A₂.entry idx₁ = _
              dsimp only [CoordObj.addCoord]
              by_cases h1a : ∀ s, (idx₁ s).1 < A₁.dims s
              · rw [dif_pos h1a, hA1_zero]
                symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
                have hne : (idx₁ ⟨0, hd⟩).1 ≠ A₁.dims ⟨0, hd⟩ + (idx₂ ⟨0, hd⟩).1 := by
                  have := h1a ⟨0, hd⟩; omega
                rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [hne]), mul_zero]
              · by_cases h2a : ∀ s, A₁.dims s ≤ (idx₁ s).1
                · rw [dif_neg h1a, dif_pos h2a]
                  symm
                  rw [Finset.sum_eq_single (fun s => ⟨(idx₁ s).1 - A₁.dims s, by
                      have hlt := (idx₁ s).2; dsimp only [CoordObj.add] at hlt
                      have hge := h2a s; omega⟩)]
                  · have hprod1 : (∏ s : Fin d, if (idx₁ s).1 = A₁.dims s + ((idx₁ s).1 - A₁.dims s) then (1 : K) else 0) = 1 :=
                      Finset.prod_eq_one fun s _ => by have := h2a s; rw [if_pos (by omega)]
                    rw [hprod1, mul_one]
                  · intro idx₂ _ hne
                    have hex : ∃ s, (idx₁ s).1 ≠ A₁.dims s + (idx₂ s).1 := by
                      by_contra hall; push Not at hall
                      exact hne (funext fun s => Fin.ext (by
                        have h1 := hall s; have h2 := h2a s; dsimp only []; omega))
                    obtain ⟨s₀, hs₀⟩ := hex
                    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rw [dif_neg h1a, dif_neg h2a]
                  push Not at h2a; obtain ⟨s₀, hs₀⟩ := h2a
                  symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
                  have hne : (idx₁ s₀).1 ≠ A₁.dims s₀ + (idx₂ s₀).1 := by omega
                  rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne]), mul_zero]
            have h2 : Real.exp (P.val A₂ / D) ≤ 1 * Real.exp (P.betaVal W / D) := by
              have h1i : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag 1) W) W := by
                have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
                  dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx
                  simp [CoordObj.diagCoord, Fin.eq_zero]
                rw [hd1]; exact CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O W
              obtain ⟨η₁, hη₁O, hR1⟩ := CoordObj.oRestrict_close V.zero_mem_O
                (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) h1i.1 ξ₂ (fun j i => hξ'O j _)
              have hη₁_ne : (CoordObj.close W η₁).NeZero := by
                obtain ⟨idx₁, hidx₁⟩ := hA₂; obtain ⟨M, _, hM⟩ := hR1
                by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
                exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
              have hW1 := (oIso_kronPow_one (V := V) W).2
              obtain ⟨η₂, hη₂O, hR2⟩ := CoordObj.oRestrict_close V.zero_mem_O
                (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hW1 η₁ hη₁O
              have hη₂_ne : (CoordObj.close (CoordObj.kronPow W 1) η₂).NeZero := by
                obtain ⟨idx₁, hidx₁⟩ := hη₁_ne; obtain ⟨M, _, hM⟩ := hR2
                by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
                exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
              have hle := P.le_betaVal hD hd hW Nat.one_pos η₂ hη₂O hη₂_ne
              rw [Nat.cast_one, div_one] at hle
              rw [one_mul]
              exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (le_trans (P.mono hA₂ hR1) (le_trans (P.mono hη₁_ne hR2) hle)) (le_of_lt hD))
            have hmono := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl'_ne hadd_le) (le_of_lt hD))
            have hpos : 0 ≤ (r : ℝ) * Real.exp (P.betaVal W / D) := by positivity
            linarith
          · exfalso
            obtain ⟨idx, hidx⟩ := hcl'_ne
            change CoordObj.addCoord A₁.entry A₂.entry idx ≠ 0 at hidx
            dsimp only [CoordObj.addCoord] at hidx
            split_ifs at hidx
            · exact hA₁ ⟨_, hidx⟩
            · exact hA₂ ⟨_, hidx⟩
            · exact hidx rfl
        have hmono := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hval_le (le_of_lt hD))
        push_cast; linarith
  apply le_antisymm
  · refine csSup_le (P.betaVal_set_nonempty (kron_neZero (diag_neZero hq) hY)) ?_
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    have hd_pow : ∀ k : ℕ, CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.diag (K := K) (d := d + m) q) k)
        (CoordObj.diag (q ^ k)) := by
      intro k; induction k with
      | zero =>
        have h0 : CoordObj.kronPow (CoordObj.diag (K := K) (d := d + m) q) 0 = CoordObj.one := by
          dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
          have hd0 : (fun _ : Fin (d + m) => q ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
          cases hd0; rfl
        have h1 : (CoordObj.diag (K := K) (d := d + m) (q ^ 0)) = CoordObj.one := by
          simp only [pow_zero]; dsimp only [CoordObj.diag, CoordObj.one]
          congr 1; funext idx; simp [CoordObj.diagCoord, Fin.eq_zero]
        rw [h0, h1]
        exact ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _,
          CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _⟩
      | succ k ih =>
        have h1 : CoordObj.OIso V.O
            (CoordObj.kron (CoordObj.kronPow (CoordObj.diag (K := K) (d := d + m) q) k) (CoordObj.diag q))
            (CoordObj.kron (CoordObj.diag (q ^ k)) (CoordObj.diag q)) :=
          ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih.1
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _),
           CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih.2
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _)⟩
        have h2 := CoordObj.oIso_diag_mul (K := K) (d := d + m) V.zero_mem_O V.one_mem_O (q ^ k) q
        rw [pow_succ]
        exact ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.2,
          CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) h2.1 h1.2⟩
    have hR : CoordObj.ORestrict V.O (CoordObj.kronPow (CoordObj.kron (CoordObj.diag q) Y) n)
        (CoordObj.kron (CoordObj.diag (q ^ n)) (CoordObj.kronPow Y n)) :=
      CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb)
        (oIso_kronPow_kron (V := V) _ Y n).1
        (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) (hd_pow n).1
          (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _))
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hR ξ hξO
    have hcl'_ne : (CoordObj.close (CoordObj.kron (CoordObj.diag (q ^ n)) (CoordObj.kronPow Y n)) ξ').NeZero := by
      obtain ⟨idx₁, hidx₁⟩ := hcl_ne; obtain ⟨M, _, hM⟩ := hcl_R
      by_contra hall; push Not at hall; apply hidx₁; rw [hM idx₁]
      exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
    have hexp := hdiag_split (q ^ n) (CoordObj.kronPow Y n) (pow_pos hq n) (kronPow_neZero hY n) ξ' hξ'O hcl'_ne
    have hle1 := P.mono hcl_ne hcl_R
    have hlog := Real.log_le_log (Real.exp_pos _) (le_trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hle1 (le_of_lt hD))) hexp)
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      Nat.cast_pow, Real.log_pow, P.betaVal_kronPow hD hd hY n] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
    rw [mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    have hrhs : D * ((n : ℝ) * Real.log (q : ℝ) + (n : ℝ) * P.betaVal Y / D) =
        (n : ℝ) * (D * Real.log (q : ℝ) + P.betaVal Y) := by field_simp [ne_of_gt hD]
    linarith
  · have h1 := P.betaVal_relabel_castAdd_kron hD hd (diag_neZero hq) hY
    rw [P.diag_val q hq] at h1
    rw [← h1]
    exact P.betaVal_mono hD hd (kron_neZero (CoordObj.relabel_neZero _ (diag_neZero hq)) hY)
      (kron_neZero (diag_neZero hq) hY)
      (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) hd_le_rel
        (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O Y))

/-- Every valued extension `Q` of `P` dominates `betaVal P`. -/
private lemma betaVal_le_of_extends (P : ValuedPrice V D d) {m : ℕ}
    (Q : ValuedPrice V D (d + m)) (hExt : P.Extends Q)
    {Y : CoordObj K (d + m)} (hY : Y.NeZero) : P.betaVal Y ≤ Q.val Y := by
  refine csSup_le (P.betaVal_set_nonempty hY) ?_
  rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, mul_comm (Q.val Y) (n : ℝ), ← Q.val_kronPow hY n, ← hExt _ hcl_ne]
  exact Q.mono (CoordObj.relabel_neZero _ hcl_ne)
    (CoordObj.oRestrict_relabel_castAdd_close V.zero_mem_O V.one_mem_O (CoordObj.kronPow Y n) ξ hξO)

end ValuedPrice

/-! ## Section 2d: Valued-price extension and amalgamation -/

namespace CoordObj

/-- Nonempty finite direct sum `A 0 ⊕ ⋯ ⊕ A t` of `CoordObj`s. -/
@[reducible] private def bigAddSucc {K : Type} [Zero K] {d : ℕ} :
    ∀ {t : ℕ}, (Fin (t + 1) → CoordObj K d) → CoordObj K d
  | 0, A => A 0
  | _ + 1, A => add (bigAddSucc (fun i => A i.castSucc)) (A (Fin.last _))

/-- Finite Kronecker fold `1 ⊗ A 0 ⊗ ⋯ ⊗ A (q - 1)` of `CoordObj`s. -/
@[reducible] private def kronFold {K : Type} [CommSemiring K] {d : ℕ} (q : ℕ)
    (A : Fin q → CoordObj K d) : CoordObj K d :=
  Fin.foldl q (fun acc r => kron acc (A r)) one

/-- Finite Kronecker power product `1 ⊗ (A 0)^(v 0) ⊗ ⋯ ⊗ (A (s-1))^(v (s-1))`. -/
@[reducible] private def kronProd {K : Type} [CommSemiring K] {d s : ℕ}
    (A : Fin s → CoordObj K d) (v : Fin s → ℕ) : CoordObj K d :=
  kronFold s (fun i => kronPow (A i) (v i))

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

private lemma oIso_add {A₁ B₁ A₂ B₂ : CoordObj K d}
    (h1 : CoordObj.OIso V.O A₁ B₁) (h2 : CoordObj.OIso V.O A₂ B₂) :
    CoordObj.OIso V.O (CoordObj.add A₁ A₂) (CoordObj.add B₁ B₂) :=
  ⟨CoordObj.oRestrict_add V.zero_mem_O h1.1 h2.1,
   CoordObj.oRestrict_add V.zero_mem_O h1.2 h2.2⟩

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

private lemma oRestrict_smul_unit (hd : 0 < d) {u : K} (hu : u ∈ V.O) (A : CoordObj K d) :
    CoordObj.ORestrict V.O (CoordObj.smul u A) A := by
  let s₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun s i j => if i = j then (if s = s₀ then u else 1) else 0,
    fun s i j => by dsimp only []; split_ifs <;> first | exact hu | exact V.one_mem_O | exact V.zero_mem_O, ?_⟩
  intro idx₁
  change u * A.entry idx₁ = _
  symm
  rw [Finset.sum_eq_single idx₁]
  · have hprod : (∏ s : Fin d, if idx₁ s = idx₁ s then (if s = s₀ then u else (1 : K)) else 0) = u := by
      rw [Finset.prod_eq_single s₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    rw [hprod, mul_comm]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    obtain ⟨s₁, hs₁⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [hs₁]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₁) h

private lemma oIso_smul_unit (hd : 0 < d) {u : K} (hu : u ∈ V.O) (hu_inv : u⁻¹ ∈ V.O)
    (hu_ne : u ≠ 0) (A : CoordObj K d) :
    CoordObj.OIso V.O (CoordObj.smul u A) A := by
  refine ⟨oRestrict_smul_unit (V := V) hd hu A, ?_⟩
  have heq : A = CoordObj.smul u⁻¹ (CoordObj.smul u A) := by
    cases A; dsimp only [CoordObj.smul]; congr 1; funext idx; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
  conv_lhs => rw [heq]
  exact oRestrict_smul_unit (V := V) hd hu_inv (CoordObj.smul u A)

private lemma kron_smul_left (a : K) (X Y : CoordObj K d) :
    CoordObj.kron (CoordObj.smul a X) Y = CoordObj.smul a (CoordObj.kron X Y) := by
  dsimp only [CoordObj.kron, CoordObj.kronCoord, CoordObj.smul]
  congr 1; funext idx; ring

private lemma kron_smul_right (a : K) (X Y : CoordObj K d) :
    CoordObj.kron X (CoordObj.smul a Y) = CoordObj.smul a (CoordObj.kron X Y) := by
  dsimp only [CoordObj.kron, CoordObj.kronCoord, CoordObj.smul]
  congr 1; funext idx; ring

private lemma kronPow_smul (a : K) (X : CoordObj K d) (k : ℕ) :
    CoordObj.kronPow (CoordObj.smul a X) k = CoordObj.smul (a ^ k) (CoordObj.kronPow X k) := by
  dsimp only [CoordObj.kronPow, CoordObj.smul]
  congr 1; funext idx
  induction k with
  | zero => change (1 : K) = a ^ 0 * 1; simp
  | succ k ih =>
    change CoordObj.kronPowCoord (fun idx => a * X.entry idx) k _ * (a * X.entry _) =
      a ^ (k + 1) * (CoordObj.kronPowCoord X.entry k _ * X.entry _)
    rw [ih, pow_succ]; ring

private lemma bigAddSucc_neZero {t : ℕ} {A : Fin (t + 1) → CoordObj K d}
    (hA : ∀ i, (A i).NeZero) : (CoordObj.bigAddSucc A).NeZero := by
  induction t with
  | zero => exact hA 0
  | succ t ih =>
    obtain ⟨idx, hidx⟩ := ih fun i => hA i.castSucc
    refine ⟨fun s => ⟨(idx s).1, by dsimp only [CoordObj.bigAddSucc, CoordObj.add]; have := (idx s).2; omega⟩, ?_⟩
    change CoordObj.addCoord _ _ _ ≠ 0
    dsimp only [CoordObj.addCoord]
    rw [dif_pos (fun s => (idx s).2)]
    exact hidx

private lemma oRestrict_of_mem_bigAddSucc (hd : 0 < d) {t : ℕ} (A : Fin (t + 1) → CoordObj K d)
    (i : Fin (t + 1)) : CoordObj.ORestrict V.O (A i) (CoordObj.bigAddSucc A) := by
  induction t with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi; exact CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact CoordObj.oRestrict_add_right V.zero_mem_O V.one_mem_O hd _ _
    · exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) (ih (fun r => A r.castSucc) j)
        (CoordObj.oRestrict_add_left V.zero_mem_O V.one_mem_O _ _)

private lemma oIso_kron_bigAddSucc (hd : 0 < d) {t : ℕ} (X : CoordObj K d)
    (A : Fin (t + 1) → CoordObj K d) :
    CoordObj.OIso V.O (CoordObj.kron X (CoordObj.bigAddSucc A))
      (CoordObj.bigAddSucc (fun i => CoordObj.kron X (A i))) := by
  induction t with
  | zero => exact oIso_refl (V := V) _
  | succ t ih =>
    exact oIso_trans (V := V)
      (oIso_symm (V := V) (CoordObj.oIso_kron_add_left V.zero_mem_O V.one_mem_O hd X _ _))
      (oIso_add (V := V) (ih (fun i => A i.castSucc)) (oIso_refl (V := V) _))

private lemma oIso_bigAddSucc_kron (hd : 0 < d) {t : ℕ}
    (A : Fin (t + 1) → CoordObj K d) (Y : CoordObj K d) :
    CoordObj.OIso V.O (CoordObj.kron (CoordObj.bigAddSucc A) Y)
      (CoordObj.bigAddSucc (fun i => CoordObj.kron (A i) Y)) := by
  induction t with
  | zero => exact oIso_refl (V := V) _
  | succ t ih =>
    have h1 := CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O (CoordObj.bigAddSucc A) Y
    have h2 := oIso_symm (V := V) (CoordObj.oIso_kron_add_left V.zero_mem_O V.one_mem_O hd Y
      (CoordObj.bigAddSucc (fun i => A i.castSucc)) (A (Fin.last _)))
    have h3 := oIso_add (V := V)
      (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Y (CoordObj.bigAddSucc (fun i => A i.castSucc)))
      (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Y (A (Fin.last _)))
    have h4 := oIso_add (V := V) (ih (fun i => A i.castSucc)) (oIso_refl (V := V) (CoordObj.kron (A (Fin.last _)) Y))
    exact oIso_trans (V := V) h1 (oIso_trans (V := V) h2 (oIso_trans (V := V) h3 h4))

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

private lemma oIso_kronFold_congr {q : ℕ} {A B : Fin q → CoordObj K d}
    (hAB : ∀ i, CoordObj.OIso V.O (A i) (B i)) :
    CoordObj.OIso V.O (CoordObj.kronFold q A) (CoordObj.kronFold q B) := by
  induction q with
  | zero => exact oIso_refl (V := V) _
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
    exact oIso_kron (V := V) (ih fun i => hAB i.castSucc) (hAB (Fin.last q))

private lemma oRestrict_kronFold {q : ℕ} {A B : Fin q → CoordObj K d}
    (hAB : ∀ i, CoordObj.ORestrict V.O (A i) (B i)) :
    CoordObj.ORestrict V.O (CoordObj.kronFold q A) (CoordObj.kronFold q B) := by
  induction q with
  | zero => exact CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
    exact CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
      (ih fun i => hAB i.castSucc) (hAB (Fin.last q))

private lemma oIso_kronFold_kron {q : ℕ} (A B : Fin q → CoordObj K d) :
    CoordObj.OIso V.O (CoordObj.kronFold q (fun i => CoordObj.kron (A i) (B i)))
      (CoordObj.kron (CoordObj.kronFold q A) (CoordObj.kronFold q B)) := by
  induction q with
  | zero =>
    rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero,
      CoordObj.kronFold, Fin.foldl_zero]
    exact oIso_symm (V := V) (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _)
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last,
      CoordObj.kronFold, Fin.foldl_succ_last]
    let X := CoordObj.kronFold q (fun i => A i.castSucc)
    let Y := CoordObj.kronFold q (fun i => B i.castSucc)
    let a := A (Fin.last q)
    let b := B (Fin.last q)
    have h1 := oIso_kron (V := V) (ih (fun i => A i.castSucc) (fun i => B i.castSucc)) (oIso_refl (V := V) (CoordObj.kron a b))
    have h2 := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O X Y (CoordObj.kron a b)
    have h3a := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O Y a b
    have h3b := oIso_kron (V := V) (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Y a) (oIso_refl (V := V) b)
    have h3c := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O a Y b
    have h3 := oIso_trans (V := V) (oIso_symm (V := V) h3a) (oIso_trans (V := V) h3b h3c)
    have h4 := oIso_kron (V := V) (oIso_refl (V := V) X) h3
    have h5 := oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O X a (CoordObj.kron Y b))
    exact oIso_trans (V := V) h1 (oIso_trans (V := V) h2 (oIso_trans (V := V) h4 h5))

private lemma oIso_kronFold_single {s : ℕ} (A : Fin s → CoordObj K d) (i₀ : Fin s) (X : CoordObj K d)
    (hother : ∀ i : Fin s, i ≠ i₀ → A i = CoordObj.one) (hi₀ : A i₀ = X) :
    CoordObj.OIso V.O (CoordObj.kronFold s A) X := by
  induction s with
  | zero => exact Fin.elim0 i₀
  | succ s ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last]
    revert hother hi₀
    refine Fin.lastCases (fun hother hi₀ => ?_) (fun j hother hi₀ => ?_) i₀
    · have hall1 : ∀ {t : ℕ} (C : Fin t → CoordObj K d), (∀ r, C r = CoordObj.one) →
          CoordObj.OIso V.O (CoordObj.kronFold t C) CoordObj.one := by
        intro t; induction t with
        | zero => intro _ _; exact oIso_refl (V := V) _
        | succ t iht =>
          intro C hC; rw [CoordObj.kronFold, Fin.foldl_succ_last, hC (Fin.last t)]
          exact oIso_trans (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)
            (iht (fun r => C r.castSucc) (fun r => hC r.castSucc))
      rw [hi₀]
      exact oIso_trans (V := V)
        (oIso_kron (V := V) (hall1 (fun r => A r.castSucc) (fun r => hother r.castSucc (Fin.castSucc_ne_last r)))
          (oIso_refl (V := V) X))
        (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O X)
    · have hlast : A (Fin.last s) = CoordObj.one := hother (Fin.last s) (Fin.castSucc_ne_last j).symm
      rw [hlast]
      exact oIso_trans (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)
        (ih (fun r => A r.castSucc) j (fun r hr => hother r.castSucc (fun h => hr (Fin.castSucc_injective s h))) hi₀)

private lemma oIso_kronProd_add {s : ℕ} (A : Fin s → CoordObj K d) (v w : Fin s → ℕ) :
    CoordObj.OIso V.O (CoordObj.kronProd A (fun i => v i + w i))
      (CoordObj.kron (CoordObj.kronProd A v) (CoordObj.kronProd A w)) :=
  oIso_trans (V := V)
    (oIso_kronFold_congr (V := V) fun i => oIso_kronPow_add (V := V) (A i) (v i) (w i))
    (oIso_kronFold_kron (V := V) (fun i => CoordObj.kronPow (A i) (v i))
      (fun i => CoordObj.kronPow (A i) (w i)))

private lemma oIso_kronProd_mul {s : ℕ} (A : Fin s → CoordObj K d) (k : ℕ) (v : Fin s → ℕ) :
    CoordObj.OIso V.O (CoordObj.kronProd A (fun i => k * v i))
      (CoordObj.kronPow (CoordObj.kronProd A v) k) := by
  induction k with
  | zero =>
    have h0 : ∀ Z : CoordObj K d, CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    rw [h0]
    have hones : ∀ i : Fin s, CoordObj.kronPow (A i) (0 * v i) = CoordObj.one := fun i => by
      rw [zero_mul]; exact h0 (A i)
    clear h0
    induction s with
    | zero => exact oIso_refl (V := V) _
    | succ s ihs =>
      rw [CoordObj.kronProd, CoordObj.kronFold, Fin.foldl_succ_last, hones (Fin.last s)]
      exact oIso_trans (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)
        (ihs (fun i => A i.castSucc) (fun i => v i.castSucc) (fun i => hones i.castSucc))
  | succ k ih =>
    have hadd : (fun i : Fin s => (k + 1) * v i) = fun i => k * v i + v i := by
      funext i; rw [Nat.add_mul, one_mul]
    rw [hadd]
    exact oIso_trans (V := V) (oIso_kronProd_add (V := V) A (fun i => k * v i) v)
      (oIso_kron (V := V) ih (oIso_refl (V := V) _))

private lemma oIso_kronProd_single {s : ℕ} (A : Fin s → CoordObj K d) (i₀ : Fin s) (k : ℕ) :
    CoordObj.OIso V.O (CoordObj.kronProd A (fun i => if i = i₀ then k else 0))
      (CoordObj.kronPow (A i₀) k) :=
  oIso_kronFold_single (V := V) (fun i => CoordObj.kronPow (A i) (if i = i₀ then k else 0)) i₀
    (CoordObj.kronPow (A i₀) k)
    (fun i hi => by
      rw [if_neg hi]; dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun r => (A i).dims r ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl)
    (by simp)

private lemma exp_val_close_bigAddSucc_fn (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m t : ℕ} (W : Fin (t + 1) → CoordObj K (d + m)) (b : Fin (t + 1) → ℝ)
    (hb_nn : ∀ i, 0 ≤ b i)
    (hb : ∀ (i : Fin (t + 1)) (η : ∀ j : Fin m, Fin ((W i).dims (Fin.natAdd d j)) → K),
      (∀ j r, η j r ∈ V.O) → (CoordObj.close (W i) η).NeZero →
      Real.exp (P.val (CoordObj.close (W i) η) / D) ≤ b i)
    (ξ : ∀ j : Fin m, Fin ((CoordObj.bigAddSucc W).dims (Fin.natAdd d j)) → K)
    (hξO : ∀ j r, ξ j r ∈ V.O)
    (hcl_ne : (CoordObj.close (CoordObj.bigAddSucc W) ξ).NeZero) :
    Real.exp (P.val (CoordObj.close (CoordObj.bigAddSucc W) ξ) / D) ≤ ∑ i : Fin (t + 1), b i := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_one]
    exact hb 0 ξ hξO hcl_ne
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    dsimp only [CoordObj.bigAddSucc] at ξ hξO hcl_ne ⊢
    rw [CoordObj.close_add hd] at hcl_ne ⊢
    let W₁ := CoordObj.bigAddSucc (fun i : Fin (t + 1) => W i.castSucc)
    let W₂ := W (Fin.last (t + 1))
    let ξ₁ : ∀ j : Fin m, Fin (W₁.dims (Fin.natAdd d j)) → K :=
      fun j i => ξ j ⟨i.1, by have h := i.2; dsimp only [W₁] at h ⊢; omega⟩
    let ξ₂ : ∀ j : Fin m, Fin (W₂.dims (Fin.natAdd d j)) → K :=
      fun j i => ξ j ⟨W₁.dims (Fin.natAdd d j) + i.1, by have h := i.2; dsimp only [W₁, W₂] at h ⊢; omega⟩
    let A₁ := CoordObj.close W₁ ξ₁
    let A₂ := CoordObj.close W₂ ξ₂
    change Real.exp (P.val (CoordObj.add A₁ A₂) / D) ≤ _
    change (CoordObj.add A₁ A₂).NeZero at hcl_ne
    by_cases hA₁ : A₁.NeZero <;> by_cases hA₂ : A₂.NeZero
    · rw [P.direct_add hA₁ hA₂, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)]
      exact add_le_add (ih (fun i => W i.castSucc) (fun i => b i.castSucc)
          (fun i => hb_nn i.castSucc) (fun i => hb i.castSucc) ξ₁ (fun j r => hξO j _) hA₁)
        (hb (Fin.last (t + 1)) ξ₂ (fun j r => hξO j _) hA₂)
    · have hA2_zero : ∀ idx, A₂.entry idx = 0 := by push Not at hA₂; exact hA₂
      have hR : CoordObj.ORestrict V.O (CoordObj.add A₁ A₂) A₁ := by
        refine ⟨fun s i j => if i.1 = j.1 then 1 else 0,
          fun s i j => by dsimp only []; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
        intro idx₁
        change CoordObj.addCoord A₁.entry A₂.entry idx₁ = _
        dsimp only [CoordObj.addCoord]
        by_cases h1a : ∀ s, (idx₁ s).1 < A₁.dims s
        · rw [dif_pos h1a]; symm
          rw [Finset.sum_eq_single (fun s => ⟨(idx₁ s).1, h1a s⟩)]
          · simp
          · intro idx₂ _ hne
            have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
              by_contra hall; push Not at hall; exact hne (funext fun s => Fin.ext (hall s).symm)
            obtain ⟨s₀, hs₀⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg h1a]
          have h0 : (if h2 : ∀ s, A₁.dims s ≤ (idx₁ s).1 then
              A₂.entry (fun s => ⟨(idx₁ s).1 - A₁.dims s, by
                have hlt := (idx₁ s).2; dsimp only [CoordObj.add] at hlt; have hge := h2 s; omega⟩)
              else 0) = 0 := by split_ifs; exact hA2_zero _; rfl
          rw [h0]; push Not at h1a; obtain ⟨s₀, hs₀⟩ := h1a
          symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
          have hne : (idx₁ s₀).1 ≠ (idx₂ s₀).1 := by have := (idx₂ s₀).2; omega
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne]), mul_zero]
      have h1 := ih (fun i => W i.castSucc) (fun i => b i.castSucc)
        (fun i => hb_nn i.castSucc) (fun i => hb i.castSucc) ξ₁ (fun j r => hξO j _) hA₁
      have hm := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl_ne hR) (le_of_lt hD))
      linarith [hb_nn (Fin.last (t + 1))]
    · have hA1_zero : ∀ idx, A₁.entry idx = 0 := by push Not at hA₁; exact hA₁
      have hR : CoordObj.ORestrict V.O (CoordObj.add A₁ A₂) A₂ := by
        refine ⟨fun s i j => if i.1 = A₁.dims s + j.1 then 1 else 0,
          fun s i j => by dsimp only []; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
        intro idx₁
        change CoordObj.addCoord A₁.entry A₂.entry idx₁ = _
        dsimp only [CoordObj.addCoord]
        by_cases h1a : ∀ s, (idx₁ s).1 < A₁.dims s
        · rw [dif_pos h1a, hA1_zero]
          symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
          have hne : (idx₁ ⟨0, hd⟩).1 ≠ A₁.dims ⟨0, hd⟩ + (idx₂ ⟨0, hd⟩).1 := by
            have := h1a ⟨0, hd⟩; omega
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [hne]), mul_zero]
        · by_cases h2a : ∀ s, A₁.dims s ≤ (idx₁ s).1
          · rw [dif_neg h1a, dif_pos h2a]; symm
            rw [Finset.sum_eq_single (fun s => ⟨(idx₁ s).1 - A₁.dims s, by
                have hlt := (idx₁ s).2; dsimp only [CoordObj.add] at hlt; have hge := h2a s; omega⟩)]
            · have hp : (∏ s : Fin d, if (idx₁ s).1 = A₁.dims s + ((idx₁ s).1 - A₁.dims s) then (1 : K) else 0) = 1 :=
                Finset.prod_eq_one fun s _ => by have := h2a s; rw [if_pos (by omega)]
              rw [hp, mul_one]
            · intro idx₂ _ hne
              have hex : ∃ s, (idx₁ s).1 ≠ A₁.dims s + (idx₂ s).1 := by
                by_contra hall; push Not at hall
                exact hne (funext fun s => Fin.ext (by have h1 := hall s; have h2 := h2a s; dsimp only []; omega))
              obtain ⟨s₀, hs₀⟩ := hex
              rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg h1a, dif_neg h2a]
            push Not at h2a; obtain ⟨s₀, hs₀⟩ := h2a
            symm; refine Finset.sum_eq_zero fun idx₂ _ => ?_
            have hne : (idx₁ s₀).1 ≠ A₁.dims s₀ + (idx₂ s₀).1 := by omega
            rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne]), mul_zero]
      have h2 := hb (Fin.last (t + 1)) ξ₂ (fun j r => hξO j _) hA₂
      have hm := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl_ne hR) (le_of_lt hD))
      have hsum_nn : 0 ≤ ∑ i : Fin (t + 1), b i.castSucc := Finset.sum_nonneg fun i _ => hb_nn i.castSucc
      linarith
    · exfalso
      obtain ⟨idx, hidx⟩ := hcl_ne
      change CoordObj.addCoord A₁.entry A₂.entry idx ≠ 0 at hidx
      dsimp only [CoordObj.addCoord] at hidx
      split_ifs at hidx
      · exact hA₁ ⟨_, hidx⟩
      · exact hA₂ ⟨_, hidx⟩
      · exact hidx rfl

/-- Key direct-sum closure bound: for any `q`, any `O`-closure of `(bigAddSucc A)^q ⊗ Z` obeys
`exp (P.val (close ...) / D) ≤ ∑ α : Fin q → Fin (s + 1), exp (P.betaVal (kronFold q (A ∘ α) ⊗ Z) / D)`. -/
private lemma exp_val_close_kronPow_bigAddSucc_kron (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m s : ℕ} (A : Fin (s + 1) → CoordObj K (d + m)) (hA : ∀ i, (A i).NeZero) :
    ∀ (q : ℕ) (Z : CoordObj K (d + m)), Z.NeZero →
      ∀ (ξ : ∀ j : Fin m, Fin ((CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc A) q) Z).dims (Fin.natAdd d j)) → K),
        (∀ j r, ξ j r ∈ V.O) →
        (CoordObj.close (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc A) q) Z) ξ).NeZero →
        Real.exp (P.val (CoordObj.close (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc A) q) Z) ξ) / D) ≤
          ∑ α : Fin q → Fin (s + 1),
            Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold q (fun r => A (α r))) Z) / D) := by
  intro q
  induction q with
  | zero =>
    intro Z hZ ξ hξO hcl_ne
    have h0 : CoordObj.kronPow (CoordObj.bigAddSucc A) 0 = CoordObj.one := by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hd0 : (fun r => (CoordObj.bigAddSucc A).dims r ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hd0; rfl
    have h1 : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc A) 0) Z)
        (CoordObj.kronPow (CoordObj.kron CoordObj.one Z) 1) := by
      rw [h0]; exact oIso_symm (V := V) (oIso_kronPow_one (V := V) _)
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 ξ hξO
    have hcl'_ne := neZero_of_oRestrict (V := V) hcl_ne hcl_R
    have hle := P.le_betaVal hD hd (kron_neZero ⟨fun _ => 0, one_ne_zero⟩ hZ) Nat.one_pos ξ' hξ'O hcl'_ne
    rw [Nat.cast_one, div_one] at hle
    have hval := le_trans (P.mono hcl_ne hcl_R) hle
    have hsum : (∑ α : Fin 0 → Fin (s + 1),
        Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold 0 (fun r => A (α r))) Z) / D)) =
        Real.exp (P.betaVal (CoordObj.kron CoordObj.one Z) / D) := by
      rw [Finset.sum_eq_single Fin.elim0]
      · rfl
      · intro α _ hne; exact absurd (funext fun r => Fin.elim0 r) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hval (le_of_lt hD))
  | succ q ih =>
    intro Z hZ ξ hξO hcl_ne
    -- Split `kronPow (bigAddSucc A) (q + 1) ⊗ Z ≅_O bigAddSucc (fun j => kronPow (bigAddSucc A) q ⊗ (A j ⊗ Z))`
    let B := CoordObj.bigAddSucc A
    let W : Fin (s + 1) → CoordObj K (d + m) :=
      fun j => CoordObj.kron (CoordObj.kronPow B q) (CoordObj.kron (A j) Z)
    have hIso : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow B (q + 1)) Z) (CoordObj.bigAddSucc W) := by
      have h1 : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow B (q + 1)) Z)
          (CoordObj.kron (CoordObj.kronPow B q) (CoordObj.kron B Z)) :=
        CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronPow B q) B Z
      have h2 := oIso_kron (V := V) (oIso_refl (V := V) (CoordObj.kronPow B q))
        (oIso_bigAddSucc_kron (V := V) (by omega) A Z)
      have h3 := oIso_kron_bigAddSucc (V := V) (by omega) (CoordObj.kronPow B q) (fun j => CoordObj.kron (A j) Z)
      exact oIso_trans (V := V) h1 (oIso_trans (V := V) h2 h3)
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hIso.1 ξ hξO
    have hcl'_ne := neZero_of_oRestrict (V := V) hcl_ne hcl_R
    have hbound := P.exp_val_close_bigAddSucc_fn hD hd W
      (fun j => ∑ α : Fin q → Fin (s + 1),
        Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold q (fun r => A (α r))) (CoordObj.kron (A j) Z)) / D))
      (fun j => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
      (fun j η hηO hηne => ih (CoordObj.kron (A j) Z) (kron_neZero (hA j) hZ) η hηO hηne)
      ξ' hξ'O hcl'_ne
    have hm := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl_ne hcl_R) (le_of_lt hD))
    let e : (Fin (s + 1) × (Fin q → Fin (s + 1))) ≃ (Fin (q + 1) → Fin (s + 1)) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun β => (β (Fin.last q), Fin.init β)
        left_inv := fun ⟨j, α⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun β => Fin.snoc_init_self β }
    have hsum_eq : (∑ j : Fin (s + 1), ∑ α : Fin q → Fin (s + 1),
          Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold q (fun r => A (α r))) (CoordObj.kron (A j) Z)) / D)) =
        ∑ β : Fin (q + 1) → Fin (s + 1),
          Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold (q + 1) (fun r => A (β r))) Z) / D) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨j, α⟩ => ?_
      congr 2
      have hfold : CoordObj.kronFold (q + 1) (fun r => A (e (j, α) r)) =
          CoordObj.kron (CoordObj.kronFold q (fun r => A (α r))) (A j) := by
        rw [CoordObj.kronFold, Fin.foldl_succ_last]
        have hlast : A (e (j, α) (Fin.last q)) = A j := by simp [e]
        have hinit : (fun r : Fin q => A (e (j, α) r.castSucc)) = fun r => A (α r) := by
          funext r; simp [e]
        change CoordObj.kron (CoordObj.kronFold q (fun r => A (e (j, α) r.castSucc))) (A (e (j, α) (Fin.last q))) = _
        rw [hinit, hlast]
      rw [hfold]
      exact P.betaVal_congr_oIso hD hd
        (kron_neZero (kronFold_neZero fun r => hA (α r)) (kron_neZero (hA j) hZ))
        (kron_neZero (kron_neZero (kronFold_neZero fun r => hA (α r)) (hA j)) hZ)
        (oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ _))
    linarith

/-- Binomial term restriction: `diag (N.choose r) ⊗ X^r ⊗ Y^(N-r) ≤_O (X ⊕ Y)^N` for `r ≤ N`. -/
private lemma oRestrict_binomial_term (hd : 0 < d) (X Y : CoordObj K d) :
    ∀ (N r : ℕ), r ≤ N →
      CoordObj.ORestrict V.O
        (CoordObj.kron (CoordObj.diag (N.choose r))
          (CoordObj.kron (CoordObj.kronPow X r) (CoordObj.kronPow Y (N - r))))
        (CoordObj.kronPow (CoordObj.add X Y) N) := by
  intro N
  have hd1 : (CoordObj.diag (K := K) (d := d) 1) = CoordObj.one := by
    dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx
    simp [CoordObj.diagCoord, Fin.eq_zero]
  have h0 : ∀ Z : CoordObj K d, CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
    dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
    have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
    cases hd0; rfl
  induction N with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp only [Nat.choose_zero_right, Nat.sub_zero, hd1, h0]
    exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb)
      (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1
      (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1
  | succ N ih =>
    intro r hr
    rcases r with _ | r
    · simp only [Nat.choose_zero_right, Nat.sub_zero, hd1, h0]
      have h1 : CoordObj.ORestrict V.O
          (CoordObj.kron CoordObj.one (CoordObj.kron CoordObj.one (CoordObj.kronPow Y (N + 1))))
          (CoordObj.kronPow Y (N + 1)) :=
        CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb)
          (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1
          (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1
      exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1
        (oRestrict_kronPow (V := V) (CoordObj.oRestrict_add_right V.zero_mem_O V.one_mem_O hd X Y) (N + 1))
    · by_cases htop : r = N
      · subst htop
        simp only [Nat.choose_self, Nat.sub_self, hd1, h0]
        have h1 : CoordObj.ORestrict V.O
            (CoordObj.kron CoordObj.one (CoordObj.kron (CoordObj.kronPow X (r + 1)) CoordObj.one))
            (CoordObj.kronPow X (r + 1)) :=
          CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb)
            (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).1
            (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _).1
        exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb) h1
          (oRestrict_kronPow (V := V) (CoordObj.oRestrict_add_left V.zero_mem_O V.one_mem_O X Y) (r + 1))
      · have hr_lt : r < N := by omega
        have hr1_le : r + 1 ≤ N := by omega
        have hsub1 : N + 1 - (r + 1) = N - r := by omega
        have hsub2 : N - r = (N - (r + 1)) + 1 := by omega
        rw [Nat.choose_succ_succ, hsub1]
        have hch_add := CoordObj.oIso_diag_add (K := K) (d := d) V.zero_mem_O V.one_mem_O hd
          (N.choose r) (N.choose (r + 1))
        let Z := CoordObj.kron (CoordObj.kronPow X (r + 1)) (CoordObj.kronPow Y (N - r))
        have hsplit : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag (N.choose r + N.choose (r + 1))) Z)
            (CoordObj.add (CoordObj.kron (CoordObj.diag (N.choose r)) Z)
              (CoordObj.kron (CoordObj.diag (N.choose (r + 1))) Z)) := by
          have h1 := oIso_kron (V := V) hch_add (oIso_refl (V := V) Z)
          have h2 := CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O
            (CoordObj.add (CoordObj.diag (N.choose r)) (CoordObj.diag (N.choose (r + 1)))) Z
          have h3 := oIso_symm (V := V) (CoordObj.oIso_kron_add_left V.zero_mem_O V.one_mem_O hd Z
            (CoordObj.diag (N.choose r)) (CoordObj.diag (N.choose (r + 1))))
          have h4 := oIso_add (V := V)
            (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Z (CoordObj.diag (N.choose r)))
            (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Z (CoordObj.diag (N.choose (r + 1))))
          exact oIso_trans (V := V) h1 (oIso_trans (V := V) h2 (oIso_trans (V := V) h3 h4))
        -- Term 1: `diag (N.choose r) ⊗ (X^(r+1) ⊗ Y^(N-r)) ≤_O (X+Y)^N ⊗ X`
        have hT1 : CoordObj.ORestrict V.O (CoordObj.kron (CoordObj.diag (N.choose r)) Z)
            (CoordObj.kron (CoordObj.kronPow (CoordObj.add X Y) N) X) := by
          have hrearr : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag (N.choose r)) Z)
              (CoordObj.kron (CoordObj.kron (CoordObj.diag (N.choose r))
                (CoordObj.kron (CoordObj.kronPow X r) (CoordObj.kronPow Y (N - r)))) X) := by
            have ha := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronPow X r) X (CoordObj.kronPow Y (N - r))
            have hb := oIso_kron (V := V) (oIso_refl (V := V) (CoordObj.kronPow X r))
              (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O X (CoordObj.kronPow Y (N - r)))
            have hc := oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronPow X r) (CoordObj.kronPow Y (N - r)) X)
            have hZ := oIso_trans (V := V) ha (oIso_trans (V := V) hb hc)
            exact oIso_trans (V := V) (oIso_kron (V := V) (oIso_refl (V := V) _) hZ)
              (oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ X))
          exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) hrearr.1
            (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
              (ih r (le_of_lt hr_lt)) (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O X))
        -- Term 2: `diag (N.choose (r+1)) ⊗ (X^(r+1) ⊗ Y^(N-r)) ≤_O (X+Y)^N ⊗ Y`
        have hT2 : CoordObj.ORestrict V.O (CoordObj.kron (CoordObj.diag (N.choose (r + 1))) Z)
            (CoordObj.kron (CoordObj.kronPow (CoordObj.add X Y) N) Y) := by
          have hYpow : CoordObj.kronPow Y (N - r) = CoordObj.kron (CoordObj.kronPow Y (N - (r + 1))) Y := by
            rw [hsub2]; rfl
          have hrearr : CoordObj.OIso V.O (CoordObj.kron (CoordObj.diag (N.choose (r + 1))) Z)
              (CoordObj.kron (CoordObj.kron (CoordObj.diag (N.choose (r + 1)))
                (CoordObj.kron (CoordObj.kronPow X (r + 1)) (CoordObj.kronPow Y (N - (r + 1))))) Y) := by
            dsimp only [Z]; rw [hYpow]
            have hZ := oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O
              (CoordObj.kronPow X (r + 1)) (CoordObj.kronPow Y (N - (r + 1))) Y)
            exact oIso_trans (V := V) (oIso_kron (V := V) (oIso_refl (V := V) _) hZ)
              (oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ Y))
          exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) hrearr.1
            (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
              (ih (r + 1) hr1_le) (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O Y))
        have hcomb := CoordObj.oRestrict_add V.zero_mem_O hT1 hT2
        have hjoin := (CoordObj.oIso_kron_add_left V.zero_mem_O V.one_mem_O hd
          (CoordObj.kronPow (CoordObj.add X Y) N) X Y).1
        exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb) hsplit.1
          (CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb) hcomb hjoin)

/-- Supergradient existence at a strictly positive point for a continuous, positively homogeneous,
superadditive function on `Fin s → ℝ`. -/
private lemma supergradient_of_concave_homog {s : ℕ} (b : (Fin s → ℝ) → ℝ)
    (hcont : Continuous b)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b (c • y) = c * b y)
    (hsup : ∀ y z : Fin s → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) → b y + b z ≤ b (y + z))
    (x : Fin s → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ u : Fin s → ℝ, b x = ∑ i : Fin s, u i * x i ∧
      ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b y ≤ ∑ i : Fin s, u i * y i := by
  let S : Set ((Fin s → ℝ) × ℝ) := { p | (∀ i : Fin s, 0 < p.1 i) ∧ p.2 < b p.1 }
  have hS_open : IsOpen S := by
    have h1 : IsOpen { p : (Fin s → ℝ) × ℝ | ∀ i : Fin s, 0 < p.1 i } := by
      have heq : { p : (Fin s → ℝ) × ℝ | ∀ i : Fin s, 0 < p.1 i } =
          ⋂ i : Fin s, { p : (Fin s → ℝ) × ℝ | (0 : ℝ) < p.1 i } := by ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
    exact h1.inter (isOpen_lt continuous_snd (hcont.comp continuous_fst))
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a c ha hc hac
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hc1 : c = 1 := by linarith
        rw [hc1, zero_mul, zero_add, one_mul]; exact hp₂.1 i
      · nlinarith [hp₁.1 i, hp₂.1 i]
    · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have hlt : a * p₁.2 + c * p₂.2 < a * b p₁.1 + c * b p₂.1 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hc1 : c = 1 := by linarith
          rw [hc1, zero_mul, zero_add, zero_mul, zero_add, one_mul, one_mul]; exact hp₂.2
        · nlinarith [hp₁.2, hp₂.2]
      have hconc : a * b p₁.1 + c * b p₂.1 ≤ b (a • p₁.1 + c • p₂.1) := by
        rw [← hhom a ha p₁.1 (fun i => le_of_lt (hp₁.1 i)),
          ← hhom c hc p₂.1 (fun i => le_of_lt (hp₂.1 i))]
        exact hsup (a • p₁.1) (c • p₂.1)
          (fun i => mul_nonneg ha (le_of_lt (hp₁.1 i)))
          (fun i => mul_nonneg hc (le_of_lt (hp₂.1 i)))
      exact lt_of_lt_of_le hlt hconc
  have hx_not : (x, b x) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv hS_open hx_not
  let α : ℝ := f (0, 1)
  have hα_pos : 0 < α := by
    have hlt := hf (x, b x - 1) ⟨hx, by linarith⟩
    have hsplit : (x, b x) = (x, b x - 1) + (0, 1) := by ext <;> simp
    rw [hsplit, map_add] at hlt; linarith
  let u : Fin s → ℝ := fun i => - f (Pi.single i (1 : ℝ), 0) / α
  have hf_eq : ∀ (y : Fin s → ℝ) (t : ℝ), f (y, t) = α * (t - ∑ i : Fin s, u i * y i) := by
    intro y t
    have hdecomp : (y, t) = (∑ i : Fin s, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) + t • (0, 1) := by
      apply Prod.ext
      · funext j
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, zero_add, mul_one]
    rw [hdecomp, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
    have hterm : ∀ i : Fin s, y i * f (Pi.single i (1 : ℝ), 0) = - (α * (u i * y i)) := fun i => by
      dsimp only [u]; field_simp [ne_of_gt hα_pos]
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change -(α * ∑ i : Fin s, u i * y i) + t * α = α * (t - ∑ i : Fin s, u i * y i); ring
  have hdiff : ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) →
      b y - ∑ i : Fin s, u i * y i ≤ b x - ∑ i : Fin s, u i * x i := by
    intro y hy
    let yseq : ℕ → (Fin s → ℝ) := fun n i => y i + 1 / ((n : ℝ) + 1)
    let pseq : ℕ → (Fin s → ℝ) × ℝ := fun n => (yseq n, b (yseq n) - 1 / ((n : ℝ) + 1))
    have hinv_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_tend : Tendsto yseq atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]; intro i
      simpa [yseq] using (tendsto_const_nhds (x := y i)).add hinv_tend
    have hp_tend : Tendsto pseq atTop (𝓝 (y, b y)) :=
      hy_tend.prodMk_nhds (by simpa using (hcont.tendsto y |>.comp hy_tend).sub hinv_tend)
    have hf_le : f (y, b y) ≤ f (x, b x) := by
      refine le_of_tendsto ((f.continuous.tendsto _).comp hp_tend)
        (Filter.Eventually.of_forall fun n => le_of_lt (hf (pseq n) ?_))
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨fun i => by dsimp only [pseq, yseq]; linarith [hy i], by dsimp only [pseq]; linarith⟩
    rw [hf_eq y (b y), hf_eq x (b x)] at hf_le
    exact le_of_mul_le_mul_left hf_le hα_pos
  have hb0 : b 0 = 0 := by simpa using hhom 0 le_rfl 0 (fun _ => le_rfl)
  have hle0 : 0 ≤ b x - ∑ i : Fin s, u i * x i := by simpa [hb0] using hdiff 0 (fun _ => le_rfl)
  have hge0 : b x - ∑ i : Fin s, u i * x i ≤ 0 := by
    have h2 := hdiff ((2 : ℝ) • x) (fun i => by simp [Pi.smul_apply]; linarith [hx i])
    rw [hhom 2 (by norm_num) x (fun i => le_of_lt (hx i))] at h2
    have hsum2 : ∑ i : Fin s, u i * ((2 : ℝ) • x) i = 2 * ∑ i : Fin s, u i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
    rw [hsum2] at h2; linarith
  have hzero : b x - ∑ i : Fin s, u i * x i = 0 := le_antisymm hge0 hle0
  exact ⟨u, by linarith, fun y hy => by linarith [hdiff y hy]⟩

/-- Discrete supergradient for a superadditive, positively homogeneous, monotone Lipschitz function
`bNat : (Fin s → ℕ) → ℝ` at any strictly positive integer weight `w₀`. -/
private lemma exists_supergradient_discrete {s : ℕ} (bNat : (Fin s → ℕ) → ℝ) (L : Fin s → ℝ)
    (hL_nn : ∀ i, 0 ≤ L i)
    (h0 : bNat 0 = 0)
    (hhom : ∀ (k : ℕ) (v : Fin s → ℕ), bNat (fun i => k * v i) = (k : ℝ) * bNat v)
    (hsup : ∀ v w : Fin s → ℕ, bNat v + bNat w ≤ bNat (fun i => v i + w i))
    (hmono_lip : ∀ v w : Fin s → ℕ, (∀ i, v i ≤ w i) →
      bNat v ≤ bNat w ∧ bNat w ≤ bNat v + ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i)
    (w₀ : Fin s → ℕ) (hw₀ : ∀ i, 0 < w₀ i) :
    ∃ u : Fin s → ℝ,
      bNat w₀ = ∑ i : Fin s, u i * (w₀ i : ℝ) ∧
      ∀ v : Fin s → ℕ, bNat v ≤ ∑ i : Fin s, u i * (v i : ℝ) := by
  let Ltot : ℝ := ∑ i : Fin s, L i
  have hLtot_nn : 0 ≤ Ltot := Finset.sum_nonneg fun i _ => hL_nn i
  have hlip : ∀ v w : Fin s → ℕ, |bNat v - bNat w| ≤ ∑ i : Fin s, |(v i : ℝ) - (w i : ℝ)| * L i := by
    intro v w
    let mv : Fin s → ℕ := fun i => min (v i) (w i)
    have hmv := hmono_lip mv v (fun i => min_le_left _ _)
    have hmw := hmono_lip mv w (fun i => min_le_right _ _)
    have hsv : ∀ i, ((v i - mv i : ℕ) : ℝ) ≤ |(v i : ℝ) - (w i : ℝ)| := fun i => by
      rw [Nat.cast_sub (min_le_left _ _)]
      rcases le_total (v i) (w i) with h | h
      · change (v i : ℝ) - (min (v i) (w i) : ℕ) ≤ _; rw [min_eq_left h, sub_self]; exact abs_nonneg _
      · change (v i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    have hsw : ∀ i, ((w i - mv i : ℕ) : ℝ) ≤ |(v i : ℝ) - (w i : ℝ)| := fun i => by
      rw [Nat.cast_sub (min_le_right _ _)]
      rcases le_total (v i) (w i) with h | h
      · change (w i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; linarith
      · change (w i : ℝ) - (min (v i) (w i) : ℕ) ≤ _; rw [min_eq_right h, sub_self]; exact abs_nonneg _
    rw [abs_le]
    exact ⟨by linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_right (hsw i) (hL_nn i)],
      by linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_right (hsv i) (hL_nn i)]⟩
  let f : ℕ → (Fin s → ℝ) → ℝ := fun N y => bNat (fun i => Nat.floor ((N : ℝ) * max 0 (y i))) / (N : ℝ)
  have hf_cauchy_step : ∀ (y : Fin s → ℝ) (N M : ℕ), 0 < N → 0 < M →
      |f (N * M) y - f N y| ≤ Ltot / (N : ℝ) := by
    intro y N M hN hM
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hNM_pos : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by positivity
    have hfN_eq : f N y = bNat (fun i => M * Nat.floor ((N : ℝ) * max 0 (y i))) / ((N * M : ℕ) : ℝ) := by
      dsimp only [f]; rw [hhom M, Nat.cast_mul]; field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
    rw [hfN_eq]; dsimp only [f]; rw [← sub_div, abs_div, abs_of_pos hNM_pos]
    have hbound : |bNat (fun i => Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i))) -
        bNat (fun i => M * Nat.floor ((N : ℝ) * max 0 (y i)))| ≤ (M : ℝ) * Ltot := by
      refine le_trans (hlip _ _) ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hL_nn i)
      have hfl1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_max_left 0 (y i)))
      have hfl2 := Nat.lt_floor_add_one ((N : ℝ) * max 0 (y i))
      have hle_fl : M * Nat.floor ((N : ℝ) * max 0 (y i)) ≤ Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) :=
        Nat.le_floor (by rw [Nat.cast_mul, Nat.cast_mul]; nlinarith)
      have hfl3 := Nat.floor_le (mul_nonneg (le_of_lt hNM_pos) (le_max_left 0 (y i)))
      have hfl3' : (Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) : ℝ) ≤ (N : ℝ) * (M : ℝ) * max 0 (y i) := by
        rw [← Nat.cast_mul]; exact hfl3
      have hM_mul : ((M * Nat.floor ((N : ℝ) * max 0 (y i)) : ℕ) : ℝ) =
          (M : ℝ) * (Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) := Nat.cast_mul _ _
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_fl)), hM_mul]
      nlinarith
    calc _ ≤ ((M : ℝ) * Ltot) / ((N * M : ℕ) : ℝ) := div_le_div_of_nonneg_right hbound (le_of_lt hNM_pos)
      _ = Ltot / (N : ℝ) := by rw [Nat.cast_mul]; field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
  have hf_cauchy : ∀ y : Fin s → ℝ, CauchySeq (fun N => f N y) := fun y => by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * Ltot / ε + 1)
    refine ⟨max K₀ 1, fun N hN M hM => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hM)
    have h1 := hf_cauchy_step y N M hN_pos hM_pos
    have h2 := hf_cauchy_step y M N hM_pos hN_pos
    rw [mul_comm M N] at h2
    have htri := abs_sub_le (f N y) (f (N * M) y) (f M y)
    rw [abs_sub_comm (f N y) (f (N * M) y)] at htri
    have hK₀N : (K₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hK₀M : (K₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hM
    have hdivN : Ltot / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; have := (div_lt_iff₀ hε).mp (by linarith : 2 * Ltot / ε < (N : ℝ)); linarith
    have hdivM : Ltot / (M : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]; have := (div_lt_iff₀ hε).mp (by linarith : 2 * Ltot / ε < (M : ℝ)); linarith
    rw [Real.dist_eq]; linarith
  let b : (Fin s → ℝ) → ℝ := fun y => limUnder atTop (fun N => f N y)
  have hb_tend : ∀ y : Fin s → ℝ, Tendsto (fun N => f N y) atTop (𝓝 (b y)) := fun y => by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hf_cauchy y); dsimp only [b]; rwa [hl.limUnder_eq]
  have hb_lip : ∀ y z : Fin s → ℝ, |b y - b z| ≤ ∑ i : Fin s, |y i - z i| * L i := by
    intro y z
    have hbt : Tendsto (fun N : ℕ => (∑ i : Fin s, |y i - z i| * L i) + Ltot / (N : ℝ))
        atTop (𝓝 (∑ i : Fin s, |y i - z i| * L i)) := by
      simpa using (tendsto_const_nhds (x := ∑ i : Fin s, |y i - z i| * L i)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine le_of_tendsto_of_tendsto ((hb_tend y).sub (hb_tend z)).abs hbt ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [f]; rw [← sub_div, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    refine le_trans (hlip _ _) ?_
    have hstep : ∀ i : Fin s,
        |(Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) - (Nat.floor ((N : ℝ) * max 0 (z i)) : ℝ)| ≤
          (N : ℝ) * |y i - z i| + 1 := fun i => by
      have h1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_max_left 0 (y i)))
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * max 0 (y i))
      have h3 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_max_left 0 (z i)))
      have h4 := Nat.lt_floor_add_one ((N : ℝ) * max 0 (z i))
      have hmax : |max (0 : ℝ) (y i) - max 0 (z i)| ≤ |y i - z i| := by
        rw [abs_le]; constructor
        · have := le_abs_self (z i - y i); rw [abs_sub_comm] at this
          have h5 : max (0 : ℝ) (z i) ≤ max 0 (y i) + |y i - z i| :=
            max_le (by linarith [le_max_left (0 : ℝ) (y i), abs_nonneg (y i - z i)]) (by linarith [le_max_right (0 : ℝ) (y i)])
          linarith
        · have := le_abs_self (y i - z i)
          have h5 : max (0 : ℝ) (y i) ≤ max 0 (z i) + |y i - z i| :=
            max_le (by linarith [le_max_left (0 : ℝ) (z i), abs_nonneg (y i - z i)]) (by linarith [le_max_right (0 : ℝ) (z i)])
          linarith
      rw [abs_le] at hmax ⊢; constructor <;> nlinarith
    calc _ ≤ ∑ i : Fin s, ((N : ℝ) * |y i - z i| + 1) * L i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hstep i) (hL_nn i)
      _ = ((∑ i : Fin s, |y i - z i| * L i) + Ltot / (N : ℝ)) * (N : ℝ) := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [div_mul_cancel₀ _ (ne_of_gt hN_pos)]; congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
  have hb_cont : Continuous b := by
    rw [Metric.continuous_iff]; intro y ε hε
    refine ⟨ε / (Ltot + 1), by positivity, fun z hzy => ?_⟩
    rw [Real.dist_eq]
    calc |b z - b y| ≤ ∑ i : Fin s, |z i - y i| * L i := hb_lip z y
      _ ≤ ∑ i : Fin s, dist z y * L i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using dist_le_pi_dist z y i) (hL_nn i)
      _ = dist z y * Ltot := (Finset.mul_sum ..).symm
      _ < (ε / (Ltot + 1)) * (Ltot + 1) := by have := dist_nonneg (x := z) (y := y); nlinarith
      _ = ε := div_mul_cancel₀ _ (by linarith)
  have hb_sup : ∀ y z : Fin s → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) → b y + b z ≤ b (y + z) := by
    intro y z hy hz
    refine le_of_tendsto_of_tendsto ((hb_tend y).add (hb_tend z)) (hb_tend (y + z)) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [f]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    refine le_trans (hsup _ _) (hmono_lip _ _ fun i => ?_).1
    simp only [Pi.add_apply]
    rw [max_eq_right (hy i), max_eq_right (hz i), max_eq_right (add_nonneg (hy i) (hz i)), mul_add]
    exact Nat.le_floor (by
      push_cast; exact add_le_add (Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hy i)))
        (Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hz i))))
  have hb_nat : ∀ v : Fin s → ℕ, b (fun i => (v i : ℝ)) = bNat v := fun v => by
    have hc : ∀ᶠ N : ℕ in atTop, f N (fun i => (v i : ℝ)) = bNat v := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [f]
      have hfl : (fun i : Fin s => Nat.floor ((N : ℝ) * max 0 (v i : ℝ))) = fun i => N * v i :=
        funext fun i => by rw [max_eq_right (Nat.cast_nonneg (v i)), ← Nat.cast_mul, Nat.floor_natCast]
      rw [hfl, hhom N v, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
    exact tendsto_nhds_unique (hb_tend _) (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm))
  have hb_hom : ∀ (c : ℝ), 0 ≤ c → ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b (c • y) = c * b y := by
    intro c hc y hy
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hb0 : b 0 = 0 := by
        have h := hb_nat 0; rw [show (fun i : Fin s => ((0 : Fin s → ℕ) i : ℝ)) = 0 from funext fun _ => by simp] at h
        rw [h, h0]
      simp [hb0]
    · have hMc : Tendsto (fun N : ℕ => Nat.floor ((N : ℝ) * c)) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro K₀; obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K₀ : ℝ) / c + 1)
        refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
        have hN_r : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have := (div_lt_iff₀ hc_pos).mp (show (K₀ : ℝ) / c < (N : ℝ) by linarith); linarith
      have hrat : Tendsto (fun N : ℕ => (Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) atTop (𝓝 c) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (show Tendsto (fun N : ℕ => c - (1 : ℝ) / (N : ℝ)) atTop (𝓝 c) by
            simpa using (tendsto_const_nhds (x := c)).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
          tendsto_const_nhds
          (by filter_upwards [eventually_gt_atTop 0] with N hN
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
              rw [sub_div' (ne_of_gt hN_pos), div_le_div_iff_of_pos_right hN_pos]
              linarith [Nat.lt_floor_add_one ((N : ℝ) * c)])
          (by filter_upwards [eventually_gt_atTop 0] with N hN
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
              rw [div_le_iff₀ hN_pos, mul_comm c]
              exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hc_pos)))
      have hdiff0 : Tendsto (fun N : ℕ =>
          f N (c • y) - ((Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) * f (Nat.floor ((N : ℝ) * c)) y)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := ∑ i : Fin s, (y i + 1) * L i) |>.div_atTop tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_gt_atTop 0, hMc.eventually (eventually_gt_atTop 0)] with N hN hM
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hM_pos : (0 : ℝ) < (Nat.floor ((N : ℝ) * c) : ℝ) := Nat.cast_pos.mpr hM
        rw [Real.norm_eq_abs]; dsimp only [f]
        have hcan : ((Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) *
            (bNat (fun i => Nat.floor ((Nat.floor ((N : ℝ) * c) : ℝ) * max 0 (y i))) /
              (Nat.floor ((N : ℝ) * c) : ℝ)) =
            bNat (fun i => Nat.floor ((Nat.floor ((N : ℝ) * c) : ℝ) * max 0 (y i))) / (N : ℝ) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
        rw [hcan, ← sub_div, abs_div, abs_of_pos hN_pos]
        refine div_le_div_of_nonneg_right (le_trans (hlip _ _) (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right ?_ (hL_nn i))) (le_of_lt hN_pos)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [max_eq_right (mul_nonneg (le_of_lt hc_pos) (hy i)), max_eq_right (hy i)]
        have hM1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hc_pos))
        have hM2 := Nat.lt_floor_add_one ((N : ℝ) * c)
        have hf1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (mul_nonneg (le_of_lt hc_pos) (hy i)))
        have hf2 := Nat.lt_floor_add_one ((N : ℝ) * (c * y i))
        have hf3 := Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (hy i))
        have hf4 := Nat.lt_floor_add_one ((Nat.floor ((N : ℝ) * c) : ℝ) * y i)
        rw [abs_le]; constructor <;> nlinarith [hy i]
      exact tendsto_nhds_unique (hb_tend (c • y)) (by simpa using hdiff0.add (hrat.mul ((hb_tend y).comp hMc)))
  obtain ⟨u, hu_eq, hu_le⟩ := supergradient_of_concave_homog b hb_cont hb_hom hb_sup
    (fun i => (w₀ i : ℝ)) (fun i => Nat.cast_pos.mpr (hw₀ i))
  exact ⟨u, by rw [← hb_nat w₀]; exact hu_eq, fun v => by rw [← hb_nat v]; exact hu_le _ fun i => Nat.cast_nonneg (v i)⟩

private lemma vfield_ν_inv (V : VField K) {x : K} {q : ℚ} (hx : V.ν x = ↑q) :
    V.ν x⁻¹ = ↑(-q) := by
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, V.ν_zero] at hx; exact WithTop.top_ne_coe hx
  have h := V.ν_mul x x⁻¹
  rw [mul_inv_cancel₀ hx_ne, V.ν_one, hx] at h
  have hne : V.ν x⁻¹ ≠ ⊤ := fun ht => by rw [ht, add_top] at h; exact WithTop.coe_ne_top h
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨r, hr⟩
  rw [← hr, ← WithTop.coe_add] at h
  have hr_eq : r = -q := by have := WithTop.coe_injective h.symm; linarith
  rw [← hr, hr_eq]

private lemma vfield_ν_pow (V : VField K) {x : K} {q : ℚ} (hx : V.ν x = ↑q) (n : ℕ) :
    V.ν (x ^ n) = ↑((n : ℚ) * q) := by
  induction n with
  | zero => simp [V.ν_one]
  | succ n ih => rw [pow_succ, V.ν_mul, ih, hx, ← WithTop.coe_add]; congr 1; push_cast; ring

private lemma vfield_νMin_congr (V : VField K) {X Y : CoordObj K d}
    (hX : X.NeZero) (hY : Y.NeZero) (hXY : X = Y) : V.νMin hX = V.νMin hY := by
  subst hXY; rfl

private lemma vfield_νMin_smul (V : VField K) {c : K} {q : ℚ} (hc : V.ν c = ↑q) (hc_ne : c ≠ 0)
    {X : CoordObj K d} (hX : X.NeZero) :
    V.νMin (smul_neZero hc_ne hX) = V.νMin hX + q := by
  have h1 : ∀ idx, V.ν ((CoordObj.smul c X).entry idx) = V.ν (X.entry idx) + ↑q := fun idx => by
    change V.ν (c * X.entry idx) = _; rw [V.ν_mul, hc, add_comm]
  apply le_antisymm
  · obtain ⟨idx, hidx⟩ := V.νMin_attained hX
    have hle := V.νMin_le (smul_neZero hc_ne hX) idx
    rw [h1 idx, hidx, ← WithTop.coe_add] at hle; exact WithTop.coe_le_coe.mp hle
  · obtain ⟨idx, hidx⟩ := V.νMin_attained (smul_neZero hc_ne hX)
    have hle := V.νMin_le hX idx
    have h2 := add_le_add hle (le_rfl (a := (↑q : WithTop ℚ)))
    rw [← h1 idx, hidx, ← WithTop.coe_add] at h2; exact WithTop.coe_le_coe.mp h2

private lemma vfield_νMin_diag (V : VField K) {q : ℕ} (hq : 0 < q) :
    V.νMin (X := (CoordObj.diag (K := K) (d := d) q)) (diag_neZero hq) = 0 := by
  apply le_antisymm
  · have hle := V.νMin_le (X := (CoordObj.diag (K := K) (d := d) q)) (diag_neZero hq) (fun _ => ⟨0, hq⟩)
    have heq : (CoordObj.diag (K := K) (d := d) q).entry (fun _ => ⟨0, hq⟩) = 1 := if_pos (fun _ _ => rfl)
    rw [heq, V.ν_one] at hle
    exact WithTop.coe_le_coe.mp hle
  · obtain ⟨idx, hidx⟩ := V.νMin_attained (X := (CoordObj.diag (K := K) (d := d) q)) (diag_neZero hq)
    change V.ν (CoordObj.diagCoord q idx) = _ at hidx
    dsimp only [CoordObj.diagCoord] at hidx
    split_ifs at hidx
    · rw [V.ν_one] at hidx; exact le_of_eq (WithTop.coe_injective hidx)
    · rw [V.ν_zero] at hidx; exact absurd hidx WithTop.top_ne_coe

/-- Finite-list valued supergradient satisfying all structural axioms on `A : Fin s → CoordObj K (d + m)`. -/
private lemma exists_finite_list_support_val (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m s : ℕ} (hs : 0 < s) (A : Fin s → CoordObj K (d + m)) (hA : ∀ i, (A i).NeZero)
    (M : ℕ) (hM : 0 < M) :
    let Ltot : ℝ := ∑ i : Fin s, D * ∑ r : Fin (d + m), Real.log ((A i).dims r : ℝ)
    ∃ u : Fin s → ℝ,
      (∀ i, -(V.νMin (hA i) : ℝ) ≤ u i ∧
        u i ≤ -(V.νMin (hA i) : ℝ) + D * ∑ r : Fin (d + m), Real.log ((A i).dims r : ℝ)) ∧
      (P.betaVal (A ⟨0, hs⟩) ≤ u ⟨0, hs⟩ ∧
        u ⟨0, hs⟩ ≤ P.betaVal (A ⟨0, hs⟩) + Ltot / (M : ℝ)) ∧
      (∀ i j, CoordObj.ORestrict V.O (A i) (A j) → u i ≤ u j) ∧
      (∀ i j k, A i = CoordObj.kron (A j) (A k) → u i = u j + u k) ∧
      (∀ i j (c : K) (q : ℚ), V.ν c = ↑q → A i = CoordObj.smul c (A j) → u i = u j - (q : ℝ)) ∧
      (∀ i (q : ℕ), 0 < q → A i = CoordObj.diag q → u i = D * Real.log (q : ℝ)) ∧
      (∀ i (X : CoordObj K d), X.NeZero → A i = CoordObj.relabel (Fin.castAdd m) X → u i = P.val X) ∧
      (∀ i j k, A i = CoordObj.add (A j) (A k) →
        Real.exp (u i / D) = Real.exp (u j / D) + Real.exp (u k / D)) := by
  have hd' : 0 < d + m := by omega
  -- Pick minimal-valuation entry `a i` for each `A i` and normalize `B i = a_i⁻¹ • A i`
  have ha_ex : ∀ i : Fin s, ∃ a : K, a ≠ 0 ∧ V.ν a = ↑(V.νMin (hA i)) ∧
      CoordObj.ORestrict V.O CoordObj.one (CoordObj.smul a⁻¹ (A i)) ∧
      CoordObj.ORestrict V.O (CoordObj.smul a⁻¹ (A i)) (CoordObj.diag (∏ r, (A i).dims r)) := fun i => by
    obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained (hA i)
    let a : K := (A i).entry idx₀
    have ha_ν0 : V.ν a = ↑(V.νMin (hA i)) := hidx₀
    have ha_ne : a ≠ 0 := fun h0 => by rw [h0, V.ν_zero] at ha_ν0; exact WithTop.top_ne_coe ha_ν0
    have hνinv : V.ν a⁻¹ = ↑(-V.νMin (hA i)) := vfield_ν_inv V ha_ν0
    have hB_O : ∀ idx, (CoordObj.smul a⁻¹ (A i)).entry idx ∈ V.O := fun idx => by
      change (0 : WithTop ℚ) ≤ V.ν (a⁻¹ * (A i).entry idx)
      rw [V.ν_mul, hνinv]
      have hle := V.νMin_le (hA i) idx
      have h1 := add_le_add (le_rfl (a := (↑(-V.νMin (hA i)) : WithTop ℚ))) hle
      rwa [← WithTop.coe_add, neg_add_cancel] at h1
    refine ⟨a, ha_ne, ha_ν0, ?_, CoordObj.oRestrict_le_diag_of_O V.zero_mem_O V.one_mem_O hd' hB_O⟩
    exact CoordObj.oRestrict_one_of_unit V.zero_mem_O V.one_mem_O hd' (X := CoordObj.smul a⁻¹ (A i))
      (idx₀ := idx₀) (inv := (1 : K)) V.one_mem_O (by change (a⁻¹ * a) * 1 = 1; rw [mul_one, inv_mul_cancel₀ ha_ne])
  choose a ha_ne ha_ν h1_le_B hB_le_diag using ha_ex
  let B : Fin s → CoordObj K (d + m) := fun i => CoordObj.smul (a i)⁻¹ (A i)
  have hB_ne : ∀ i, (B i).NeZero := fun i => smul_neZero (inv_ne_zero (ha_ne i)) (hA i)
  have hA_eq_smul : ∀ i, A i = CoordObj.smul (a i) (B i) := fun i => by
    dsimp only [B, CoordObj.smul]; cases hAi : A i; congr 1; funext idx
    rw [← mul_assoc, mul_inv_cancel₀ (ha_ne i), one_mul]
  have hdims_pos : ∀ i (r : Fin (d + m)), 0 < (A i).dims r := fun i r => by
    obtain ⟨idx, _⟩ := hA i; exact Fin.pos (idx r)
  let L : Fin s → ℝ := fun i => D * ∑ r : Fin (d + m), Real.log ((A i).dims r : ℝ)
  have hL_eq : ∀ i, L i = D * Real.log ((∏ r : Fin (d + m), (A i).dims r : ℕ) : ℝ) := fun i => by
    dsimp only [L]; rw [Nat.cast_prod, Real.log_prod fun r _ => ne_of_gt (Nat.cast_pos.mpr (hdims_pos i r))]
  have hL_nn : ∀ i, 0 ≤ L i := fun i => mul_nonneg (le_of_lt hD)
    (Finset.sum_nonneg fun r _ => Real.log_nonneg (by exact_mod_cast hdims_pos i r))
  let Ltot : ℝ := ∑ i : Fin s, L i
  let bNat : (Fin s → ℕ) → ℝ := fun v => P.betaVal (CoordObj.kronProd B v)
  have h0_eq : ∀ Z : CoordObj K (d + m), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
    dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
    have hd0 : (fun r => Z.dims r ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
    cases hd0; rfl
  have hbNat_0 : bNat 0 = 0 := by
    have h1 : CoordObj.OIso V.O (CoordObj.kronProd B 0) CoordObj.one := by
      have h := oIso_kronProd_mul (V := V) B 0 0
      have h00 : (fun i : Fin s => 0 * (0 : Fin s → ℕ) i) = (0 : Fin s → ℕ) := funext fun _ => rfl
      rw [h00, h0_eq] at h; exact h
    dsimp only [bNat]
    rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
      ⟨fun _ => 0, one_ne_zero⟩ h1]
    have hbd := P.betaVal_bounds hD hd (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
    have hν0 : V.νMin (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩ = 0 := by
      obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
      change V.ν (1 : K) = _ at hidx₀; rw [V.ν_one] at hidx₀; exact (WithTop.coe_injective hidx₀).symm
    rw [hν0] at hbd; simp at hbd; linarith
  have hbNat_hom : ∀ k v, bNat (fun i => k * v i) = (k : ℝ) * bNat v := fun k v => by
    dsimp only [bNat]
    rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
      (kronPow_neZero (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _) k)
      (oIso_kronProd_mul (V := V) B k v),
      P.betaVal_kronPow hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _) k]
  have hbNat_sup : ∀ v w, bNat v + bNat w ≤ bNat (fun i => v i + w i) := fun v w => by
    dsimp only [bNat]
    rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
      (kron_neZero (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
        (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _))
      (oIso_kronProd_add (V := V) B v w)]
    exact P.betaVal_kron_ge hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
      (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
  have hbNat_mono_lip : ∀ v w : Fin s → ℕ, (∀ i, v i ≤ w i) →
      bNat v ≤ bNat w ∧ bNat w ≤ bNat v + ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i := by
    intro v w hvw
    have hw_eq : w = fun i => v i + (w i - v i) := funext fun i => (Nat.add_sub_of_le (hvw i)).symm
    have hsplit : CoordObj.OIso V.O (CoordObj.kronProd B w)
        (CoordObj.kron (CoordObj.kronProd B v) (CoordObj.kronProd B (fun i => w i - v i))) := by
      conv_lhs => rw [hw_eq]
      exact oIso_kronProd_add (V := V) B v (fun i => w i - v i)
    have h1_le_diff : CoordObj.ORestrict V.O CoordObj.one (CoordObj.kronProd B (fun i => w i - v i)) := by
      have h1_all : ∀ i, CoordObj.ORestrict V.O CoordObj.one (CoordObj.kronPow (B i) (w i - v i)) := fun i => by
        have hk : ∀ k : ℕ, CoordObj.ORestrict V.O CoordObj.one (CoordObj.kronPow (B i) k) := fun k => by
          induction k with
          | zero => rw [h0_eq]; exact CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _
          | succ k ih =>
            exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
              (fun _ ha _ hb => V.mul_mem_O ha hb)
              (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _).2
              (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih (h1_le_B i))
        exact hk (w i - v i)
      have h1fold : CoordObj.OIso V.O (CoordObj.one : CoordObj K (d + m))
          (CoordObj.kronFold s (fun _ => (CoordObj.one : CoordObj K (d + m)))) := by
        have h := oIso_kronProd_mul (V := V) B 0 0
        have heq : CoordObj.kronProd B (fun i => 0 * (0 : Fin s → ℕ) i) =
            CoordObj.kronFold s (fun _ => (CoordObj.one : CoordObj K (d + m))) := by
          dsimp only [CoordObj.kronProd]; exact congrArg (CoordObj.kronFold s) (funext fun i => by rw [zero_mul, h0_eq])
        rw [heq, h0_eq] at h; exact oIso_symm (V := V) h
      exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) h1fold.1 (oRestrict_kronFold (V := V) h1_all)
    constructor
    · have hR : CoordObj.ORestrict V.O (CoordObj.kronProd B v) (CoordObj.kronProd B w) :=
        CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb)
          (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _).2
          (CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb)
            (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _) h1_le_diff)
            hsplit.2)
      exact P.betaVal_mono hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
        (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _) hR
    · let q_i : Fin s → ℕ := fun i => ∏ r : Fin (d + m), (A i).dims r
      have hq_pos : ∀ i, 0 < q_i i := fun i => Finset.prod_pos fun r _ => hdims_pos i r
      let Q : ℕ := ∏ i : Fin s, (q_i i) ^ (w i - v i)
      have hQ_pos : 0 < Q := Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
      have hdiff_le_Q : CoordObj.ORestrict V.O (CoordObj.kronProd B (fun i => w i - v i)) (CoordObj.diag Q) := by
        have hstep : ∀ i : Fin s, CoordObj.ORestrict V.O (CoordObj.kronPow (B i) (w i - v i))
            (CoordObj.diag ((q_i i) ^ (w i - v i))) := fun i => by
          have hk : ∀ k : ℕ, CoordObj.ORestrict V.O (CoordObj.kronPow (B i) k) (CoordObj.diag ((q_i i) ^ k)) := fun k => by
            induction k with
            | zero =>
              rw [h0_eq, pow_zero]
              have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
                dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx; simp [CoordObj.diagCoord, Fin.eq_zero]
              rw [hd1]; exact CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _
            | succ k ih =>
              rw [pow_succ]
              exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
                (fun _ ha _ hb => V.mul_mem_O ha hb)
                (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) ih (hB_le_diag i))
                (CoordObj.oIso_diag_mul V.zero_mem_O V.one_mem_O _ _).2
          exact hk (w i - v i)
        have hfold_diag : ∀ {t : ℕ} (f : Fin t → ℕ),
            CoordObj.OIso V.O (CoordObj.kronFold t (fun i => CoordObj.diag (d := d + m) (f i)))
              (CoordObj.diag (d := d + m) (∏ i : Fin t, f i)) := by
          intro t f; induction t with
          | zero =>
            rw [CoordObj.kronFold, Fin.foldl_zero, Fin.prod_univ_zero]
            have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
              dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx; simp [CoordObj.diagCoord, Fin.eq_zero]
            rw [hd1]; exact oIso_refl (V := V) _
          | succ t iht =>
            rw [CoordObj.kronFold, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
            exact oIso_trans (V := V)
              (oIso_kron (V := V) (iht fun i => f i.castSucc) (oIso_refl (V := V) _))
              (oIso_symm (V := V) (CoordObj.oIso_diag_mul V.zero_mem_O V.one_mem_O _ _))
        exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb) (oRestrict_kronFold (V := V) hstep) (hfold_diag _).1
      have hR : CoordObj.ORestrict V.O (CoordObj.kronProd B w)
          (CoordObj.kron (CoordObj.diag Q) (CoordObj.kronProd B v)) :=
        CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
          (fun _ ha _ hb => V.mul_mem_O ha hb) hsplit.1
          (CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
            (fun _ ha _ hb => V.mul_mem_O ha hb)
            (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
              (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _) hdiff_le_Q)
            (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O _ _).1)
      have hle := P.betaVal_mono hD hd (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)
        (kron_neZero (diag_neZero hQ_pos) (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)) hR
      rw [P.betaVal_diag_kron hD hd hQ_pos (kronFold_neZero fun i => kronPow_neZero (hB_ne i) _)] at hle
      have hlogQ : D * Real.log (Q : ℝ) = ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i := by
        have hQr : (Q : ℝ) = ∏ i : Fin s, ((q_i i : ℝ) ^ (w i - v i)) := by simp [Q]
        rw [hQr, Real.log_prod fun i _ => ne_of_gt (pow_pos (Nat.cast_pos.mpr (hq_pos i)) _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_pow, hL_eq i]; ring
      linarith
  let i0 : Fin s := ⟨0, hs⟩
  let w₀ : Fin s → ℕ := fun i => if i = i0 then 2 * M else 2
  have hw₀_ge2 : ∀ i, 2 ≤ w₀ i := fun i => by dsimp only [w₀]; split_ifs <;> omega
  obtain ⟨uB, huB_eq, huB_le⟩ := exists_supergradient_discrete bNat L hL_nn hbNat_0 hbNat_hom hbNat_sup hbNat_mono_lip
    w₀ (fun i => by have := hw₀_ge2 i; omega)
  let u : Fin s → ℝ := fun i => uB i - (V.νMin (hA i) : ℝ)
  have hsingle_sum : ∀ (i : Fin s) (k : ℕ),
      (∑ ℓ : Fin s, uB ℓ * ((if ℓ = i then k else 0 : ℕ) : ℝ)) = (k : ℝ) * uB i := fun i k => by
    rw [Finset.sum_eq_single i]; · simp [mul_comm]
    · intro ℓ _ hℓ; simp [hℓ]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsum_add : ∀ (v₁ v₂ : Fin s → ℕ),
      (∑ ℓ : Fin s, uB ℓ * ((v₁ ℓ + v₂ ℓ : ℕ) : ℝ)) =
        (∑ ℓ : Fin s, uB ℓ * (v₁ ℓ : ℝ)) + (∑ ℓ : Fin s, uB ℓ * (v₂ ℓ : ℝ)) := fun v₁ v₂ => by
    simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have hbeta_A_eq : ∀ i, P.betaVal (A i) = P.betaVal (B i) - (V.νMin (hA i) : ℝ) := fun i => by
    conv_lhs => rw [hA_eq_smul i]
    exact P.betaVal_smul hD hd (ha_ν i) (hB_ne i)
  have huB_ge_beta : ∀ i, P.betaVal (B i) ≤ uB i := fun i => by
    have h := huB_le (fun ℓ => if ℓ = i then 1 else 0)
    dsimp only [bNat] at h
    rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
      (hB_ne i) (oIso_trans (V := V) (oIso_kronProd_single (V := V) B i 1) (oIso_kronPow_one (V := V) (B i))),
      hsingle_sum i 1, Nat.cast_one, one_mul] at h
    exact h
  -- (1) Bounds on `u`
  have huB_bounds : ∀ i, 0 ≤ uB i ∧ uB i ≤ L i := fun i => by
    have h0le : 0 ≤ P.betaVal (B i) := by
      have h1 := P.betaVal_mono hD hd ⟨fun _ => 0, one_ne_zero⟩ (hB_ne i) (h1_le_B i)
      have hbd := P.betaVal_bounds hD hd (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
      have hν0 : V.νMin (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩ = 0 := by
        obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
        change V.ν (1 : K) = _ at hidx₀; rw [V.ν_one] at hidx₀; exact (WithTop.coe_injective hidx₀).symm
      rw [hν0] at hbd; simp at hbd; linarith
    refine ⟨le_trans h0le (huB_ge_beta i), ?_⟩
    let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
    have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
    have hlip_i := (hbNat_mono_lip c w₀ (fun ℓ => by rw [hcw ℓ]; omega)).2
    have hsum_L : ∑ ℓ : Fin s, ((w₀ ℓ - c ℓ : ℕ) : ℝ) * L ℓ = L i := by
      rw [Finset.sum_eq_single i]
      · have hdi : w₀ i - c i = 1 := by rw [hcw i]; simp
        simp [hdi]
      · intro ℓ _ hℓ; have hdl : w₀ ℓ - c ℓ = 0 := by rw [hcw ℓ]; simp [hℓ]
        simp [hdl]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum_w : ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB i := by
      have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
      rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
      have h2 : ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) = ∑ ℓ : Fin s, uB ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
      linarith
    linarith [huB_le c]
  have hu_bounds : ∀ i, -(V.νMin (hA i) : ℝ) ≤ u i ∧
      u i ≤ -(V.νMin (hA i) : ℝ) + D * ∑ r : Fin (d + m), Real.log ((A i).dims r : ℝ) := fun i =>
    ⟨by dsimp only [u]; linarith [(huB_bounds i).1], by dsimp only [u]; linarith [(huB_bounds i).2]⟩
  -- (2) Target bound at `i0`
  have hu_target : P.betaVal (A i0) ≤ u i0 ∧ u i0 ≤ P.betaVal (A i0) + Ltot / (M : ℝ) := by
    rw [hbeta_A_eq i0]; dsimp only [u]
    refine ⟨by linarith [huB_ge_beta i0], ?_⟩
    let e0 : Fin s → ℕ := fun ℓ => if ℓ = i0 then 2 * M else 0
    have hlip0 := (hbNat_mono_lip e0 w₀ (fun ℓ => by dsimp only [e0, w₀]; split_ifs <;> omega)).2
    have hbe0 : bNat e0 = ((2 * M : ℕ) : ℝ) * P.betaVal (B i0) := by
      dsimp only [bNat, e0]
      rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
        (kronPow_neZero (hB_ne i0) _) (oIso_kronProd_single (V := V) B i0 (2 * M)),
        P.betaVal_kronPow hD hd (hB_ne i0) (2 * M)]
    have hsum_diff : ∑ ℓ : Fin s, ((w₀ ℓ - e0 ℓ : ℕ) : ℝ) * L ℓ ≤ 2 * Ltot := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ => ?_
      have hd0 : w₀ ℓ - e0 ℓ = if ℓ = i0 then 0 else 2 := by dsimp only [e0, w₀]; split_ifs <;> omega
      rw [hd0]
      split_ifs
      · simp [hL_nn ℓ]
      · simp
    have h2M_u0 : ((2 * M : ℕ) : ℝ) * uB i0 ≤ ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) := by
      rw [show ((2 * M : ℕ) : ℝ) * uB i0 = uB i0 * (w₀ i0 : ℝ) by simp [w₀, mul_comm]]
      exact Finset.single_le_sum (fun ℓ _ => mul_nonneg (huB_bounds ℓ).1 (Nat.cast_nonneg _)) (Finset.mem_univ i0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have h2M_ineq : 2 * (M : ℝ) * uB i0 ≤ 2 * (M : ℝ) * P.betaVal (B i0) + 2 * Ltot := by
      have h1 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; rfl
      rw [h1] at h2M_u0 hbe0; linarith
    have hdiv := div_le_div_of_nonneg_right h2M_ineq (le_of_lt (show (0 : ℝ) < 2 * (M : ℝ) by positivity))
    have e1 : 2 * (M : ℝ) * uB i0 / (2 * (M : ℝ)) = uB i0 := by field_simp [ne_of_gt hM_pos]
    have e2 : (2 * (M : ℝ) * P.betaVal (B i0) + 2 * Ltot) / (2 * (M : ℝ)) = P.betaVal (B i0) + Ltot / (M : ℝ) := by
      field_simp [ne_of_gt hM_pos]
    linarith
  -- Helper: split `kronProd B w₀ ≅_O kronProd B c ⊗ B i`
  have hsplit_one : ∀ i : Fin s,
      let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      CoordObj.OIso V.O (CoordObj.kronProd B w₀) (CoordObj.kron (CoordObj.kronProd B c) (B i)) ∧
      ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB i := fun i => by
    let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
    have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
    constructor
    · have hw_eq : w₀ = fun ℓ => c ℓ + (if ℓ = i then 1 else 0) := funext hcw
      conv_lhs => rw [hw_eq]
      exact oIso_trans (V := V) (oIso_kronProd_add (V := V) B c (fun ℓ => if ℓ = i then 1 else 0))
        (oIso_kron (V := V) (oIso_refl (V := V) _)
          (oIso_trans (V := V) (oIso_kronProd_single (V := V) B i 1) (oIso_kronPow_one (V := V) (B i))))
    · have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
      rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
      have h2 : ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) = ∑ ℓ : Fin s, uB ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
      linarith
  -- (3) Monotonicity: `A i ≤_O A j → u i ≤ u j`
  have hu_mono : ∀ i j, CoordObj.ORestrict V.O (A i) (A j) → u i ≤ u j := fun i j hij => by
    let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
    let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = j then 1 else 0)
    have ⟨hIso_w, hsum_w⟩ := hsplit_one i
    have hIso_w' : CoordObj.OIso V.O (CoordObj.kronProd B w') (CoordObj.kron (CoordObj.kronProd B c) (B j)) :=
      oIso_trans (V := V) (oIso_kronProd_add (V := V) B c (fun ℓ => if ℓ = j then 1 else 0))
        (oIso_kron (V := V) (oIso_refl (V := V) _)
          (oIso_trans (V := V) (oIso_kronProd_single (V := V) B j 1) (oIso_kronPow_one (V := V) (B j))))
    have hB_R : CoordObj.ORestrict V.O (B i) (CoordObj.smul ((a i)⁻¹ * a j) (B j)) := by
      have heq : CoordObj.smul ((a i)⁻¹ * a j) (B j) = CoordObj.smul (a i)⁻¹ (A j) := by
        dsimp only [B, CoordObj.smul]; congr 1; funext idx
        rw [← mul_assoc, mul_assoc (a i)⁻¹, mul_inv_cancel₀ (ha_ne j), mul_one]
      rw [heq]; exact oRestrict_smul (V := V) hij
    have hν_ratio : V.ν ((a i)⁻¹ * a j) = ↑(V.νMin (hA j) - V.νMin (hA i)) := by
      rw [V.ν_mul, vfield_ν_inv V (ha_ν i), ha_ν j, ← WithTop.coe_add]; congr 1; ring
    have hb_le : bNat w₀ ≤ bNat w' - ((V.νMin (hA j) - V.νMin (hA i) : ℚ) : ℝ) := by
      dsimp only [bNat]
      rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
        (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne i)) hIso_w,
        P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
        (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne j)) hIso_w']
      have hR : CoordObj.ORestrict V.O (CoordObj.kron (CoordObj.kronProd B c) (B i))
          (CoordObj.smul ((a i)⁻¹ * a j) (CoordObj.kron (CoordObj.kronProd B c) (B j))) := by
        rw [← kron_smul_right]
        exact CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
          (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O (CoordObj.kronProd B c)) hB_R
      have hm := P.betaVal_mono hD hd
        (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne i))
        (smul_neZero (mul_ne_zero (inv_ne_zero (ha_ne i)) (ha_ne j))
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne j))) hR
      rwa [P.betaVal_smul hD hd hν_ratio (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne j))] at hm
    have hsum_w' : ∑ ℓ : Fin s, uB ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB j := by
      have := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
      rw [hsingle_sum j 1, Nat.cast_one, one_mul] at this; exact this
    push_cast at hb_le
    dsimp only [u]; linarith [huB_le w']
  -- (4) Kronecker additivity
  have hu_kron : ∀ i j k, A i = CoordObj.kron (A j) (A k) → u i = u j + u k := fun i j k hijk => by
    have hν_ratio : V.ν ((a i)⁻¹ * (a j * a k)) = ↑(V.νMin (hA j) + V.νMin (hA k) - V.νMin (hA i)) := by
      rw [V.ν_mul, V.ν_mul, vfield_ν_inv V (ha_ν i), ha_ν j, ha_ν k, ← WithTop.coe_add, ← WithTop.coe_add]
      congr 1; ring
    have hBi_eq : B i = CoordObj.smul ((a i)⁻¹ * (a j * a k)) (CoordObj.kron (B j) (B k)) := by
      change CoordObj.smul (a i)⁻¹ (A i) = _
      rw [hijk, hA_eq_smul j, hA_eq_smul k, kron_smul_left, kron_smul_right]
      dsimp only [CoordObj.smul]; congr 1; funext idx; ring
    have hν_inv : V.ν (((a i)⁻¹ * (a j * a k))⁻¹) = ↑(V.νMin (hA i) - V.νMin (hA j) - V.νMin (hA k)) := by
      rw [vfield_ν_inv V hν_ratio]; congr 1; ring
    apply le_antisymm
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0)
      have ⟨hIso_w, hsum_w⟩ := hsplit_one i
      have hIso_w' : CoordObj.OIso V.O (CoordObj.kronProd B w')
          (CoordObj.kron (CoordObj.kronProd B c) (CoordObj.kron (B j) (B k))) :=
        oIso_trans (V := V) (oIso_kronProd_add (V := V) B (fun ℓ => c ℓ + if ℓ = j then 1 else 0) (fun ℓ => if ℓ = k then 1 else 0))
          (oIso_trans (V := V)
            (oIso_kron (V := V) (oIso_trans (V := V) (oIso_kronProd_add (V := V) B c (fun ℓ => if ℓ = j then 1 else 0))
              (oIso_kron (V := V) (oIso_refl (V := V) _) (oIso_trans (V := V) (oIso_kronProd_single (V := V) B j 1) (oIso_kronPow_one (V := V) (B j)))))
              (oIso_trans (V := V) (oIso_kronProd_single (V := V) B k 1) (oIso_kronPow_one (V := V) (B k))))
            (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ _))
      have hb_eq : bNat w₀ = bNat w' - ((V.νMin (hA j) + V.νMin (hA k) - V.νMin (hA i) : ℚ) : ℝ) := by
        dsimp only [bNat]
        rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne i)) hIso_w,
          hBi_eq, kron_smul_right,
          P.betaVal_smul hD hd hν_ratio (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (kron_neZero (hB_ne j) (hB_ne k))),
          ← P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
            (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (kron_neZero (hB_ne j) (hB_ne k))) hIso_w']
      have hsum_w' : ∑ ℓ : Fin s, uB ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB j + uB k := by
        have h1 := hsum_add (fun ℓ => c ℓ + if ℓ = j then 1 else 0) (fun ℓ => if ℓ = k then 1 else 0)
        have h2 := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
        rw [hsingle_sum k 1, Nat.cast_one, one_mul] at h1
        rw [hsingle_sum j 1, Nat.cast_one, one_mul] at h2; linarith
      push_cast at hb_eq; dsimp only [u]; linarith [huB_le w']
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - (if ℓ = j then 1 else 0) - (if ℓ = k then 1 else 0)
      have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0) := fun ℓ => by
        dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
      let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = i then 1 else 0)
      have hIso_w : CoordObj.OIso V.O (CoordObj.kronProd B w₀)
          (CoordObj.kron (CoordObj.kronProd B c) (CoordObj.kron (B j) (B k))) := by
        have hw_eq : w₀ = fun ℓ => c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0) := funext hcw
        conv_lhs => rw [hw_eq]
        exact oIso_trans (V := V) (oIso_kronProd_add (V := V) B (fun ℓ => c ℓ + if ℓ = j then 1 else 0) (fun ℓ => if ℓ = k then 1 else 0))
          (oIso_trans (V := V)
            (oIso_kron (V := V) (oIso_trans (V := V) (oIso_kronProd_add (V := V) B c (fun ℓ => if ℓ = j then 1 else 0))
              (oIso_kron (V := V) (oIso_refl (V := V) _) (oIso_trans (V := V) (oIso_kronProd_single (V := V) B j 1) (oIso_kronPow_one (V := V) (B j)))))
              (oIso_trans (V := V) (oIso_kronProd_single (V := V) B k 1) (oIso_kronPow_one (V := V) (B k))))
            (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ _))
      have hIso_w' : CoordObj.OIso V.O (CoordObj.kronProd B w') (CoordObj.kron (CoordObj.kronProd B c) (B i)) :=
        oIso_trans (V := V) (oIso_kronProd_add (V := V) B c (fun ℓ => if ℓ = i then 1 else 0))
          (oIso_kron (V := V) (oIso_refl (V := V) _)
            (oIso_trans (V := V) (oIso_kronProd_single (V := V) B i 1) (oIso_kronPow_one (V := V) (B i))))
      have hBjBk_eq : CoordObj.kron (B j) (B k) = CoordObj.smul (((a i)⁻¹ * (a j * a k))⁻¹) (B i) := by
        have hne : (a i)⁻¹ * (a j * a k) ≠ 0 := mul_ne_zero (inv_ne_zero (ha_ne i)) (mul_ne_zero (ha_ne j) (ha_ne k))
        rw [hBi_eq]; dsimp only [CoordObj.kron, CoordObj.smul]; congr 1; funext idx
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have hb_eq : bNat w₀ = bNat w' - ((V.νMin (hA i) - V.νMin (hA j) - V.νMin (hA k) : ℚ) : ℝ) := by
        dsimp only [bNat]
        rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (kron_neZero (hB_ne j) (hB_ne k))) hIso_w,
          hBjBk_eq, kron_smul_right,
          P.betaVal_smul hD hd hν_inv (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne i)),
          ← P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
            (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne i)) hIso_w']
      have hsum_w : ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB j + uB k := by
        have h1 := hsum_add (fun ℓ => c ℓ + if ℓ = j then 1 else 0) (fun ℓ => if ℓ = k then 1 else 0)
        have h2 := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
        rw [hsingle_sum k 1, Nat.cast_one, one_mul] at h1
        rw [hsingle_sum j 1, Nat.cast_one, one_mul] at h2
        have h3 : ∑ ℓ : Fin s, uB ℓ * (w₀ ℓ : ℝ) =
            ∑ ℓ : Fin s, uB ℓ * ((c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
        linarith
      have hsum_w' : ∑ ℓ : Fin s, uB ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ)) + uB i := by
        have := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
        rw [hsingle_sum i 1, Nat.cast_one, one_mul] at this; exact this
      push_cast at hb_eq; dsimp only [u]; linarith [huB_le w']
  -- (5) Valuation scaling `smul`
  have hu_smul : ∀ i j (c : K) (q : ℚ), V.ν c = ↑q → A i = CoordObj.smul c (A j) → u i = u j - (q : ℝ) := by
    intro i j c q hc hAi
    have hc_ne : c ≠ 0 := fun h0 => by rw [h0, V.ν_zero] at hc; exact WithTop.top_ne_coe hc
    have hν_min : V.νMin (hA i) = V.νMin (hA j) + q := by
      rw [vfield_νMin_congr V (hA i) (smul_neZero hc_ne (hA j)) hAi]
      exact vfield_νMin_smul V hc hc_ne (hA j)
    let u₀ : K := (a i)⁻¹ * c * a j
    have hu₀_ne : u₀ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (ha_ne i)) hc_ne) (ha_ne j)
    have hνu₀ : V.ν u₀ = 0 := by
      dsimp only [u₀]
      rw [V.ν_mul, V.ν_mul, vfield_ν_inv V (ha_ν i), hc, ha_ν j, hν_min, ← WithTop.coe_add, ← WithTop.coe_add]
      have h0 : -(V.νMin (hA j) + q) + q + V.νMin (hA j) = 0 := by ring
      rw [h0]; rfl
    have hνu₀_inv : V.ν u₀⁻¹ = 0 := by
      have h := vfield_ν_inv V (q := 0) hνu₀; simpa using h
    have hBi_eq : B i = CoordObj.smul u₀ (B j) := by
      change CoordObj.smul (a i)⁻¹ (A i) = _
      rw [hAi, hA_eq_smul j]; dsimp only [CoordObj.smul, u₀]; congr 1; funext idx; ring
    have hB_iso : CoordObj.OIso V.O (B i) (B j) := by
      rw [hBi_eq]; exact oIso_smul_unit (V := V) hd' (show (0 : WithTop ℚ) ≤ V.ν u₀ by rw [hνu₀])
        (show (0 : WithTop ℚ) ≤ V.ν u₀⁻¹ by rw [hνu₀_inv]) hu₀_ne (B j)
    have huB_le_ij : ∀ p q', CoordObj.ORestrict V.O (B p) (B q') → uB p ≤ uB q' := fun p q' hR => by
      let c' : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = p then 1 else 0
      let w' : Fin s → ℕ := fun ℓ => c' ℓ + (if ℓ = q' then 1 else 0)
      have ⟨hIso_w, hsum_w⟩ := hsplit_one p
      have hIso_w' : CoordObj.OIso V.O (CoordObj.kronProd B w') (CoordObj.kron (CoordObj.kronProd B c') (B q')) :=
        oIso_trans (V := V) (oIso_kronProd_add (V := V) B c' (fun ℓ => if ℓ = q' then 1 else 0))
          (oIso_kron (V := V) (oIso_refl (V := V) _)
            (oIso_trans (V := V) (oIso_kronProd_single (V := V) B q' 1) (oIso_kronPow_one (V := V) (B q'))))
      have hb_le : bNat w₀ ≤ bNat w' := by
        dsimp only [bNat]
        rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne p)) hIso_w,
          P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne q')) hIso_w']
        exact P.betaVal_mono hD hd
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne p))
          (kron_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) (hB_ne q'))
          (CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
            (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _) hR)
      have hsum_w' : ∑ ℓ : Fin s, uB ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c' ℓ : ℝ)) + uB q' := by
        have := hsum_add c' (fun ℓ => if ℓ = q' then 1 else 0); rw [hsingle_sum q' 1, Nat.cast_one, one_mul] at this; exact this
      linarith [huB_le w']
    have huB_eq_ij : uB i = uB j := le_antisymm (huB_le_ij i j hB_iso.1) (huB_le_ij j i hB_iso.2)
    dsimp only [u]; rw [huB_eq_ij, hν_min]; push_cast; ring
  -- (6) Diagonal value
  have hu_diag : ∀ i (q : ℕ), 0 < q → A i = CoordObj.diag q → u i = D * Real.log (q : ℝ) := by
    intro i q hq hAi
    have hν0 : V.νMin (hA i) = 0 := by
      rw [vfield_νMin_congr V (hA i) (diag_neZero hq) hAi]
      exact vfield_νMin_diag V hq
    have hνa_inv : V.ν (a i)⁻¹ = 0 := by
      have h := vfield_ν_inv V (ha_ν i); rw [hν0, neg_zero] at h; exact h
    have hBi_iso : CoordObj.OIso V.O (B i) (CoordObj.diag q) := by
      dsimp only [B]; rw [hAi]
      exact oIso_smul_unit (V := V) hd' (show (0 : WithTop ℚ) ≤ V.ν (a i)⁻¹ by rw [hνa_inv])
        (show (0 : WithTop ℚ) ≤ V.ν ((a i)⁻¹)⁻¹ by rw [inv_inv, ha_ν i, hν0]; exact le_rfl)
        (inv_ne_zero (ha_ne i)) (CoordObj.diag q)
    apply le_antisymm
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have ⟨hIso_w, hsum_w⟩ := hsplit_one i
      have hb_eq : bNat w₀ = D * Real.log (q : ℝ) + bNat c := by
        dsimp only [bNat]
        rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (diag_neZero hq) (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _))
          (oIso_trans (V := V) hIso_w
            (oIso_trans (V := V) (oIso_kron (V := V) (oIso_refl (V := V) _) hBi_iso)
              (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O _ _))),
          P.betaVal_diag_kron hD hd hq (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)]
      dsimp only [u]; rw [hν0]; push_cast; linarith [huB_le c]
    · have hlow := huB_ge_beta i
      rw [P.betaVal_congr_oIso hD hd (hB_ne i) (diag_neZero hq) hBi_iso] at hlow
      have hd1 := P.betaVal_diag_kron hD hd hq (Y := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
      rw [P.betaVal_congr_oIso hD hd (kron_neZero (diag_neZero hq) ⟨fun _ => 0, one_ne_zero⟩)
        (diag_neZero hq) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)] at hd1
      have h1_0 : P.betaVal (CoordObj.one : CoordObj K (d + m)) = 0 := by
        have h := P.betaVal_kronPow hD hd (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩ 0
        rw [h0_eq, Nat.cast_zero, zero_mul] at h; exact h
      rw [h1_0, add_zero] at hd1
      dsimp only [u]; rw [hν0]; push_cast; linarith
  -- (7) Extension agreement on `relabel (Fin.castAdd m) X`
  have hu_ext : ∀ i (X : CoordObj K d), X.NeZero → A i = CoordObj.relabel (Fin.castAdd m) X → u i = P.val X := by
    intro i X hX hAi
    apply le_antisymm
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have ⟨hIso_w, hsum_w⟩ := hsplit_one i
      have hν_inv : V.ν (a i)⁻¹ = ↑(-V.νMin (hA i)) := vfield_ν_inv V (ha_ν i)
      have hb_eq : bNat w₀ = P.val X + bNat c + (V.νMin (hA i) : ℝ) := by
        dsimp only [bNat]
        rw [P.betaVal_congr_oIso hD hd (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)
          (kron_neZero (hB_ne i) (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _))
          (oIso_trans (V := V) hIso_w (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O _ _))]
        change P.betaVal (CoordObj.kron (CoordObj.smul (a i)⁻¹ (A i)) (CoordObj.kronProd B c)) = _
        conv_lhs => rw [hAi]
        rw [kron_smul_left, P.betaVal_smul hD hd hν_inv
          (kron_neZero (CoordObj.relabel_neZero _ hX) (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)),
          P.betaVal_relabel_castAdd_kron hD hd hX (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)]
        push_cast; ring
      dsimp only [u]; linarith [huB_le c]
    · have hlow : P.betaVal (A i) ≤ u i := by
        rw [hbeta_A_eq i]; dsimp only [u]; linarith [huB_ge_beta i]
      rw [hAi] at hlow
      have hrel := P.betaVal_relabel_castAdd_kron hD hd hX (Y := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩
      rw [P.betaVal_congr_oIso hD hd (kron_neZero (CoordObj.relabel_neZero _ hX) ⟨fun _ => 0, one_ne_zero⟩)
        (CoordObj.relabel_neZero _ hX) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)] at hrel
      have h1_0 : P.betaVal (CoordObj.one : CoordObj K (d + m)) = 0 := by
        have h := P.betaVal_kronPow hD hd (X := (CoordObj.one : CoordObj K (d + m))) ⟨fun _ => 0, one_ne_zero⟩ 0
        rw [h0_eq, Nat.cast_zero, zero_mul] at h; exact h
      rw [h1_0, add_zero] at hrel
      linarith
  -- (8) Direct-sum additivity
  have hu_add : ∀ i j k, A i = CoordObj.add (A j) (A k) →
      Real.exp (u i / D) = Real.exp (u j / D) + Real.exp (u k / D) := by
    intro i j k hijk
    apply le_antisymm
    · -- Upper bound via `exp_val_close_kronPow_bigAddSucc_kron`
      let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have ⟨hIso_w, hsum_w⟩ := hsplit_one i
      have hsum_c : ∑ ℓ : Fin s, uB ℓ * (c ℓ : ℝ) = bNat w₀ - uB i := by linarith
      have hb_ub : bNat w₀ ≤ (bNat w₀ - u i) + D * Real.log (Real.exp (u j / D) + Real.exp (u k / D)) := by
        dsimp only [bNat]
        refine csSup_le (P.betaVal_set_nonempty (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)) ?_
        rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        let Zc := CoordObj.kronPow (CoordObj.kronProd B c) n
        have hZc_ne : Zc.NeZero := kronPow_neZero (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) n
        let pairA : Fin 2 → CoordObj K (d + m) := ![A j, A k]
        have hpair_add : CoordObj.bigAddSucc pairA = CoordObj.add (A j) (A k) := rfl
        have hPowIso : CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.kronProd B w₀) n)
            (CoordObj.smul ((a i)⁻¹ ^ n) (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) Zc)) := by
          have h1 := oIso_trans (V := V)
            ⟨oRestrict_kronPow (V := V) hIso_w.1 n, oRestrict_kronPow (V := V) hIso_w.2 n⟩
            (oIso_kronPow_kron (V := V) (CoordObj.kronProd B c) (B i) n)
          have h2 := oIso_trans (V := V) h1 (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Zc _)
          have hBi_pow : CoordObj.kronPow (B i) n =
              CoordObj.smul ((a i)⁻¹ ^ n) (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) := by
            rw [hpair_add, ← hijk]; exact kronPow_smul (a i)⁻¹ (A i) n
          rw [hBi_pow, kron_smul_left] at h2
          exact h2
        obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
          (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) hPowIso.1 ξ hξO
        have hcl'_ne := neZero_of_oRestrict (V := V) hcl_ne hcl_R
        have hclose_smul : CoordObj.close
            (CoordObj.smul ((a i)⁻¹ ^ n) (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) Zc)) ξ' =
            CoordObj.smul ((a i)⁻¹ ^ n)
              (CoordObj.close (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) Zc) ξ') := by
          dsimp only [CoordObj.close, CoordObj.closeCoord, CoordObj.smul]
          congr 1; funext idx_d; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun idx_m _ => by ring
        rw [hclose_smul] at hcl'_ne hcl_R
        have hcl_un_ne : (CoordObj.close (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) Zc) ξ').NeZero := by
          obtain ⟨idx, hidx⟩ := hcl'_ne; exact ⟨idx, right_ne_zero_of_mul hidx⟩
        have hν_ai : V.ν ((a i)⁻¹ ^ n) = ↑(-((n : ℚ) * V.νMin (hA i))) := by
          rw [vfield_ν_pow V (vfield_ν_inv V (ha_ν i)) n]; congr 1; ring
        have hval_le : P.val (CoordObj.close (CoordObj.kronPow (CoordObj.kronProd B w₀) n) ξ) ≤
            P.val (CoordObj.close (CoordObj.kron (CoordObj.kronPow (CoordObj.bigAddSucc pairA) n) Zc) ξ') +
              (n : ℝ) * (V.νMin (hA i) : ℝ) := by
          have hm := P.mono hcl_ne hcl_R
          rw [P.smul_val _ _ hν_ai hcl_un_ne] at hm
          push_cast at hm; linarith
        have hpair_ne : ∀ t : Fin 2, (pairA t).NeZero := fun t =>
          Fin.cases (hA j) (fun t' => by have ht0 : t' = 0 := Fin.eq_zero t'; subst ht0; exact hA k) t
        have hexp := P.exp_val_close_kronPow_bigAddSucc_kron hD hd pairA hpair_ne n Zc hZc_ne ξ' hξ'O hcl_un_ne
        have hterm : ∀ α : Fin n → Fin 2,
            P.betaVal (CoordObj.kron (CoordObj.kronFold n (fun t => pairA (α t))) Zc) ≤
              (n : ℝ) * (bNat w₀ - uB i) + ∑ t : Fin n, if α t = 0 then u j else u k := fun α => by
          let cnt0 : ℕ := (Finset.univ.filter fun t : Fin n => α t = 0).card
          let cnt1 : ℕ := (Finset.univ.filter fun t : Fin n => α t ≠ 0).card
          let vα : Fin s → ℕ := fun ℓ => n * c ℓ + (if ℓ = j then cnt0 else 0) + (if ℓ = k then cnt1 else 0)
          have hfold_iso : ∀ {q : ℕ} (β : Fin q → Fin 2),
              CoordObj.OIso V.O (CoordObj.kronFold q (fun t => pairA (β t)))
                (CoordObj.smul ((a j) ^ (Finset.univ.filter fun t : Fin q => β t = 0).card *
                    (a k) ^ (Finset.univ.filter fun t : Fin q => β t ≠ 0).card)
                  (CoordObj.kron (CoordObj.kronPow (B j) (Finset.univ.filter fun t : Fin q => β t = 0).card)
                    (CoordObj.kronPow (B k) (Finset.univ.filter fun t : Fin q => β t ≠ 0).card))) := by
            intro q; induction q with
            | zero =>
              intro β
              have hc0 : (Finset.univ.filter fun t : Fin 0 => β t = 0).card = 0 := by simp
              have hc1 : (Finset.univ.filter fun t : Fin 0 => β t ≠ 0).card = 0 := by simp
              rw [CoordObj.kronFold, Fin.foldl_zero, hc0, hc1, pow_zero, pow_zero, mul_one, h0_eq, h0_eq]
              have h1 : CoordObj.smul (1 : K) (CoordObj.kron (CoordObj.one : CoordObj K (d + m)) CoordObj.one) =
                  CoordObj.kron CoordObj.one CoordObj.one := by
                dsimp only [CoordObj.smul]; congr 1; funext _; simp
              rw [h1]; exact oIso_symm (V := V) (CoordObj.oIso_kron_one_left V.zero_mem_O V.one_mem_O _)
            | succ q ihq =>
              intro β
              let β' : Fin q → Fin 2 := fun t => β t.castSucc
              let c0' := (Finset.univ.filter fun t : Fin q => β' t = 0).card
              let c1' := (Finset.univ.filter fun t : Fin q => β' t ≠ 0).card
              have hsplit_c : ∀ P : Fin 2 → Prop, [DecidablePred P] →
                  (Finset.univ.filter fun t : Fin (q + 1) => P (β t)).card =
                    (Finset.univ.filter fun t : Fin q => P (β' t)).card + if P (β (Fin.last q)) then 1 else 0 := by
                intro P _
                rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
              rw [CoordObj.kronFold, Fin.foldl_succ_last]
              have h0q := hsplit_c (fun x => x = 0)
              have h1q := hsplit_c (fun x => x ≠ 0)
              by_cases hlast : β (Fin.last q) = 0
              · have hc0 : (Finset.univ.filter fun t : Fin (q + 1) => β t = 0).card = c0' + 1 := by
                  simpa [hlast, c0', β'] using h0q
                have hc1 : (Finset.univ.filter fun t : Fin (q + 1) => β t ≠ 0).card = c1' := by
                  simpa [hlast, c1', β'] using h1q
                rw [hc0, hc1]
                have hpl : pairA (β (Fin.last q)) = CoordObj.smul (a j) (B j) := by
                  rw [hlast]; exact hA_eq_smul j
                rw [hpl]
                have h1 := oIso_kron (V := V) (ihq β') (oIso_refl (V := V) (CoordObj.smul (a j) (B j)))
                have hsm : CoordObj.kron (CoordObj.smul ((a j) ^ c0' * (a k) ^ c1')
                      (CoordObj.kron (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1')))
                      (CoordObj.smul (a j) (B j)) =
                    CoordObj.smul ((a j) ^ (c0' + 1) * (a k) ^ c1')
                      (CoordObj.kron (CoordObj.kron (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1')) (B j)) := by
                  rw [kron_smul_left, kron_smul_right]; dsimp only [CoordObj.smul]; congr 1; funext _; rw [pow_succ]; ring
                change CoordObj.OIso V.O _ (CoordObj.kron (CoordObj.smul ((a j) ^ c0' * (a k) ^ c1') _) _) at h1
                rw [hsm] at h1
                have hrearr : CoordObj.OIso V.O
                    (CoordObj.kron (CoordObj.kron (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1')) (B j))
                    (CoordObj.kron (CoordObj.kronPow (B j) (c0' + 1)) (CoordObj.kronPow (B k) c1')) :=
                  oIso_trans (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1') (B j))
                    (oIso_trans (V := V)
                      (oIso_kron (V := V) (oIso_refl (V := V) (CoordObj.kronPow (B j) c0'))
                        (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O (CoordObj.kronPow (B k) c1') (B j)))
                      (oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronPow (B j) c0') (B j) (CoordObj.kronPow (B k) c1'))))
                exact oIso_trans (V := V) h1 ⟨oRestrict_smul (V := V) hrearr.1, oRestrict_smul (V := V) hrearr.2⟩
              · have hlast1 : β (Fin.last q) = 1 := Fin.ext (by
                  have hlt := (β (Fin.last q)).2
                  have hne0 : (β (Fin.last q)).1 ≠ 0 := fun h0 => hlast (Fin.ext h0)
                  omega)
                have hc0 : (Finset.univ.filter fun t : Fin (q + 1) => β t = 0).card = c0' := by
                  simpa [hlast, c0', β'] using h0q
                have hc1 : (Finset.univ.filter fun t : Fin (q + 1) => β t ≠ 0).card = c1' + 1 := by
                  simpa [hlast, c1', β'] using h1q
                rw [hc0, hc1]
                have hpl : pairA (β (Fin.last q)) = CoordObj.smul (a k) (B k) := by
                  rw [hlast1]; exact hA_eq_smul k
                rw [hpl]
                have h1 := oIso_kron (V := V) (ihq β') (oIso_refl (V := V) (CoordObj.smul (a k) (B k)))
                have hsm : CoordObj.kron (CoordObj.smul ((a j) ^ c0' * (a k) ^ c1')
                      (CoordObj.kron (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1')))
                      (CoordObj.smul (a k) (B k)) =
                    CoordObj.smul ((a j) ^ c0' * (a k) ^ (c1' + 1))
                      (CoordObj.kron (CoordObj.kron (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1')) (B k)) := by
                  rw [kron_smul_left, kron_smul_right]; dsimp only [CoordObj.smul]; congr 1; funext _; rw [pow_succ]; ring
                change CoordObj.OIso V.O _ (CoordObj.kron (CoordObj.smul ((a j) ^ c0' * (a k) ^ c1') _) _) at h1
                rw [hsm] at h1
                have hrearr := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O
                  (CoordObj.kronPow (B j) c0') (CoordObj.kronPow (B k) c1') (B k)
                exact oIso_trans (V := V) h1 ⟨oRestrict_smul (V := V) hrearr.1, oRestrict_smul (V := V) hrearr.2⟩
          have hIso_vα : CoordObj.OIso V.O (CoordObj.kronProd B vα)
              (CoordObj.kron (CoordObj.kron (CoordObj.kronPow (B j) cnt0) (CoordObj.kronPow (B k) cnt1)) Zc) := by
            have h1 := oIso_kronProd_add (V := V) B (fun ℓ => n * c ℓ + if ℓ = j then cnt0 else 0) (fun ℓ => if ℓ = k then cnt1 else 0)
            have h2 := oIso_kron (V := V)
              (oIso_trans (V := V) (oIso_kronProd_add (V := V) B (fun ℓ => n * c ℓ) (fun ℓ => if ℓ = j then cnt0 else 0))
                (oIso_kron (V := V) (oIso_kronProd_mul (V := V) B n c) (oIso_kronProd_single (V := V) B j cnt0)))
              (oIso_kronProd_single (V := V) B k cnt1)
            have h3 := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O Zc (CoordObj.kronPow (B j) cnt0) (CoordObj.kronPow (B k) cnt1)
            exact oIso_trans (V := V) h1 (oIso_trans (V := V) h2
              (oIso_trans (V := V) h3 (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O Zc _)))
          have hν_ajk : V.ν ((a j) ^ cnt0 * (a k) ^ cnt1) =
              ↑((cnt0 : ℚ) * V.νMin (hA j) + (cnt1 : ℚ) * V.νMin (hA k)) := by
            rw [V.ν_mul, vfield_ν_pow V (ha_ν j) cnt0, vfield_ν_pow V (ha_ν k) cnt1, ← WithTop.coe_add]
          have hIso_all : CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronFold n (fun t => pairA (α t))) Zc)
              (CoordObj.smul ((a j) ^ cnt0 * (a k) ^ cnt1) (CoordObj.kronProd B vα)) := by
            have h1 := oIso_kron (V := V) (hfold_iso α) (oIso_refl (V := V) Zc)
            rw [kron_smul_left] at h1
            exact oIso_trans (V := V) h1 ⟨oRestrict_smul (V := V) hIso_vα.2, oRestrict_smul (V := V) hIso_vα.1⟩
          rw [P.betaVal_congr_oIso hD hd
            (kron_neZero (kronFold_neZero fun t => hpair_ne (α t)) hZc_ne)
            (smul_neZero (mul_ne_zero (pow_ne_zero _ (ha_ne j)) (pow_ne_zero _ (ha_ne k)))
              (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)) hIso_all,
            P.betaVal_smul hD hd hν_ajk (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)]
          have hsum_vα : ∑ ℓ : Fin s, uB ℓ * (vα ℓ : ℝ) =
              (n : ℝ) * (bNat w₀ - uB i) + (cnt0 : ℝ) * uB j + (cnt1 : ℝ) * uB k := by
            have h1 := hsum_add (fun ℓ => n * c ℓ + if ℓ = j then cnt0 else 0) (fun ℓ => if ℓ = k then cnt1 else 0)
            have h2 := hsum_add (fun ℓ => n * c ℓ) (fun ℓ => if ℓ = j then cnt0 else 0)
            have h3 : ∑ ℓ : Fin s, uB ℓ * ((n * c ℓ : ℕ) : ℝ) = (n : ℝ) * (bNat w₀ - uB i) := by
              rw [← hsum_c, Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_mul]; ring
            rw [hsingle_sum k cnt1] at h1; rw [hsingle_sum j cnt0] at h2; linarith
          have hsum_if : (∑ t : Fin n, if α t = 0 then u j else u k) = (cnt0 : ℝ) * u j + (cnt1 : ℝ) * u k := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          rw [hsum_if]; push_cast; dsimp only [u]; linarith [huB_le vα]
        have hsum_exp : (∑ α : Fin n → Fin 2,
              Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold n (fun t => pairA (α t))) Zc) / D)) ≤
            Real.exp ((n : ℝ) * (bNat w₀ - uB i) / D) * (Real.exp (u j / D) + Real.exp (u k / D)) ^ n := by
          calc _ ≤ ∑ α : Fin n → Fin 2,
                Real.exp (((n : ℝ) * (bNat w₀ - uB i) + ∑ t : Fin n, if α t = 0 then u j else u k) / D) :=
              Finset.sum_le_sum fun α _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hterm α) (le_of_lt hD))
            _ = Real.exp ((n : ℝ) * (bNat w₀ - uB i) / D) *
                ∑ α : Fin n → Fin 2, ∏ t : Fin n, Real.exp ((if α t = 0 then u j else u k) / D) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
              rw [add_div, Real.exp_add]
              congr 1
              rw [← Real.exp_sum]
              congr 1
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            _ = Real.exp ((n : ℝ) * (bNat w₀ - uB i) / D) *
                (Real.exp (u j / D) + Real.exp (u k / D)) ^ n := by
              congr 1
              have hpow : ∀ (q : ℕ) (f : Fin 2 → ℝ), (f 0 + f 1) ^ q = ∑ α : Fin q → Fin 2, ∏ t : Fin q, f (α t) := by
                intro q f; induction q with
                | zero => simp
                | succ q ihq =>
                  rw [pow_succ, ihq, Finset.sum_mul]
                  let e : (Fin q → Fin 2) × Fin 2 ≃ (Fin (q + 1) → Fin 2) :=
                    { toFun := fun p => Fin.snoc p.1 p.2
                      invFun := fun α => (Fin.init α, α (Fin.last q))
                      left_inv := fun ⟨g, x⟩ => Prod.ext (by simp) (by simp)
                      right_inv := fun α => Fin.snoc_init_self α }
                  rw [← Fintype.sum_equiv e (fun p => (∏ t : Fin q, f (p.1 t)) * f p.2)
                    (fun α => ∏ t : Fin (q + 1), f (α t))]
                  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ => ?_
                    rw [Fin.sum_univ_two, mul_add]
                  · intro ⟨g, x⟩; simp [e, Fin.prod_univ_castSucc]
              rw [← hpow n (fun x => Real.exp ((if x = 0 then u j else u k) / D))]
              simp
        have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hexp hsum_exp)
        rw [Real.log_exp, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos (by positivity) n)),
          Real.log_exp, Real.log_pow] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
        rw [mul_div_cancel₀ _ (ne_of_gt hD), mul_add, mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
        rw [div_le_iff₀ hn_pos]; dsimp only [u]; linarith
      have hui : u i ≤ D * Real.log (Real.exp (u j / D) + Real.exp (u k / D)) := by linarith
      simpa [Real.exp_log (show 0 < Real.exp (u j / D) + Real.exp (u k / D) by positivity)] using
        Real.exp_le_exp.mpr ((div_le_iff₀' hD).mpr hui)
    · -- Lower bound via `oRestrict_binomial_term` and `N → ∞`
      have hlog_le : Real.log (Real.exp (u j / D) + Real.exp (u k / D)) ≤ u i / D := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlog_ex : ∃ N : ℕ, 0 < N ∧ Real.log ((N : ℝ) + 1) / (N : ℝ) < ε := by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / ε) ^ 2 + 1)
          let N := max N₀ 1
          have hN1 : 1 ≤ N := le_max_right _ _
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have h1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
            have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1))
            rw [Real.log_sqrt (by positivity)] at this; linarith
          have h2 : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
            have h4 : (N : ℝ) + 1 ≤ 4 * (N : ℝ) := by
              have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
              linarith
            calc Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt h4
              _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (N : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hnum : Real.log ((N : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
          have hdiv : Real.log ((N : ℝ) + 1) / (N : ℝ) ≤ 4 / Real.sqrt (N : ℝ) := by
            rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
            calc Real.log ((N : ℝ) + 1) * Real.sqrt (N : ℝ) ≤ 4 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
              _ = 4 * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hN_pos)]
          have hlt : 4 / Real.sqrt (N : ℝ) < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
            have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
            have hsq : 4 / ε < Real.sqrt (N : ℝ) := by rw [Real.lt_sqrt (by positivity)]; linarith
            linarith [(div_lt_iff₀ hε).mp hsq]
          exact ⟨N, by omega, lt_of_le_of_lt hdiv hlt⟩
        obtain ⟨N, hN_gt, hN_eps⟩ := hlog_ex
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_gt
        have hterm_r : ∀ r ∈ Finset.range (N + 1),
            (N.choose r : ℝ) * (Real.exp (u j / D)) ^ r * (Real.exp (u k / D)) ^ (N - r) ≤
              (Real.exp (u i / D)) ^ N := by
          intro r hr
          have hr_le : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hch_pos : 0 < N.choose r := Nat.choose_pos hr_le
          let c_r : Fin s → ℕ := fun ℓ => N * w₀ ℓ - (if ℓ = j then r else 0) - (if ℓ = k then N - r else 0)
          have hcr_add : ∀ ℓ, N * w₀ ℓ = c_r ℓ + (if ℓ = j then r else 0) + (if ℓ = k then N - r else 0) := fun ℓ => by
            dsimp only [c_r]; have := hw₀_ge2 ℓ
            have h2N : 2 * N ≤ N * w₀ ℓ := by nlinarith
            split_ifs <;> omega
          let w'_r : Fin s → ℕ := fun ℓ => c_r ℓ + (if ℓ = i then N else 0)
          have hIso_Nw : CoordObj.OIso V.O (CoordObj.kronProd B (fun ℓ => N * w₀ ℓ))
              (CoordObj.kron (CoordObj.kronProd B c_r) (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r)))) := by
            have heq : (fun ℓ => N * w₀ ℓ) = fun ℓ => c_r ℓ + (if ℓ = j then r else 0) + (if ℓ = k then N - r else 0) := funext hcr_add
            rw [heq]
            exact oIso_trans (V := V) (oIso_kronProd_add (V := V) B (fun ℓ => c_r ℓ + if ℓ = j then r else 0) (fun ℓ => if ℓ = k then N - r else 0))
              (oIso_trans (V := V) (oIso_kron (V := V) (oIso_trans (V := V) (oIso_kronProd_add (V := V) B c_r (fun ℓ => if ℓ = j then r else 0))
                (oIso_kron (V := V) (oIso_refl (V := V) _) (oIso_kronProd_single (V := V) B j r))) (oIso_kronProd_single (V := V) B k (N - r)))
                (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O _ _ _))
          have hIso_w' : CoordObj.OIso V.O (CoordObj.kronProd B w'_r)
              (CoordObj.kron (CoordObj.kronProd B c_r) (CoordObj.kronPow (B i) N)) :=
            oIso_trans (V := V) (oIso_kronProd_add (V := V) B c_r (fun ℓ => if ℓ = i then N else 0))
              (oIso_kron (V := V) (oIso_refl (V := V) _) (oIso_kronProd_single (V := V) B i N))
          let sc : K := (a i)⁻¹ ^ N * ((a j) ^ r * (a k) ^ (N - r))
          have hsc_ne : sc ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero (ha_ne i)))
            (mul_ne_zero (pow_ne_zero _ (ha_ne j)) (pow_ne_zero _ (ha_ne k)))
          have hν_sc : V.ν sc = ↑((r : ℚ) * V.νMin (hA j) + ((N - r : ℕ) : ℚ) * V.νMin (hA k) - (N : ℚ) * V.νMin (hA i)) := by
            dsimp only [sc]
            rw [V.ν_mul, V.ν_mul, vfield_ν_pow V (vfield_ν_inv V (ha_ν i)) N,
              vfield_ν_pow V (ha_ν j) r, vfield_ν_pow V (ha_ν k) (N - r),
              ← WithTop.coe_add, ← WithTop.coe_add]
            congr 1; ring
          have hR_bin : CoordObj.ORestrict V.O
              (CoordObj.smul sc (CoordObj.kron (CoordObj.diag (N.choose r))
                (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r)))))
              (CoordObj.kronPow (B i) N) := by
            have h := oRestrict_smul (V := V) (a := (a i)⁻¹ ^ N)
              (oRestrict_binomial_term (V := V) hd' (A j) (A k) N r hr_le)
            have hL : CoordObj.smul ((a i)⁻¹ ^ N) (CoordObj.kron (CoordObj.diag (N.choose r))
                (CoordObj.kron (CoordObj.kronPow (A j) r) (CoordObj.kronPow (A k) (N - r)))) =
                CoordObj.smul sc (CoordObj.kron (CoordObj.diag (N.choose r))
                  (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r)))) := by
              rw [hA_eq_smul j, kronPow_smul (a j) (B j) r, hA_eq_smul k, kronPow_smul (a k) (B k) (N - r)]
              simp only [kron_smul_left, kron_smul_right]
              dsimp only [CoordObj.smul, sc]; congr 1; funext _; ring
            have hR_eq : CoordObj.smul ((a i)⁻¹ ^ N) (CoordObj.kronPow (CoordObj.add (A j) (A k)) N) =
                CoordObj.kronPow (B i) N := by
              rw [← hijk, ← kronPow_smul (a i)⁻¹ (A i) N]
            rwa [hL, hR_eq] at h
          have hR_all : CoordObj.ORestrict V.O
              (CoordObj.smul sc (CoordObj.kron (CoordObj.diag (N.choose r)) (CoordObj.kronProd B (fun ℓ => N * w₀ ℓ))))
              (CoordObj.kronProd B w'_r) := by
            have h1 := oIso_kron (V := V) (oIso_refl (V := V) (CoordObj.diag (N.choose r))) hIso_Nw
            have h2 := oIso_symm (V := V) (CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.diag (N.choose r)) (CoordObj.kronProd B c_r)
              (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r))))
            have h3 := oIso_kron (V := V) (CoordObj.oIso_kron_comm V.zero_mem_O V.one_mem_O (CoordObj.diag (N.choose r)) (CoordObj.kronProd B c_r))
              (oIso_refl (V := V) (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r))))
            have h4 := CoordObj.oIso_kron_assoc V.zero_mem_O V.one_mem_O (CoordObj.kronProd B c_r) (CoordObj.diag (N.choose r))
              (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r)))
            have hre := oIso_trans (V := V) h1 (oIso_trans (V := V) h2 (oIso_trans (V := V) h3 h4))
            have h5 : CoordObj.ORestrict V.O
                (CoordObj.smul sc (CoordObj.kron (CoordObj.kronProd B c_r)
                  (CoordObj.kron (CoordObj.diag (N.choose r))
                    (CoordObj.kron (CoordObj.kronPow (B j) r) (CoordObj.kronPow (B k) (N - r))))))
                (CoordObj.kron (CoordObj.kronProd B c_r) (CoordObj.kronPow (B i) N)) := by
              rw [← kron_smul_right]
              exact CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb)
                (CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O _) hR_bin
            exact CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
              (fun _ ha _ hb => V.mul_mem_O ha hb) (oRestrict_smul (V := V) hre.1)
              (CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
                (fun _ ha _ hb => V.mul_mem_O ha hb) h5 hIso_w'.2)
          have hb_le := P.betaVal_mono hD hd
            (smul_neZero hsc_ne (kron_neZero (diag_neZero hch_pos) (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)))
            (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _) hR_all
          rw [P.betaVal_smul hD hd hν_sc (kron_neZero (diag_neZero hch_pos) (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)),
            P.betaVal_diag_kron hD hd hch_pos (kronFold_neZero fun ℓ => kronPow_neZero (hB_ne ℓ) _)] at hb_le
          have hb_Nw : bNat (fun ℓ => N * w₀ ℓ) = (N : ℝ) * bNat w₀ := hbNat_hom N w₀
          have hsum_Nw : ∑ ℓ : Fin s, uB ℓ * ((N * w₀ ℓ : ℕ) : ℝ) = (N : ℝ) * bNat w₀ := by
            rw [huB_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_mul]; ring
          have hsum_cr : (∑ ℓ : Fin s, uB ℓ * (c_r ℓ : ℝ)) + (r : ℝ) * uB j + ((N - r : ℕ) : ℝ) * uB k =
              (N : ℝ) * bNat w₀ := by
            have h1 := hsum_add (fun ℓ => c_r ℓ + if ℓ = j then r else 0) (fun ℓ => if ℓ = k then N - r else 0)
            have h2 := hsum_add c_r (fun ℓ => if ℓ = j then r else 0)
            rw [hsingle_sum k (N - r)] at h1; rw [hsingle_sum j r] at h2
            have h3 : ∑ ℓ : Fin s, uB ℓ * ((N * w₀ ℓ : ℕ) : ℝ) =
                ∑ ℓ : Fin s, uB ℓ * ((c_r ℓ + (if ℓ = j then r else 0) + (if ℓ = k then N - r else 0) : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun ℓ _ => by rw [hcr_add ℓ]
            linarith
          have hsum_w' : ∑ ℓ : Fin s, uB ℓ * (w'_r ℓ : ℝ) = (∑ ℓ : Fin s, uB ℓ * (c_r ℓ : ℝ)) + (N : ℝ) * uB i := by
            have := hsum_add c_r (fun ℓ => if ℓ = i then N else 0); rw [hsingle_sum i N] at this; exact this
          change _ ≤ bNat w'_r at hb_le
          push_cast at hb_le
          have hlin : D * Real.log (N.choose r : ℝ) + (r : ℝ) * u j + ((N - r : ℕ) : ℝ) * u k ≤ (N : ℝ) * u i := by
            dsimp only [u]; linarith [huB_le w'_r, hb_Nw]
          have hdiv_D : Real.log (N.choose r : ℝ) + (r : ℝ) * (u j / D) + ((N - r : ℕ) : ℝ) * (u k / D) ≤
              (N : ℝ) * (u i / D) := by
            have h := div_le_div_of_nonneg_right hlin (le_of_lt hD)
            have eL : (D * Real.log (N.choose r : ℝ) + (r : ℝ) * u j + ((N - r : ℕ) : ℝ) * u k) / D =
                Real.log (N.choose r : ℝ) + (r : ℝ) * (u j / D) + ((N - r : ℕ) : ℝ) * (u k / D) := by
              field_simp [ne_of_gt hD]
            have eR : (N : ℝ) * u i / D = (N : ℝ) * (u i / D) := by ring
            linarith
          have hexp_r := Real.exp_le_exp.mpr hdiv_D
          rw [Real.exp_add, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hch_pos),
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul] at hexp_r
          exact hexp_r
        have hsum_all : (Real.exp (u j / D) + Real.exp (u k / D)) ^ N ≤
            ((N : ℝ) + 1) * (Real.exp (u i / D)) ^ N := by
          rw [add_pow]
          calc ∑ r ∈ Finset.range (N + 1), (Real.exp (u j / D)) ^ r * (Real.exp (u k / D)) ^ (N - r) * (N.choose r : ℝ)
              ≤ ∑ _r ∈ Finset.range (N + 1), (Real.exp (u i / D)) ^ N :=
                Finset.sum_le_sum fun r hr => by linarith [hterm_r r hr]
            _ = ((N : ℝ) + 1) * (Real.exp (u i / D)) ^ N := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hlog_all := Real.log_le_log (pow_pos (by positivity) N) hsum_all
        rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt (pow_pos (Real.exp_pos _) N)),
          Real.log_pow, Real.log_exp] at hlog_all
        have hdiv_all := div_le_div_of_nonneg_right hlog_all (le_of_lt hN_pos)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hN_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)] at hdiv_all
        linarith
      simpa [Real.exp_log (show 0 < Real.exp (u j / D) + Real.exp (u k / D) by positivity)] using
        Real.exp_le_exp.mpr hlog_le
  exact ⟨u, hu_bounds, hu_target, hu_mono, hu_kron, hu_smul, hu_diag, hu_ext, hu_add⟩

/-- Conditions defining a valued extension of `P` on `d + m` sites attaining `betaVal T₀`. -/
private inductive ValExtCond {K : Type} [Field K] (V : VField K) (d m : ℕ) : Type
  | mono (X Y : { A : CoordObj K (d + m) // A.NeZero }) (h : CoordObj.ORestrict V.O X.1 Y.1)
  | kron (X Y : { A : CoordObj K (d + m) // A.NeZero })
  | add (X Y : { A : CoordObj K (d + m) // A.NeZero })
  | smul (c : K) (q : ℚ) (hc : V.ν c = ↑q) (X : { A : CoordObj K (d + m) // A.NeZero })
  | diag (q : ℕ) (hq : 0 < q)
  | ext (X : CoordObj K d) (hX : X.NeZero)
  | target (n : ℕ)

/-- Compact box of candidate valued extensions of `P` on `d + m` sites inside `NZ → ℝ`. -/
private def ValBoxSet (V : VField K) (D : ℝ) (d m : ℕ) :
    Set ({ A : CoordObj K (d + m) // A.NeZero } → ℝ) :=
  Set.univ.pi fun X =>
    Set.Icc (-(V.νMin X.2 : ℝ))
      (-(V.νMin X.2 : ℝ) + D * ∑ r : Fin (d + m), Real.log (X.1.dims r : ℝ))

private lemma isCompact_valBoxSet (V : VField K) (D : ℝ) (d m : ℕ) :
    IsCompact (ValBoxSet V D d m) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private def valAddNZ {K : Type} [Field K] {n : ℕ}
    (X Y : { A : CoordObj K n // A.NeZero }) : { A : CoordObj K n // A.NeZero } :=
  ⟨CoordObj.add X.1 Y.1, by
    obtain ⟨idx, hidx⟩ := X.2
    refine ⟨fun s => ⟨(idx s).1, by dsimp only [CoordObj.add]; have := (idx s).2; omega⟩, ?_⟩
    change CoordObj.addCoord X.1.entry Y.1.entry _ ≠ 0
    dsimp only [CoordObj.addCoord]; rw [dif_pos (fun s => (idx s).2)]; exact hidx⟩

private def valSmulNZ {K : Type} [Field K] {V : VField K} {n : ℕ}
    (c : K) (q : ℚ) (hc : V.ν c = ↑q) (X : { A : CoordObj K n // A.NeZero }) :
    { A : CoordObj K n // A.NeZero } :=
  ⟨CoordObj.smul c X.1, smul_neZero (fun h0 => by rw [h0, V.ν_zero] at hc; exact WithTop.top_ne_coe hc) X.2⟩

/-- Set of functions in `ValBoxSet V D d m` satisfying all valued-price axioms and extending `P`. -/
private def ValExtSet (P : ValuedPrice V D d) (m : ℕ) :
    Set ({ A : CoordObj K (d + m) // A.NeZero } → ℝ) :=
  ValBoxSet V D d m ∩
    { f | (∀ X Y : { A : CoordObj K (d + m) // A.NeZero },
            CoordObj.ORestrict V.O X.1 Y.1 → f X ≤ f Y) ∧
          (∀ X Y : { A : CoordObj K (d + m) // A.NeZero },
            f ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩ = f X + f Y) ∧
          (∀ X Y : { A : CoordObj K (d + m) // A.NeZero },
            Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D)) ∧
          (∀ (c : K) (q : ℚ) (hc : V.ν c = ↑q) (X : { A : CoordObj K (d + m) // A.NeZero }),
            f (valSmulNZ (V := V) c q hc X) = f X - (q : ℝ)) ∧
          (∀ (q : ℕ) (hq : 0 < q), f ⟨CoordObj.diag q, diag_neZero hq⟩ = D * Real.log (q : ℝ)) ∧
          (∀ (X : CoordObj K d) (hX : X.NeZero),
            f ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩ = P.val X) }

private lemma isClosed_valExtSet (P : ValuedPrice V D d) (m : ℕ) :
    IsClosed (ValExtSet P m) := by
  let NZ := { A : CoordObj K (d + m) // A.NeZero }
  have cont_at : ∀ X : NZ, Continuous (fun f : NZ → ℝ => f X) := continuous_apply
  have hBox_cl : IsClosed (ValBoxSet V D d m) :=
    isClosed_set_pi fun _ _ => isClosed_Icc
  have h1 : IsClosed { f : NZ → ℝ | ∀ X Y, CoordObj.ORestrict V.O X.1 Y.1 → f X ≤ f Y } := by
    have : { f : NZ → ℝ | ∀ X Y, CoordObj.ORestrict V.O X.1 Y.1 → f X ≤ f Y } =
        ⋂ X, ⋂ Y, ⋂ (_ : CoordObj.ORestrict V.O X.1 Y.1), { f | f X ≤ f Y } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun _ =>
      isClosed_le (cont_at X) (cont_at Y)
  have h2 : IsClosed { f : NZ → ℝ |
      ∀ X Y, f ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩ = f X + f Y } := by
    have : { f : NZ → ℝ | ∀ X Y, f ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩ = f X + f Y } =
        ⋂ X, ⋂ Y, { f | f ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩ = f X + f Y } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun X => isClosed_iInter fun Y =>
      isClosed_eq (cont_at _) ((cont_at X).add (cont_at Y))
  have h3 : IsClosed { f : NZ → ℝ |
      ∀ X Y : NZ, Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D) } := by
    have : { f : NZ → ℝ |
        ∀ X Y : NZ, Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D) } =
        ⋂ X, ⋂ Y, { f | Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D) } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun X => isClosed_iInter fun Y =>
      isClosed_eq (Real.continuous_exp.comp ((cont_at (valAddNZ X Y)).div_const D))
        ((Real.continuous_exp.comp ((cont_at X).div_const D)).add
          (Real.continuous_exp.comp ((cont_at Y).div_const D)))
  have h4 : IsClosed { f : NZ → ℝ |
      ∀ (c : K) (q : ℚ) (hc : V.ν c = ↑q) (X : NZ), f (valSmulNZ (V := V) c q hc X) = f X - (q : ℝ) } := by
    have : { f : NZ → ℝ |
        ∀ (c : K) (q : ℚ) (hc : V.ν c = ↑q) (X : NZ), f (valSmulNZ (V := V) c q hc X) = f X - (q : ℝ) } =
        ⋂ (c : K), ⋂ (q : ℚ), ⋂ (hc : V.ν c = ↑q), ⋂ (X : NZ), { f | f (valSmulNZ (V := V) c q hc X) = f X - (q : ℝ) } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun c => isClosed_iInter fun q => isClosed_iInter fun hc =>
      isClosed_iInter fun X =>
        isClosed_eq (cont_at (valSmulNZ (V := V) c q hc X)) ((cont_at X).sub continuous_const)
  have h5 : IsClosed { f : NZ → ℝ |
      ∀ (q : ℕ) (hq : 0 < q), f ⟨CoordObj.diag q, diag_neZero hq⟩ = D * Real.log (q : ℝ) } := by
    have : { f : NZ → ℝ |
        ∀ (q : ℕ) (hq : 0 < q), f ⟨CoordObj.diag q, diag_neZero hq⟩ = D * Real.log (q : ℝ) } =
        ⋂ (q : ℕ), ⋂ (hq : 0 < q), { f | f ⟨CoordObj.diag q, diag_neZero hq⟩ = D * Real.log (q : ℝ) } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun q => isClosed_iInter fun hq =>
      isClosed_eq (cont_at _) continuous_const
  have h6 : IsClosed { f : NZ → ℝ |
      ∀ (X : CoordObj K d) (hX : X.NeZero),
        f ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩ = P.val X } := by
    have : { f : NZ → ℝ |
        ∀ (X : CoordObj K d) (hX : X.NeZero),
          f ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩ = P.val X } =
        ⋂ X, ⋂ hX, { f | f ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩ = P.val X } := by
      ext f; simp only [Set.mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun X => isClosed_iInter fun hX =>
      isClosed_eq (cont_at _) continuous_const
  exact hBox_cl.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))))

private lemma isCompact_valExtSet (P : ValuedPrice V D d) (m : ℕ) :
    IsCompact (ValExtSet P m) :=
  (isCompact_valBoxSet V D d m).of_isClosed_subset (isClosed_valExtSet P m) (fun _ hf => hf.1)

private noncomputable def valuedPriceOfMem (P : ValuedPrice V D d) (hD : 0 < D) {m : ℕ}
    {f : { A : CoordObj K (d + m) // A.NeZero } → ℝ} (hf : f ∈ ValExtSet P m) :
    ValuedPrice V D (d + m) where
  val := fun X => if hX : X.NeZero then f ⟨X, hX⟩ else 0
  mono := fun {X Y} hX hXY => by
    have hY := neZero_of_oRestrict (V := V) hX hXY
    rw [dif_pos hX, dif_pos hY]; exact hf.2.1 ⟨X, hX⟩ ⟨Y, hY⟩ hXY
  kron_add := fun {X Y} hX hY => by
    rw [dif_pos (kron_neZero hX hY), dif_pos hX, dif_pos hY]; exact hf.2.2.1 ⟨X, hX⟩ ⟨Y, hY⟩
  direct_add := fun {X Y} hX hY => by
    have hXY : (CoordObj.add X Y).NeZero := (valAddNZ ⟨X, hX⟩ ⟨Y, hY⟩).2
    rw [dif_pos hXY, dif_pos hX, dif_pos hY]
    have hlog := congrArg Real.log (hf.2.2.2.1 ⟨X, hX⟩ ⟨Y, hY⟩)
    rw [Real.log_exp] at hlog
    have hmul := congrArg (D * ·) hlog
    rwa [mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
  diag_val := fun q hq => by
    rw [dif_pos (diag_neZero hq)]; exact hf.2.2.2.2.2.1 q hq
  smul_val := fun c q hc {X} hX => by
    have hsm : (CoordObj.smul c X).NeZero := (valSmulNZ (V := V) c q hc ⟨X, hX⟩).2
    rw [dif_pos hsm, dif_pos hX]; exact hf.2.2.2.2.1 c q hc ⟨X, hX⟩

private lemma valuedPriceOfMem_extends (P : ValuedPrice V D d) (hD : 0 < D) {m : ℕ}
    {f : { A : CoordObj K (d + m) // A.NeZero } → ℝ} (hf : f ∈ ValExtSet P m) :
    P.Extends (valuedPriceOfMem P hD hf) := fun X hX => by
  dsimp only [valuedPriceOfMem]
  rw [dif_pos (CoordObj.relabel_neZero _ hX)]; exact hf.2.2.2.2.2.2 X hX

/-- Valued Theorem 3.1(1a): For any nonzero `T₀`, there exists a valued extension `Q` of `P`
attaining `Q.val T₀ = P.betaVal T₀`. -/
private lemma exists_valued_extension_attaining_beta (P : ValuedPrice V D d) (hD : 0 < D)
    (hd : 0 < d) {m : ℕ} (T₀ : CoordObj K (d + m)) (hT₀ : T₀.NeZero) :
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧ Q.val T₀ = P.betaVal T₀ := by
  let NZ := { A : CoordObj K (d + m) // A.NeZero }
  let t₀ : NZ := ⟨T₀, hT₀⟩
  let condSet : ValExtCond V d m → Set (NZ → ℝ)
    | .mono X Y _ => { f | f X ≤ f Y }
    | .kron X Y => { f | f ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩ = f X + f Y }
    | .add X Y => { f | Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D) }
    | .smul c q hc X => { f | f (valSmulNZ (V := V) c q hc X) = f X - (q : ℝ) }
    | .diag q hq => { f | f ⟨CoordObj.diag q, diag_neZero hq⟩ = D * Real.log (q : ℝ) }
    | .ext X hX => { f | f ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩ = P.val X }
    | .target n => { f | f t₀ ≤ P.betaVal T₀ + 1 / ((n : ℝ) + 1) }
  have cont_at : ∀ X : NZ, Continuous (fun f : NZ → ℝ => f X) := continuous_apply
  have hclosed : ∀ c, IsClosed (condSet c) := by
    intro c; cases c with
    | mono X Y _ => exact isClosed_le (cont_at X) (cont_at Y)
    | kron X Y => exact isClosed_eq (cont_at _) ((cont_at X).add (cont_at Y))
    | add X Y =>
      exact isClosed_eq (Real.continuous_exp.comp ((cont_at (valAddNZ X Y)).div_const D))
        ((Real.continuous_exp.comp ((cont_at X).div_const D)).add
          (Real.continuous_exp.comp ((cont_at Y).div_const D)))
    | smul c q hc X =>
      exact isClosed_eq (cont_at (valSmulNZ (V := V) c q hc X)) ((cont_at X).sub continuous_const)
    | diag q hq => exact isClosed_eq (cont_at _) continuous_const
    | ext X hX => exact isClosed_eq (cont_at _) continuous_const
    | target n => exact isClosed_le (cont_at t₀) continuous_const
  -- Finite intersection property inside `ValBoxSet V D d m`
  have hfip : ∀ F : Finset (ValExtCond V d m),
      (ValBoxSet V D d m ∩ ⋂ c ∈ F, condSet c).Nonempty := fun F => by
    let elemsOf : ValExtCond V d m → Finset NZ
      | .mono X Y _ => {X, Y}
      | .kron X Y => {X, Y, ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩}
      | .add X Y => {X, Y, valAddNZ X Y}
      | .smul c q hc X => {X, valSmulNZ (V := V) c q hc X}
      | .diag q hq => {⟨CoordObj.diag q, diag_neZero hq⟩}
      | .ext X hX => {⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩}
      | .target _ => {t₀}
    let S : Finset NZ := insert t₀ (F.biUnion elemsOf)
    let Srest := S.erase t₀
    let k := Srest.card
    let e : Fin k ≃ { x // x ∈ Srest } :=
      (Fintype.equivFinOfCardEq (show Fintype.card { x // x ∈ Srest } = k by simp [k])).symm
    let Anz : Fin (k + 1) → NZ := Fin.cons t₀ (fun i => (e i).1)
    have hAnz_inj : Function.Injective Anz := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        exfalso; simp only [Anz, Fin.cons_zero, Fin.cons_succ] at hij
        exact (Finset.mem_erase.mp (e j').2).1 hij.symm
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exfalso; simp only [Anz, Fin.cons_zero, Fin.cons_succ] at hij
          exact (Finset.mem_erase.mp (e i').2).1 hij
        · simp only [Anz, Fin.cons_succ] at hij
          exact congrArg Fin.succ (e.injective (Subtype.ext hij))
    have hS_range : ∀ x ∈ S, ∃ i : Fin (k + 1), Anz i = x := fun x hx => by
      by_cases h0 : x = t₀
      · exact ⟨0, by simp [Anz, h0]⟩
      · exact ⟨(e.symm ⟨x, Finset.mem_erase.mpr ⟨h0, hx⟩⟩).succ, by simp [Anz]⟩
    let Ltot : ℝ := ∑ i : Fin (k + 1), D * ∑ r : Fin (d + m), Real.log ((Anz i).1.dims r : ℝ)
    let nMax : ℕ := F.sup fun c => match c with | .target n => n | _ => 0
    let M : ℕ := max 1 (Nat.ceil (Ltot * ((nMax : ℝ) + 1)))
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    obtain ⟨u, hu_bd, hu_targ, hu_mono, hu_kron, hu_smul, hu_diag, hu_ext, hu_add⟩ :=
      P.exists_finite_list_support_val hD hd (Nat.succ_pos k) (fun i => (Anz i).1) (fun i => (Anz i).2) M hM_pos
    let f : NZ → ℝ := fun x =>
      if h : ∃ i : Fin (k + 1), Anz i = x then u h.choose else -(V.νMin x.2 : ℝ)
    have hf_at : ∀ i : Fin (k + 1), f (Anz i) = u i := fun i => by
      have hex : ∃ j : Fin (k + 1), Anz j = Anz i := ⟨i, rfl⟩
      simp only [f, dif_pos hex]; rw [hAnz_inj hex.choose_spec]
    have hf_box : f ∈ ValBoxSet V D d m := fun x _ => by
      dsimp only [f]; split_ifs with h
      · have hi_eq : Anz h.choose = x := h.choose_spec
        have hbd := hu_bd h.choose
        revert hbd; rw [hi_eq]; exact id
      · refine ⟨le_rfl, ?_⟩
        have hsum_nn : 0 ≤ ∑ r : Fin (d + m), Real.log (x.1.dims r : ℝ) :=
          Finset.sum_nonneg fun r _ => by
            obtain ⟨idx, _⟩ := x.2; exact Real.log_nonneg (by exact_mod_cast Fin.pos (idx r))
        linarith [mul_nonneg (le_of_lt hD) hsum_nn]
    refine ⟨f, hf_box, Set.mem_iInter₂.mpr fun c hc => ?_⟩
    cases c with
    | mono X Y hXY =>
      obtain ⟨i, hi⟩ := hS_range X (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.mono X Y hXY, hc, by simp [elemsOf]⟩))
      obtain ⟨j, hj⟩ := hS_range Y (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.mono X Y hXY, hc, by simp [elemsOf]⟩))
      change f X ≤ f Y; rw [← hi, ← hj, hf_at i, hf_at j]
      exact hu_mono i j (by rw [congrArg Subtype.val hi, congrArg Subtype.val hj]; exact hXY)
    | kron X Y =>
      let Z : NZ := ⟨CoordObj.kron X.1 Y.1, kron_neZero X.2 Y.2⟩
      obtain ⟨i, hi⟩ := hS_range Z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.kron X Y, hc, by simp [elemsOf, Z]⟩))
      obtain ⟨j, hj⟩ := hS_range X (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.kron X Y, hc, by simp [elemsOf]⟩))
      obtain ⟨l, hl⟩ := hS_range Y (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.kron X Y, hc, by simp [elemsOf]⟩))
      change f Z = f X + f Y; rw [← hi, ← hj, ← hl, hf_at i, hf_at j, hf_at l]
      exact hu_kron i j l (by rw [congrArg Subtype.val hi, congrArg Subtype.val hj, congrArg Subtype.val hl])
    | add X Y =>
      obtain ⟨i, hi⟩ := hS_range (valAddNZ X Y) (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.add X Y, hc, by simp [elemsOf]⟩))
      obtain ⟨j, hj⟩ := hS_range X (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.add X Y, hc, by simp [elemsOf]⟩))
      obtain ⟨l, hl⟩ := hS_range Y (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.add X Y, hc, by simp [elemsOf]⟩))
      change Real.exp (f (valAddNZ X Y) / D) = Real.exp (f X / D) + Real.exp (f Y / D)
      rw [← hi, ← hj, ← hl, hf_at i, hf_at j, hf_at l]
      exact hu_add i j l (by rw [congrArg Subtype.val hi, congrArg Subtype.val hj, congrArg Subtype.val hl]; rfl)
    | smul c q hcq X =>
      let Z : NZ := valSmulNZ (V := V) c q hcq X
      obtain ⟨i, hi⟩ := hS_range Z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.smul c q hcq X, hc, by simp [elemsOf, Z]⟩))
      obtain ⟨j, hj⟩ := hS_range X (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.smul c q hcq X, hc, by simp [elemsOf]⟩))
      change f Z = f X - (q : ℝ); rw [← hi, ← hj, hf_at i, hf_at j]
      exact hu_smul i j c q hcq (by rw [congrArg Subtype.val hi, congrArg Subtype.val hj]; rfl)
    | diag q hq =>
      let Z : NZ := ⟨CoordObj.diag q, diag_neZero hq⟩
      obtain ⟨i, hi⟩ := hS_range Z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.diag q hq, hc, by simp [elemsOf, Z]⟩))
      change f Z = D * Real.log (q : ℝ); rw [← hi, hf_at i]
      exact hu_diag i q hq (congrArg Subtype.val hi)
    | ext X hX =>
      let Z : NZ := ⟨CoordObj.relabel (Fin.castAdd m) X, CoordObj.relabel_neZero _ hX⟩
      obtain ⟨i, hi⟩ := hS_range Z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.ext X hX, hc, by simp [elemsOf, Z]⟩))
      change f Z = P.val X; rw [← hi, hf_at i]
      exact hu_ext i X hX (congrArg Subtype.val hi)
    | target n =>
      change f t₀ ≤ P.betaVal T₀ + 1 / ((n : ℝ) + 1)
      have h0eq : Anz ⟨0, Nat.succ_pos k⟩ = t₀ := rfl
      rw [← h0eq, hf_at ⟨0, Nat.succ_pos k⟩]
      have hn_le : n ≤ nMax := Finset.le_sup (f := fun c => match c with | .target r => r | _ => 0) hc
      have hLtot_nn : 0 ≤ Ltot := Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_of_lt hD) (Finset.sum_nonneg fun r _ => by
          obtain ⟨idx, _⟩ := (Anz i).2; exact Real.log_nonneg (by exact_mod_cast Fin.pos (idx r)))
      have hLM : Ltot / (M : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
        have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        rw [div_le_div_iff₀ hM_pos' (by positivity), one_mul]
        have h1 : Ltot * ((n : ℝ) + 1) ≤ Ltot * ((nMax : ℝ) + 1) := by
          have : (n : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hn_le
          nlinarith
        have h2 : Ltot * ((nMax : ℝ) + 1) ≤ (M : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
        linarith
      have h0val : (Anz ⟨0, Nat.succ_pos k⟩).1 = T₀ := rfl
      have htarg2 := hu_targ.2
      rw [h0val] at htarg2
      dsimp only [Ltot] at hLM
      linarith
  -- Compactness of `ValBoxSet V D d m` yields a global point `f`
  have hnonempty : (ValBoxSet V D d m ∩ ⋂ c : ValExtCond V d m, condSet c).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : ValBoxSet V D d m ⊆ ⋃ c : ValExtCond V d m, (condSet c)ᶜ := by
      intro f hf; by_contra hnot
      have hmem : f ∈ ValBoxSet V D d m ∩ ⋂ c, condSet c :=
        ⟨hf, Set.mem_iInter.mpr fun c => by by_contra hc; exact hnot (Set.mem_iUnion.mpr ⟨c, hc⟩)⟩
      rw [hempty] at hmem; exact hmem
    obtain ⟨F, hF⟩ := (isCompact_valBoxSet V D d m).elim_finite_subcover
      (fun c => (condSet c)ᶜ) (fun c => (hclosed c).isOpen_compl) hcov
    obtain ⟨f, hf_box, hf_F⟩ := hfip F
    rcases Set.mem_iUnion₂.mp (hF hf_box) with ⟨c, hcF, hfc⟩
    exact hfc (Set.mem_iInter₂.mp hf_F c hcF)
  obtain ⟨f, hf_box, hf_all⟩ := hnonempty
  have hf_c : ∀ c, f ∈ condSet c := Set.mem_iInter.mp hf_all
  have hf_ext : f ∈ ValExtSet P m := ⟨hf_box,
    fun X Y hXY => hf_c (.mono X Y hXY),
    fun X Y => hf_c (.kron X Y),
    fun X Y => hf_c (.add X Y),
    fun c q hc X => hf_c (.smul c q hc X),
    fun q hq => hf_c (.diag q hq),
    fun X hX => hf_c (.ext X hX)⟩
  let Q := valuedPriceOfMem P hD hf_ext
  have hExt : P.Extends Q := valuedPriceOfMem_extends P hD hf_ext
  refine ⟨Q, hExt, le_antisymm ?_ (P.betaVal_le_of_extends Q hExt hT₀)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hstep : f t₀ ≤ P.betaVal T₀ + 1 / ((n : ℝ) + 1) := hf_c (.target n)
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hn; linarith
  have hQt : Q.val T₀ = f t₀ := by dsimp only [Q, valuedPriceOfMem]; rw [dif_pos hT₀]
  linarith

/-- Finite-family valued extension existence inside compact `ValExtSet P m`. -/
private lemma exists_valued_extension_finite (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m s : ℕ} (T' : Fin (s + 1) → CoordObj K (d + m)) (h' : Fin (s + 1) → ℝ)
    (hT' : ∀ j, (T' j).NeZero)
    (hrhs : ∀ (q : ℕ), 0 < q → ∀ (α : Fin q → Fin (s + 1)),
      P.betaVal (CoordObj.kronFold q (fun r => T' (α r))) ≤ ∑ r : Fin q, h' (α r)) :
    ∃ f ∈ ValExtSet P m, ∀ j : Fin (s + 1), f ⟨T' j, hT' j⟩ ≤ h' j := by
  have hd' : 0 < d + m := by omega
  let C : ℝ := (∑ j : Fin (s + 1), |h' j|) + 1
  have hC_gt : ∀ j : Fin (s + 1), h' j < C := fun j => by
    have h1 := le_abs_self (h' j)
    have h2 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => abs_nonneg (h' l)) (Finset.mem_univ j)
    dsimp only [C]; linarith
  let c_n : ℕ → Fin (s + 1) → ℕ := fun n j => Nat.ceil (Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D))
  have hc_pos : ∀ n j, 0 < c_n n j := fun n j => Nat.ceil_pos.mpr (Real.exp_pos _)
  have hc_ge : ∀ n j, Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) ≤ (c_n n j : ℝ) := fun n j => Nat.le_ceil _
  have hc_le : ∀ n j, (c_n n j : ℝ) ≤ 2 * Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) := fun n j => by
    have h1 : 1 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) :=
      Real.one_le_exp (by have := hC_gt j; positivity)
    have h2 := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos (((n + 1 : ℕ) : ℝ) * (C - h' j) / D)))
    dsimp only [c_n]; linarith
  let term : ℕ → Fin (s + 1) → CoordObj K (d + m) :=
    fun n j => CoordObj.kron (CoordObj.diag (c_n n j)) (CoordObj.kronPow (T' j) (n + 1))
  have hterm_ne : ∀ n j, (term n j).NeZero := fun n j => kron_neZero (diag_neZero (hc_pos n j)) (kronPow_neZero (hT' j) (n + 1))
  let U : ℕ → CoordObj K (d + m) := fun n => CoordObj.bigAddSucc (term n)
  have hU_ne : ∀ n, (U n).NeZero := fun n => bigAddSucc_neZero (hterm_ne n)
  have hbeta_U : ∀ n : ℕ, P.betaVal (U n) ≤ ((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * ((s + 1 : ℕ) : ℝ)) := fun n => by
    refine csSup_le (P.betaVal_set_nonempty (hU_ne n)) ?_
    rintro r ⟨q, hq, ξ, hξO, hcl_ne, rfl⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h1 := oIso_symm (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O (CoordObj.kronPow (U n) q))
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 ξ hξO
    have hcl'_ne := neZero_of_oRestrict (V := V) hcl_ne hcl_R
    have hexp := P.exp_val_close_kronPow_bigAddSucc_kron hD hd (term n) (hterm_ne n) q
      CoordObj.one ⟨fun _ => 0, one_ne_zero⟩ ξ' hξ'O hcl'_ne
    have hm := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (P.mono hcl_ne hcl_R) (le_of_lt hD))
    -- Bound each `α : Fin q → Fin (s + 1)` term
    have hα_bd : ∀ α : Fin q → Fin (s + 1),
        Real.exp (P.betaVal (CoordObj.kron (CoordObj.kronFold q (fun r => term n (α r))) CoordObj.one) / D) ≤
          (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := fun α => by
      have hfold_diag : ∀ {t : ℕ} (f : Fin t → ℕ),
          CoordObj.OIso V.O (CoordObj.kronFold t (fun r => CoordObj.diag (K := K) (d := d + m) (f r)))
            (CoordObj.diag (K := K) (d := d + m) (∏ r, f r)) := by
        intro t f; induction t with
        | zero =>
          rw [CoordObj.kronFold, Fin.foldl_zero, Fin.prod_univ_zero]
          have hd1 : (CoordObj.diag (K := K) (d := d + m) 1) = CoordObj.one := by
            dsimp only [CoordObj.diag, CoordObj.one]; congr 1; funext idx; simp [CoordObj.diagCoord, Fin.eq_zero]
          rw [hd1]; exact oIso_refl (V := V) _
        | succ t iht =>
          rw [CoordObj.kronFold, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
          exact oIso_trans (V := V) (oIso_kron (V := V) (iht fun r => f r.castSucc) (oIso_refl (V := V) _))
            (oIso_symm (V := V) (CoordObj.oIso_diag_mul V.zero_mem_O V.one_mem_O _ _))
      have hfold_pow : ∀ {t : ℕ} (g : Fin t → CoordObj K (d + m)) (k : ℕ),
          CoordObj.OIso V.O (CoordObj.kronFold t (fun r => CoordObj.kronPow (g r) k))
            (CoordObj.kronPow (CoordObj.kronFold t g) k) := by
        intro t g k; induction t with
        | zero =>
          rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
          have h1k : ∀ k : ℕ, CoordObj.OIso V.O (CoordObj.one : CoordObj K (d + m)) (CoordObj.kronPow CoordObj.one k) := by
            intro k; induction k with
            | zero =>
              have h0 : (CoordObj.kronPow (CoordObj.one : CoordObj K (d + m)) 0) = CoordObj.one := by
                dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
                have hd0 : (fun _ : Fin (d + m) => 1 ^ 0) = fun _ => 1 := rfl
                exact rfl
              rw [h0]; exact oIso_refl (V := V) _
            | succ k ihk =>
              exact oIso_trans (V := V) (oIso_symm (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _))
                (oIso_kron (V := V) ihk (oIso_refl (V := V) _))
          exact h1k k
        | succ t iht =>
          rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
          exact oIso_trans (V := V) (oIso_kron (V := V) (iht (fun r => g r.castSucc)) (oIso_refl (V := V) _))
            (oIso_symm (V := V) (oIso_kronPow_kron (V := V) _ _ k))
      let Q : ℕ := ∏ r : Fin q, c_n n (α r)
      have hQ_pos : 0 < Q := Finset.prod_pos fun r _ => hc_pos n (α r)
      have hIso : CoordObj.OIso V.O
          (CoordObj.kron (CoordObj.kronFold q (fun r => term n (α r))) CoordObj.one)
          (CoordObj.kron (CoordObj.diag Q) (CoordObj.kronPow (CoordObj.kronFold q (fun r => T' (α r))) (n + 1))) :=
        oIso_trans (V := V) (CoordObj.oIso_kron_one_right V.zero_mem_O V.one_mem_O _)
          (oIso_trans (V := V)
            (oIso_kronFold_kron (V := V) (fun r => CoordObj.diag (c_n n (α r))) (fun r => CoordObj.kronPow (T' (α r)) (n + 1)))
            (oIso_kron (V := V) (hfold_diag _) (hfold_pow _ (n + 1))))
      rw [P.betaVal_congr_oIso hD hd (kron_neZero (kronFold_neZero fun r => hterm_ne n (α r)) ⟨fun _ => 0, one_ne_zero⟩)
        (kron_neZero (diag_neZero hQ_pos) (kronPow_neZero (kronFold_neZero fun r => hT' (α r)) (n + 1))) hIso,
        P.betaVal_diag_kron hD hd hQ_pos (kronPow_neZero (kronFold_neZero fun r => hT' (α r)) (n + 1)),
        P.betaVal_kronPow hD hd (kronFold_neZero fun r => hT' (α r)) (n + 1),
        add_div, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hQ_pos)]
      have hW_le : ((n + 1 : ℕ) : ℝ) * P.betaVal (CoordObj.kronFold q (fun r => T' (α r))) ≤
          ((n + 1 : ℕ) : ℝ) * ∑ r : Fin q, h' (α r) :=
        mul_le_mul_of_nonneg_left (hrhs q hq α) (Nat.cast_nonneg _)
      have hexp_W : Real.exp (((n + 1 : ℕ) : ℝ) * P.betaVal (CoordObj.kronFold q (fun r => T' (α r))) / D) ≤
          ∏ r : Fin q, Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D) := by
        rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
        have hs_eq : ∑ r : Fin q, ((n + 1 : ℕ) : ℝ) * h' (α r) / D =
            ((n + 1 : ℕ) : ℝ) * (∑ r : Fin q, h' (α r)) / D := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hs_eq]; exact div_le_div_of_nonneg_right hW_le (le_of_lt hD)
      have hQr : (Q : ℝ) = ∏ r : Fin q, (c_n n (α r) : ℝ) := by simp [Q]
      rw [hQr]
      calc (∏ r : Fin q, (c_n n (α r) : ℝ)) * _
          ≤ (∏ r : Fin q, (c_n n (α r) : ℝ)) * (∏ r : Fin q, Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D)) :=
            mul_le_mul_of_nonneg_left hexp_W (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = ∏ r : Fin q, ((c_n n (α r) : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D)) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ _ : Fin q, (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) := by
            refine Finset.prod_le_prod (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))) fun r _ => ?_
            calc _ ≤ (2 * Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' (α r)) / D)) *
                  Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D) :=
                mul_le_mul_of_nonneg_right (hc_le n (α r)) (le_of_lt (Real.exp_pos _))
              _ = 2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htot : Real.exp (P.val (CoordObj.close (CoordObj.kronPow (U n) q) ξ) / D) ≤
        (2 * ((s + 1 : ℕ) : ℝ)) ^ q * Real.exp ((q : ℝ) * (((n + 1 : ℕ) : ℝ) * C / D)) := by
      calc _ ≤ ∑ α : Fin q → Fin (s + 1), (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q :=
            le_trans (le_trans hm hexp) (Finset.sum_le_sum fun α _ => hα_bd α)
        _ = (Fintype.card (Fin q → Fin (s + 1)) : ℝ) * (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = _ := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, mul_pow, ← Real.exp_nat_mul]; ring
    have hlog := Real.log_le_log (Real.exp_pos _) htot
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_pow, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
    rw [mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
    have hrhs_eq : D * ((q : ℝ) * Real.log (2 * ((s + 1 : ℕ) : ℝ)) + (q : ℝ) * (((n + 1 : ℕ) : ℝ) * C / D)) =
        (q : ℝ) * (((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * ((s + 1 : ℕ) : ℝ))) := by
      field_simp [ne_of_gt hD]; ring
    rw [hrhs_eq] at hmul
    exact (div_le_iff₀ hq_pos).mpr (by linarith)
  -- For each `n`, take a valued extension attaining `betaVal (U n)` and turn it into a point `f_n ∈ ValExtSet P m`
  have hex_n : ∀ n : ℕ, ∃ f ∈ ValExtSet P m, ∀ j : Fin (s + 1),
      f ⟨T' j, hT' j⟩ ≤ h' j + D * Real.log (2 * ((s + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := fun n => by
    obtain ⟨Q_n, hExt_n, hval_n⟩ := P.exists_valued_extension_attaining_beta hD hd (U n) (hU_ne n)
    let f : { A : CoordObj K (d + m) // A.NeZero } → ℝ := fun X => Q_n.val X.1
    have hf_mem : f ∈ ValExtSet P m := by
      refine ⟨fun X _ => Q_n.val_bounds hd' X.2,
        fun X Y hXY => Q_n.mono X.2 hXY,
        fun X Y => Q_n.kron_add X.2 Y.2,
        fun X Y => by
          dsimp only [f, valAddNZ]; rw [Q_n.direct_add X.2 Y.2, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)],
        fun c q hc X => Q_n.smul_val c q hc X.2,
        fun q hq => Q_n.diag_val q hq,
        fun X hX => hExt_n X hX⟩
    refine ⟨f, hf_mem, fun j => ?_⟩
    have hmono := Q_n.mono (hterm_ne n j) (oRestrict_of_mem_bigAddSucc (V := V) hd' (term n) j)
    rw [Q_n.kron_add (diag_neZero (hc_pos n j)) (kronPow_neZero (hT' j) (n + 1)),
      Q_n.diag_val (c_n n j) (hc_pos n j), Q_n.val_kronPow (hT' j) (n + 1)] at hmono
    have hlog_c : ((n + 1 : ℕ) : ℝ) * (C - h' j) ≤ D * Real.log (c_n n j : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (hc_ge n j)
      rw [Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD)
      rwa [mul_div_cancel₀ _ (ne_of_gt hD)] at h2
    have hbd := hbeta_U n
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlin : ((n + 1 : ℕ) : ℝ) * Q_n.val (T' j) ≤
        ((n + 1 : ℕ) : ℝ) * h' j + D * Real.log (2 * ((s + 1 : ℕ) : ℝ)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hlin (le_of_lt hn1_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hn1_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hn1_pos)] at hdiv
    exact hdiv
  choose f hf_mem hf_le using hex_n
  have hle_prin : Filter.map f atTop ≤ 𝓟 (ValExtSet P m) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_mem))
  obtain ⟨f₀, hf₀_mem, hcp⟩ := isCompact_valExtSet P m hle_prin
  refine ⟨f₀, hf₀_mem, fun j => ?_⟩
  by_contra hgt; push Not at hgt
  let mid : ℝ := (h' j + f₀ ⟨T' j, hT' j⟩) / 2
  have htend : Tendsto (fun n : ℕ => h' j + D * Real.log (2 * ((s + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (h' j)) := by
    have h0 : Tendsto (fun n : ℕ => D * Real.log (2 * ((s + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (tendsto_const_nhds (x := h' j)).add h0
  have hev := (tendsto_order.mp htend).2 mid (by dsimp only [mid]; linarith)
  have cont_j : Continuous (fun g : { A : CoordObj K (d + m) // A.NeZero } → ℝ => g ⟨T' j, hT' j⟩) :=
    continuous_apply _
  have hnhds : { g : { A : CoordObj K (d + m) // A.NeZero } → ℝ | mid < g ⟨T' j, hT' j⟩ } ∈ 𝓝 f₀ :=
    (isOpen_lt continuous_const cont_j).mem_nhds (by show mid < f₀ ⟨T' j, hT' j⟩; dsimp only [mid]; linarith)
  have hfreq : ∃ᶠ n : ℕ in atTop, mid < f n ⟨T' j, hT' j⟩ :=
    Filter.frequently_map.mp ((clusterPt_iff_frequently.mp hcp) _ hnhds)
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith [hf_le n j]

/-- Valued Theorem 3.1(0): Family extension characterization over arbitrary `ι : Type`. -/
private lemma exists_valued_extension_family (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m : ℕ} {ι : Type} (T : ι → CoordObj K (d + m)) (h : ι → ℝ) (hT : ∀ i, (T i).NeZero)
    (hrhs : ∀ (q : ℕ), 0 < q → ∀ (idx : Fin q → ι),
      P.betaVal (CoordObj.kronFold q (fun r => T (idx r))) ≤ ∑ r : Fin q, h (idx r)) :
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧ ∀ i : ι, Q.val (T i) ≤ h i := by
  let K_i : ι → Set ({ A : CoordObj K (d + m) // A.NeZero } → ℝ) :=
    fun i => { f | f ⟨T i, hT i⟩ ≤ h i }
  have hKi_closed : ∀ i, IsClosed (K_i i) := fun i => isClosed_le (continuous_apply _) continuous_const
  have hfip : ∀ F : Finset ι, (ValExtSet P m ∩ ⋂ i ∈ F, K_i i).Nonempty := fun F => by
    by_cases hF : F.Nonempty
    · have hs_pos : 0 < F.card := F.card_pos.mpr hF
      let s := F.card - 1
      have hcard : Fintype.card { i : ι // i ∈ F } = s + 1 := by simp [s]; omega
      let e : Fin (s + 1) ≃ { i : ι // i ∈ F } := (Fintype.equivFinOfCardEq hcard).symm
      obtain ⟨f, hf_mem, hf_le⟩ := P.exists_valued_extension_finite hD hd
        (fun j => T (e j).1) (fun j => h (e j).1) (fun j => hT (e j).1)
        (fun q hq α => hrhs q hq (fun r => (e (α r)).1))
      refine ⟨f, hf_mem, Set.mem_iInter₂.mpr fun i hi => ?_⟩
      have hjeq : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
      simpa [K_i, hjeq] using hf_le (e.symm ⟨i, hi⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
      obtain ⟨Q, hExt, _⟩ := P.exists_valued_extension_attaining_beta hD hd
        (CoordObj.one : CoordObj K (d + m)) ⟨fun _ => 0, one_ne_zero⟩
      let f : { A : CoordObj K (d + m) // A.NeZero } → ℝ := fun X => Q.val X.1
      refine ⟨f, ⟨fun X _ => Q.val_bounds (by omega) X.2, fun X Y hXY => Q.mono X.2 hXY,
        fun X Y => Q.kron_add X.2 Y.2,
        fun X Y => by dsimp only [f, valAddNZ]; rw [Q.direct_add X.2 Y.2, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)],
        fun c q hc X => Q.smul_val c q hc X.2, fun q hq => Q.diag_val q hq,
        fun X hX => hExt X hX⟩, by simp⟩
  have hnonempty : (ValExtSet P m ∩ ⋂ i : ι, K_i i).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : ValExtSet P m ⊆ ⋃ i : ι, (K_i i)ᶜ := fun f hf => by
      by_contra hnot
      have hmem : f ∈ ValExtSet P m ∩ ⋂ i : ι, K_i i :=
        ⟨hf, Set.mem_iInter.mpr fun i => by by_contra hi; exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
      rw [hempty] at hmem; exact hmem
    obtain ⟨F, hF⟩ := (isCompact_valExtSet P m).elim_finite_subcover
      (fun i => (K_i i)ᶜ) (fun i => (hKi_closed i).isOpen_compl) hcov
    obtain ⟨f, hf_ext, hf_F⟩ := hfip F
    rcases Set.mem_iUnion₂.mp (hF hf_ext) with ⟨i, hiF, hfi⟩
    exact hfi (Set.mem_iInter₂.mp hf_F i hiF)
  obtain ⟨f, hf_ext, hf_all⟩ := hnonempty
  refine ⟨valuedPriceOfMem P hD hf_ext, valuedPriceOfMem_extends P hD hf_ext, fun i => ?_⟩
  dsimp only [valuedPriceOfMem]; rw [dif_pos (hT i)]; exact Set.mem_iInter.mp hf_all i

/-- Valued Theorem 3.1(1b): Finite nonnegative combination dominating `P` on `d` sites dominates a valued extension. -/
private lemma exists_valued_convex_comb (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {m k : ℕ} (w : Fin k → ℝ) (P_e : Fin k → ValuedPrice V D (d + m))
    (hw : ∀ e, 0 ≤ w e)
    (hdom : ∀ X : CoordObj K d, X.NeZero →
      P.val X ≤ ∑ e : Fin k, w e * (P_e e).val (CoordObj.relabel (Fin.castAdd m) X)) :
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧
      ∀ X : CoordObj K (d + m), X.NeZero → Q.val X ≤ ∑ e : Fin k, w e * (P_e e).val X := by
  let ι := { X : CoordObj K (d + m) // X.NeZero }
  obtain ⟨Q, hExt, hle⟩ := P.exists_valued_extension_family hD hd (ι := ι)
    (fun i => i.1) (fun i => ∑ e : Fin k, w e * (P_e e).val i.1) (fun i => i.2) (by
    intro q _ idx
    let Z := CoordObj.kronFold q (fun r => (idx r).1)
    have hZ : Z.NeZero := kronFold_neZero fun r => (idx r).2
    refine csSup_le (P.betaVal_set_nonempty hZ) ?_
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : P.val (CoordObj.close (CoordObj.kronPow Z n) ξ) ≤
        ∑ e : Fin k, w e * (P_e e).val (CoordObj.kronPow Z n) :=
      le_trans (hdom _ hcl_ne) (Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left ((P_e e).mono (CoordObj.relabel_neZero _ hcl_ne)
          (CoordObj.oRestrict_relabel_castAdd_close V.zero_mem_O V.one_mem_O (CoordObj.kronPow Z n) ξ hξO)) (hw e))
    have h2 : ∑ e : Fin k, w e * (P_e e).val (CoordObj.kronPow Z n) =
        (n : ℝ) * ∑ r : Fin q, ∑ e : Fin k, w e * (P_e e).val (idx r).1 := by
      have hstep : ∀ e, (P_e e).val (CoordObj.kronPow Z n) = (n : ℝ) * ∑ r : Fin q, (P_e e).val (idx r).1 := fun e => by
        rw [(P_e e).val_kronPow hZ n, (P_e e).val_kronFold fun r => (idx r).2]
      simp_rw [hstep]
      calc _ = (n : ℝ) * ∑ e : Fin k, ∑ r : Fin q, w e * (P_e e).val (idx r).1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = _ := by rw [Finset.sum_comm]
    exact (div_le_iff₀ hn_pos).mpr (by linarith))
  exact ⟨Q, hExt, fun X hX => hle ⟨X, hX⟩⟩

/-- Valued Theorem 3.1(2): Amalgamation of valued extensions `P1` (on `d + a`) and `P2` (on `d + b`) over `P` (on `d`). -/
private lemma exists_valued_amalgamation (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    {a b : ℕ} (P1 : ValuedPrice V D (d + a)) (P2 : ValuedPrice V D (d + b))
    (h1 : P.Extends P1) (h2 : P.Extends P2) :
    let f2 : Fin (d + b) → Fin (d + a + b) :=
      Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
    ∃ Q : ValuedPrice V D (d + a + b), P1.Extends Q ∧
      ∀ X : CoordObj K (d + b), X.NeZero → Q.val (CoordObj.relabel f2 X) ≤ P2.val X := by
  let f2 : Fin (d + b) → Fin (d + a + b) :=
    Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
  have hf2_inj : Function.Injective f2 := by
    intro x y hxy
    refine Fin.addCases (motive := fun x => f2 x = f2 y → x = y) (fun i => ?_) (fun j => ?_) x hxy
    · refine Fin.addCases (motive := fun y => f2 (Fin.castAdd b i) = f2 y → Fin.castAdd b i = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.castAdd b) (Fin.ext this)
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
    · refine Fin.addCases (motive := fun y => f2 (Fin.natAdd d j) = f2 y → Fin.natAdd d j = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
      · intro h; simp only [f2, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.natAdd d) (Fin.ext (by omega))
  -- Helper: closing `relabel f2 Z` on the last `b` sites is `O`-isomorphic to `relabel (castAdd a) (close Z η)`
  have hclose_f2 : ∀ (Z : CoordObj K (d + b))
      (ξ : ∀ r : Fin b, Fin ((CoordObj.relabel f2 Z).dims (Fin.natAdd (d + a) r)) → K),
      (∀ r j, ξ r j ∈ V.O) →
      ∃ η : ∀ r : Fin b, Fin (Z.dims (Fin.natAdd d r)) → K,
        (∀ r j, η r j ∈ V.O) ∧
        CoordObj.OIso V.O (CoordObj.close (CoordObj.relabel f2 Z) ξ)
          (CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)) := by
    intro Z ξ hξO
    let eR : ∀ r : Fin b, Fin ((CoordObj.relabel f2 Z).dims (Fin.natAdd (d + a) r)) ≃
        Fin (Z.dims (Fin.natAdd d r)) := fun r =>
      { toFun := fun t => (CoordObj.fiberEquiv f2 Z.dims (Fin.natAdd (d + a) r)).symm t ⟨Fin.natAdd d r, by simp [f2]⟩
        invFun := fun u => CoordObj.fiberEquiv f2 Z.dims (Fin.natAdd (d + a) r)
          (fun ⟨s, hs⟩ => Fin.cast (congrArg Z.dims (hf2_inj (hs.trans (by simp [f2]))).symm) u)
        left_inv := fun t => by
          conv_rhs => rw [← (CoordObj.fiberEquiv f2 Z.dims (Fin.natAdd (d + a) r)).apply_symm_apply t]
          dsimp only []; congr 1; funext ⟨s, hs⟩
          have hsr : s = Fin.natAdd d r := hf2_inj (hs.trans (by simp [f2]))
          subst hsr; rfl
        right_inv := fun u => by simp }
    let η : ∀ r : Fin b, Fin (Z.dims (Fin.natAdd d r)) → K := fun r u => ξ r ((eR r).symm u)
    refine ⟨η, fun r u => hξO r _, ?_⟩
    -- Mode equivalences on `Fin (d + a)` between `close (relabel f2 Z) ξ` and `relabel (castAdd a) (close Z η)`
    have hE_mid : ∀ r : Fin a, IsEmpty { s : Fin (d + b) // f2 s = Fin.castAdd b (Fin.natAdd d r) } := fun r =>
      ⟨fun ⟨s, hs⟩ => by
        refine Fin.addCases (motive := fun s => f2 s = Fin.castAdd b (Fin.natAdd d r) → False)
          (fun i h => by simp only [f2, Fin.addCases_left] at h; have := congrArg Fin.val h; simp at this; omega)
          (fun j h => by simp only [f2, Fin.addCases_right] at h; have := congrArg Fin.val h; simp at this; omega) s hs⟩
    have hE_mid2 : ∀ r : Fin a, IsEmpty { i : Fin d // Fin.castAdd a i = Fin.natAdd d r } := fun r =>
      ⟨fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩
    let eL : ∀ i : Fin d, Fin ((CoordObj.relabel f2 Z).dims (Fin.castAdd b (Fin.castAdd a i))) ≃
        Fin ((CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)).dims (Fin.castAdd a i)) := fun i =>
      { toFun := fun t => CoordObj.fiberEquiv (Fin.castAdd a) (CoordObj.close Z η).dims (Fin.castAdd a i)
          (fun ⟨k, hk⟩ => Fin.cast (congrArg (fun k => Z.dims (Fin.castAdd b k)) (Fin.castAdd_injective d a hk).symm)
            ((CoordObj.fiberEquiv f2 Z.dims (Fin.castAdd b (Fin.castAdd a i))).symm t ⟨Fin.castAdd b i, by simp [f2]⟩))
        invFun := fun u => CoordObj.fiberEquiv f2 Z.dims (Fin.castAdd b (Fin.castAdd a i))
          (fun ⟨s, hs⟩ => Fin.cast (congrArg Z.dims (hf2_inj (hs.trans (by simp [f2]))).symm)
            ((CoordObj.fiberEquiv (Fin.castAdd a) (CoordObj.close Z η).dims (Fin.castAdd a i)).symm u ⟨i, rfl⟩))
        left_inv := fun t => by
          conv_rhs => rw [← (CoordObj.fiberEquiv f2 Z.dims (Fin.castAdd b (Fin.castAdd a i))).apply_symm_apply t]
          dsimp only []; simp only [Equiv.symm_apply_apply]; congr 1; funext ⟨s, hs⟩
          have hsi : s = Fin.castAdd b i := hf2_inj (hs.trans (by simp [f2]))
          subst hsi; rfl
        right_inv := fun u => by
          conv_rhs => rw [← (CoordObj.fiberEquiv (Fin.castAdd a) (CoordObj.close Z η).dims (Fin.castAdd a i)).apply_symm_apply u]
          dsimp only []; simp only [Equiv.symm_apply_apply]; congr 1; funext ⟨k, hk⟩
          have hki : k = i := Fin.castAdd_injective d a hk
          subst hki; rfl }
    let eM : ∀ r : Fin a, Fin ((CoordObj.relabel f2 Z).dims (Fin.castAdd b (Fin.natAdd d r))) ≃
        Fin ((CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)).dims (Fin.natAdd d r)) := fun r =>
      have h1 : (CoordObj.relabel f2 Z).dims (Fin.castAdd b (Fin.natAdd d r)) = 1 := by
        change ∏ s : { s : Fin (d + b) // f2 s = Fin.castAdd b (Fin.natAdd d r) }, Z.dims s.1 = 1
        have := hE_mid r; exact Fintype.prod_empty _
      have h2 : (CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)).dims (Fin.natAdd d r) = 1 := by
        change ∏ i : { i : Fin d // Fin.castAdd a i = Fin.natAdd d r }, (CoordObj.close Z η).dims i.1 = 1
        have := hE_mid2 r; exact Fintype.prod_empty _
      (finCongr h1).trans (finCongr h2).symm
    let eMode : ∀ s : Fin (d + a),
        Fin ((CoordObj.close (CoordObj.relabel f2 Z) ξ).dims s) ≃
        Fin ((CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)).dims s) :=
      Fin.addCases (motive := fun s =>
        Fin ((CoordObj.close (CoordObj.relabel f2 Z) ξ).dims s) ≃
        Fin ((CoordObj.relabel (Fin.castAdd a) (CoordObj.close Z η)).dims s)) eL eM
    refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O eMode fun idx_da => ?_
    change ∑ idx_b : (∀ r : Fin b, Fin ((CoordObj.relabel f2 Z).dims (Fin.natAdd (d + a) r))),
        Z.entry ((CoordObj.relabelIdxEquiv f2 Z.dims).symm
          (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b)) *
          ∏ r : Fin b, ξ r (idx_b r) =
      ∑ idx_b' : (∀ r : Fin b, Fin (Z.dims (Fin.natAdd d r))),
        Z.entry (Fin.addCases (motive := fun s => Fin (Z.dims s))
          ((CoordObj.relabelIdxEquiv (Fin.castAdd a) (CoordObj.close Z η).dims).symm (fun s => eMode s (idx_da s)))
          idx_b') * ∏ r : Fin b, η r (idx_b' r)
    have hf2L : ∀ i : Fin d, f2 (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd a i) := fun i => Fin.addCases_left i
    have hf2R : ∀ r : Fin b, f2 (Fin.natAdd d r) = Fin.natAdd (d + a) r := fun r => Fin.addCases_right r
    refine Fintype.sum_equiv (Equiv.piCongrRight eR) _ _ fun idx_b => ?_
    congr 1
    · congr 1; funext s
      refine Fin.addCases (motive := fun s =>
        (CoordObj.relabelIdxEquiv f2 Z.dims).symm (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b) s =
        Fin.addCases (motive := fun s => Fin (Z.dims s))
          ((CoordObj.relabelIdxEquiv (Fin.castAdd a) (CoordObj.close Z η).dims).symm (fun s => eMode s (idx_da s)))
          (Equiv.piCongrRight eR idx_b) s)
        (fun i => by
          have hgen : ∀ (j : Fin (d + a + b)) (hj : f2 (Fin.castAdd b i) = j),
              (CoordObj.relabelIdxEquiv f2 Z.dims).symm
                (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b) (Fin.castAdd b i) =
              ((CoordObj.fiberEquiv f2 Z.dims j).symm
                (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b j))
                ⟨Fin.castAdd b i, hj⟩ := by rintro _ rfl; rfl
          rw [hgen (Fin.castAdd b (Fin.castAdd a i)) (hf2L i), Fin.addCases_left, Fin.addCases_left]
          change ((CoordObj.fiberEquiv f2 Z.dims (Fin.castAdd b (Fin.castAdd a i))).symm
              (idx_da (Fin.castAdd a i))) ⟨Fin.castAdd b i, hf2L i⟩ =
            ((CoordObj.fiberEquiv (Fin.castAdd a) (CoordObj.close Z η).dims (Fin.castAdd a i)).symm
              (eMode (Fin.castAdd a i) (idx_da (Fin.castAdd a i)))) ⟨i, rfl⟩
          have heModeL : eMode (Fin.castAdd a i) = eL i := Fin.addCases_left i
          rw [heModeL]
          dsimp only [eL, Equiv.coe_fn_mk]
          rw [Equiv.symm_apply_apply]
          rfl)
        (fun r => by
          have hgen : ∀ (j : Fin (d + a + b)) (hj : f2 (Fin.natAdd d r) = j),
              (CoordObj.relabelIdxEquiv f2 Z.dims).symm
                (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b) (Fin.natAdd d r) =
              ((CoordObj.fiberEquiv f2 Z.dims j).symm
                (Fin.addCases (motive := fun s => Fin ((CoordObj.relabel f2 Z).dims s)) idx_da idx_b j))
                ⟨Fin.natAdd d r, hj⟩ := by rintro _ rfl; rfl
          rw [hgen (Fin.natAdd (d + a) r) (hf2R r), Fin.addCases_right, Fin.addCases_right]
          rfl) s
    · refine Finset.prod_congr rfl fun r _ => ?_
      simp [η]
  -- Now invoke `exists_valued_extension_family` on `P1`!
  let ι := { X : CoordObj K (d + b) // X.NeZero }
  obtain ⟨Q, hExt, hle⟩ := P1.exists_valued_extension_family hD (by omega) (m := b) (ι := ι)
    (fun i => CoordObj.relabel f2 i.1) (fun i => P2.val i.1) (fun i => CoordObj.relabel_neZero f2 i.2) (by
    intro q _ idx
    let Z_b := CoordObj.kronFold q (fun r => (idx r).1)
    let Z_ab := CoordObj.kronFold q (fun r => CoordObj.relabel f2 (idx r).1)
    have hZ_b : Z_b.NeZero := kronFold_neZero fun r => (idx r).2
    have hZ_ab : Z_ab.NeZero := kronFold_neZero fun r => CoordObj.relabel_neZero f2 (idx r).2
    -- `Z_ab ≅_O relabel f2 Z_b`
    have hfold_rel : ∀ {t : ℕ} (g : Fin t → CoordObj K (d + b)),
        CoordObj.OIso V.O (CoordObj.kronFold t (fun r => CoordObj.relabel f2 (g r)))
          (CoordObj.relabel f2 (CoordObj.kronFold t g)) := by
      intro t g; induction t with
      | zero =>
        rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
        refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
          (fun s =>
            { toFun := fun _ => ⟨0, by simp⟩
              invFun := fun _ => 0
              left_inv := fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm
              right_inv := fun j => Fin.ext (by have hlt : j.1 < 1 := (by simpa using j.2); dsimp only []; omega) })
          (fun _ => rfl)
      | succ t iht =>
        rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
        exact oIso_trans (V := V) (oIso_kron (V := V) (iht fun r => g r.castSucc) (oIso_refl (V := V) _))
          (oIso_symm (V := V) (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f2
            (CoordObj.kronFold t fun r => g r.castSucc) (g (Fin.last t))))
    rw [P1.betaVal_congr_oIso hD (by omega) hZ_ab (CoordObj.relabel_neZero f2 hZ_b) (hfold_rel _)]
    refine csSup_le (P1.betaVal_set_nonempty (CoordObj.relabel_neZero f2 hZ_b)) ?_
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_rel : ∀ k : ℕ, CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.relabel f2 Z_b) k)
        (CoordObj.relabel f2 (CoordObj.kronPow Z_b k)) := by
      intro k; induction k with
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
              right_inv := fun j => Fin.ext (by have hlt : j.1 < 1 := (by simpa using j.2); dsimp only []; omega) })
          (fun _ => rfl)
      | succ k ihk =>
        change CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow (CoordObj.relabel f2 Z_b) k) (CoordObj.relabel f2 Z_b))
          (CoordObj.relabel f2 (CoordObj.kron (CoordObj.kronPow Z_b k) Z_b))
        exact oIso_trans (V := V) (oIso_kron (V := V) ihk (oIso_refl (V := V) _))
          (oIso_symm (V := V) (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f2 (CoordObj.kronPow Z_b k) Z_b))
    obtain ⟨ξ', hξ'O, hcl_R⟩ := CoordObj.oRestrict_close V.zero_mem_O
      (fun _ ha _ hb => V.add_mem_O ha hb) (fun _ ha _ hb => V.mul_mem_O ha hb) (hpow_rel n).1 ξ hξO
    obtain ⟨η, hηO, hcl_iso⟩ := hclose_f2 (CoordObj.kronPow Z_b n) ξ' hξ'O
    have hR : CoordObj.ORestrict V.O (CoordObj.close (CoordObj.kronPow (CoordObj.relabel f2 Z_b) n) ξ)
        (CoordObj.relabel (Fin.castAdd a) (CoordObj.close (CoordObj.kronPow Z_b n) η)) :=
      CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
        (fun _ ha _ hb => V.mul_mem_O ha hb) hcl_R hcl_iso.1
    have hrelW_ne := neZero_of_oRestrict (V := V) hcl_ne hR
    have hW_ne : (CoordObj.close (CoordObj.kronPow Z_b n) η).NeZero := by
      obtain ⟨idx, hidx⟩ := hrelW_ne
      exact ⟨(CoordObj.relabelIdxEquiv (Fin.castAdd a) _).symm idx, hidx⟩
    have hchain : P1.val (CoordObj.close (CoordObj.kronPow (CoordObj.relabel f2 Z_b) n) ξ) ≤
        (n : ℝ) * ∑ r : Fin q, P2.val (idx r).1 := by
      calc P1.val (CoordObj.close (CoordObj.kronPow (CoordObj.relabel f2 Z_b) n) ξ)
          ≤ P1.val (CoordObj.relabel (Fin.castAdd a) (CoordObj.close (CoordObj.kronPow Z_b n) η)) := P1.mono hcl_ne hR
        _ = P.val (CoordObj.close (CoordObj.kronPow Z_b n) η) := h1 _ hW_ne
        _ = P2.val (CoordObj.relabel (Fin.castAdd b) (CoordObj.close (CoordObj.kronPow Z_b n) η)) := (h2 _ hW_ne).symm
        _ ≤ P2.val (CoordObj.kronPow Z_b n) := P2.mono (CoordObj.relabel_neZero _ hW_ne)
              (CoordObj.oRestrict_relabel_castAdd_close V.zero_mem_O V.one_mem_O (CoordObj.kronPow Z_b n) η hηO)
        _ = (n : ℝ) * P2.val Z_b := P2.val_kronPow hZ_b n
        _ = (n : ℝ) * ∑ r : Fin q, P2.val (idx r).1 := by rw [P2.val_kronFold fun r => (idx r).2]
    exact (div_le_iff₀ hn_pos).mpr (by linarith))
  exact ⟨Q, hExt, fun X hX => hle ⟨X, hX⟩⟩

end ValuedPrice


/-! ## Bridge from `CoordObj.relabel` to term-mode `padRight` / `padMid` -/

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ}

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

private lemma oIso_relabel_f2_padMid {d a b : ℕ} (X : CoordObj K (d + b)) :
    let f2 : Fin (d + b) → Fin (d + a + b) :=
      Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
    let dims_m : Fin (d + a + b) → ℕ :=
      Fin.addCases (Fin.addCases (fun i => X.dims (Fin.castAdd b i)) (fun _ => 1))
        (fun j => X.dims (Fin.natAdd d j))
    let ent_m : (∀ s : Fin (d + a + b), Fin (dims_m s)) → K :=
      fun idx =>
        X.entry (Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
            (idx (Fin.castAdd b (Fin.castAdd a i))))
          (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d + a) j))))
    CoordObj.OIso V.O (CoordObj.relabel f2 X) ⟨dims_m, ent_m⟩ := by
  intro f2 dims_m ent_m
  have hf2_inj : Function.Injective f2 := by
    intro x y hxy
    refine Fin.addCases (motive := fun x => f2 x = f2 y → x = y) (fun i => ?_) (fun j => ?_) x hxy
    · refine Fin.addCases (motive := fun y => f2 (Fin.castAdd b i) = f2 y → Fin.castAdd b i = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.castAdd b) (Fin.ext this)
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
    · refine Fin.addCases (motive := fun y => f2 (Fin.natAdd d j) = f2 y → Fin.natAdd d j = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
      · intro h; simp only [f2, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.natAdd d) (Fin.ext (by omega))
  let e_fib (s : Fin (d + a + b)) : (∀ k : { k : Fin (d + b) // f2 k = s }, Fin (X.dims k.1)) ≃ Fin (dims_m s) :=
    Fin.addCases (motive := fun s => (∀ k : { k : Fin (d + b) // f2 k = s }, Fin (X.dims k.1)) ≃ Fin (dims_m s))
      (fun u =>
        Fin.addCases (motive := fun u =>
            (∀ k : { k : Fin (d + b) // f2 k = Fin.castAdd b u }, Fin (X.dims k.1)) ≃ Fin (dims_m (Fin.castAdd b u)))
          (fun i =>
            { toFun := fun g =>
                Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_left])
                  (g ⟨Fin.castAdd b i, by simp [f2]⟩)
              invFun := fun y k =>
                Fin.cast (by
                  have hk' : k.1 = Fin.castAdd b i := hf2_inj (k.2.trans (by simp [f2] : f2 (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd a i)).symm)
                  rw [hk']; dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_left]) y
              left_inv := fun g => funext fun ⟨k, hk⟩ => by
                have hk' : k = Fin.castAdd b i := hf2_inj (hk.trans (by simp [f2] : f2 (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd a i)).symm)
                subst hk'; exact Fin.ext rfl
              right_inv := fun y => Fin.ext rfl })
          (fun r =>
            { toFun := fun _ =>
                Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_right]) (0 : Fin 1)
              invFun := fun _ ⟨k, hk⟩ => False.elim (by
                refine Fin.addCases (motive := fun k => f2 k = Fin.castAdd b (Fin.natAdd d r) → False)
                  (fun i h => by simp only [f2, Fin.addCases_left] at h; have := congrArg Fin.val h; simp at this; omega)
                  (fun j h => by simp only [f2, Fin.addCases_right] at h; have := congrArg Fin.val h; simp at this; omega) k hk)
              left_inv := fun g => funext fun ⟨k, hk⟩ => False.elim (by
                refine Fin.addCases (motive := fun k => f2 k = Fin.castAdd b (Fin.natAdd d r) → False)
                  (fun i h => by simp only [f2, Fin.addCases_left] at h; have := congrArg Fin.val h; simp at this; omega)
                  (fun j h => by simp only [f2, Fin.addCases_right] at h; have := congrArg Fin.val h; simp at this; omega) k hk)
              right_inv := fun y => by
                apply Fin.ext
                have hlt : y.1 < 1 := by simpa [dims_m, Fin.addCases_left, Fin.addCases_right] using y.2
                simp [Nat.lt_one_iff.mp hlt] })
          u)
      (fun j =>
        { toFun := fun g => Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_right]) (g ⟨Fin.natAdd d j, by simp [f2]⟩)
          invFun := fun y k =>
            Fin.cast (by
              have hk' : k.1 = Fin.natAdd d j := hf2_inj (k.2.trans (by simp [f2] : f2 (Fin.natAdd d j) = Fin.natAdd (d + a) j).symm)
              rw [hk']; dsimp only [dims_m]; rw [Fin.addCases_right]) y
          left_inv := fun g => funext fun ⟨k, hk⟩ => by
            have hk' : k = Fin.natAdd d j := hf2_inj (hk.trans (by simp [f2] : f2 (Fin.natAdd d j) = Fin.natAdd (d + a) j).symm)
            subst hk'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      s
  let e (s : Fin (d + a + b)) : Fin ((CoordObj.relabel f2 X).dims s) ≃ Fin (dims_m s) :=
    (CoordObj.fiberEquiv f2 X.dims s).symm.trans (e_fib s)
  refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e (fun idx => ?_)
  change X.entry ((CoordObj.relabelIdxEquiv f2 X.dims).symm idx) = _
  congr 1; funext s
  have hfib_eq : ∀ (x : Fin (d + b)) (y : Fin (d + a + b)) (hxy : f2 x = y),
      ((CoordObj.fiberEquiv f2 X.dims (f2 x)).symm (idx (f2 x)) ⟨x, rfl⟩).1 =
        ((CoordObj.fiberEquiv f2 X.dims y).symm (idx y) ⟨x, hxy⟩).1 := fun x y hxy => by
    subst hxy; rfl
  refine Fin.addCases (motive := fun s =>
      (CoordObj.relabelIdxEquiv f2 X.dims).symm idx s =
        Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
            (e (Fin.castAdd b (Fin.castAdd a i)) (idx (Fin.castAdd b (Fin.castAdd a i)))))
          (fun j => Fin.cast (Fin.addCases_right j) (e (Fin.natAdd (d + a) j) (idx (Fin.natAdd (d + a) j)))) s)
    (fun i => ?_) (fun j => ?_) s
  · rw [Fin.addCases_left]
    apply Fin.ext
    change ((CoordObj.fiberEquiv f2 X.dims (f2 (Fin.castAdd b i))).symm (idx (f2 (Fin.castAdd b i))) ⟨Fin.castAdd b i, rfl⟩).1 =
      (e (Fin.castAdd b (Fin.castAdd a i)) (idx (Fin.castAdd b (Fin.castAdd a i)))).1
    dsimp only [e, Equiv.trans_apply, e_fib]
    rw [Fin.addCases_left, Fin.addCases_left]
    exact hfib_eq (Fin.castAdd b i) (Fin.castAdd b (Fin.castAdd a i)) (by simp [f2])
  · rw [Fin.addCases_right]
    apply Fin.ext
    change ((CoordObj.fiberEquiv f2 X.dims (f2 (Fin.natAdd d j))).symm (idx (f2 (Fin.natAdd d j))) ⟨Fin.natAdd d j, rfl⟩).1 =
      (e (Fin.natAdd (d + a) j) (idx (Fin.natAdd (d + a) j))).1
    dsimp only [e, Equiv.trans_apply, e_fib]
    rw [Fin.addCases_right]
    exact hfib_eq (Fin.natAdd d j) (Fin.natAdd (d + a) j) (by simp [f2])

end ValuedPrice

end SimpleOmega94.FrozenValuedExt

theorem solution :
    ∀ (K : Type) [Field K]
      (ν : K → WithTop ℚ)
      (_hν_zero : ν 0 = ⊤)
      (_hν_eq_top : ∀ x : K, ν x = ⊤ ↔ x = 0)
      (_hν_mul : ∀ x y : K, ν (x * y) = ν x + ν y)
      (_hν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y))
      (_hν_neg : ∀ x : K, ν (-x) = ν x)
      (tPow : ℚ → K)
      (_hν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q)
      (D : ℝ) (_hD : 0 < D) {d : ℕ} (_hd : 0 < d),
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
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
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let ExtendsVal {d' m : ℕ}
          (p : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p n c
      let padMidDims {d' a b : ℕ} (n : Fin (d' + b) → ℕ) : Fin (d' + a + b) → ℕ :=
        Fin.addCases (Fin.addCases (fun i => n (Fin.castAdd b i)) (fun _ => 1))
          (fun j => n (Fin.natAdd d' j))
      let padMidEntry {d' a b : ℕ} {n : Fin (d' + b) → ℕ} (c : (∀ s : Fin (d' + b), Fin (n s)) → K) :
          (∀ s : Fin (d' + a + b), Fin (padMidDims (a := a) n s)) → K :=
        fun idx =>
          c (Fin.addCases (motive := fun s => Fin (n s))
            (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
              (idx (Fin.castAdd b (Fin.castAdd a i))))
            (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d' + a) j))))
      let betaVal {d' m : ℕ}
          (p : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      ∀ (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        IsValPrice p →
        -- (1) Attainment of `betaVal`
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s, Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) →
          ∃ q : ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧ q dims c = betaVal p dims c) ∧
        -- (2) Nonnegative combination domination
        (∀ (m k : ℕ) (w : Fin k → ℝ)
            (q_e : Fin k → ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ),
          (∀ e : Fin k, 0 ≤ w e) →
          (∀ e : Fin k, IsValPrice (q_e e)) →
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
            p n c ≤ ∑ e : Fin k, w e * q_e e (padRightDims n) (padRightEntry c)) →
          ∃ q : ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧
            ∀ (n : Fin (d + m) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
              q n c ≤ ∑ e : Fin k, w e * q_e e n c) ∧
        -- (3) Amalgamation
        (∀ (a b : ℕ)
            (q₁ : ∀ (n : Fin (d + a) → ℕ), ((∀ s : Fin (d + a), Fin (n s)) → K) → ℝ)
            (q₂ : ∀ (n : Fin (d + b) → ℕ), ((∀ s : Fin (d + b), Fin (n s)) → K) → ℝ),
          IsValPrice q₁ → IsValPrice q₂ → ExtendsVal p q₁ → ExtendsVal p q₂ →
          ∃ q : ∀ (n : Fin (d + a + b) → ℕ), ((∀ s : Fin (d + a + b), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal q₁ q ∧
            ∀ (n : Fin (d + b) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
              q (padMidDims (a := a) n) (padMidEntry (a := a) c) ≤ q₂ n c) := by
  intro K _ ν hν_zero hν_eq_top hν_mul hν_add hν_neg tPow hν_tPow D hD d hd
  let V : SimpleOmega94.FrozenValuedExt.VField K :=
    ⟨ν, tPow, hν_zero, hν_eq_top, hν_mul, hν_add, hν_neg, hν_tPow⟩
  let toVP {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ)
      (hq : (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ V.O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          q n₁ c₁ ≤ q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s * n₂ s) (SimpleOmega94.FrozenValuedExt.CoordObj.kronCoord c₁ c₂) = q n₁ c₁ + q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s + n₂ s) (SimpleOmega94.FrozenValuedExt.CoordObj.addCoord c₁ c₂) =
            D * Real.log (Real.exp (q n₁ c₁ / D) + Real.exp (q n₂ c₂ / D))) ∧
        (∀ r : ℕ, 0 < r → q (fun _ => r) (SimpleOmega94.FrozenValuedExt.CoordObj.diagCoord r) = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          q n (fun idx => a * c idx) = q n c - (r : ℝ))) :
      SimpleOmega94.FrozenValuedExt.ValuedPrice V D k :=
    { val := fun X => q X.dims X.entry
      mono := fun hX hR => hq.1 _ _ _ _ hX hR
      kron_add := fun hX hY => hq.2.1 _ _ _ _ hX hY
      direct_add := fun hX hY => hq.2.2.1 _ _ _ _ hX hY
      diag_val := fun r hr => hq.2.2.2.1 r hr
      smul_val := fun a r hr {_} hX => hq.2.2.2.2 a r hr _ _ hX }
  have fromVP : ∀ {k : ℕ} (Q : SimpleOmega94.FrozenValuedExt.ValuedPrice V D k),
      (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ V.O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          Q.val ⟨n₁, c₁⟩ ≤ Q.val ⟨n₂, c₂⟩) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          Q.val ⟨fun s => n₁ s * n₂ s, SimpleOmega94.FrozenValuedExt.CoordObj.kronCoord c₁ c₂⟩ =
            Q.val ⟨n₁, c₁⟩ + Q.val ⟨n₂, c₂⟩) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          Q.val ⟨fun s => n₁ s + n₂ s, SimpleOmega94.FrozenValuedExt.CoordObj.addCoord c₁ c₂⟩ =
            D * Real.log (Real.exp (Q.val ⟨n₁, c₁⟩ / D) + Real.exp (Q.val ⟨n₂, c₂⟩ / D))) ∧
        (∀ r : ℕ, 0 < r → Q.val ⟨fun _ => r, SimpleOmega94.FrozenValuedExt.CoordObj.diagCoord r⟩ = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          Q.val ⟨n, fun idx => a * c idx⟩ = Q.val ⟨n, c⟩ - (r : ℝ)) := fun Q =>
    ⟨fun _ _ _ _ hX hR => Q.mono hX hR,
     fun n₁ n₂ c₁ c₂ hX hY => Q.kron_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun n₁ n₂ c₁ c₂ hX hY => Q.direct_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun r hr => Q.diag_val r hr,
     fun a r hr n c hX => Q.smul_val a r hr (X := ⟨n, c⟩) hX⟩
  have hpadR_eq : ∀ {d' m : ℕ} (Q : SimpleOmega94.FrozenValuedExt.ValuedPrice V D (d' + m))
      (X : SimpleOmega94.FrozenValuedExt.CoordObj K d'), X.NeZero →
      Q.val ⟨Fin.addCases X.dims (fun _ => 1),
        fun idx => X.entry (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))⟩ =
      Q.val (SimpleOmega94.FrozenValuedExt.CoordObj.relabel (Fin.castAdd m) X) := fun {d' m} Q X hX => by
    have ho := SimpleOmega94.FrozenValuedExt.ValuedPrice.oIso_relabel_castAdd_padRight (V := V) (m := m) X
    have hne : (⟨Fin.addCases X.dims (fun _ => 1),
        fun idx => X.entry (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))⟩ :
        SimpleOmega94.FrozenValuedExt.CoordObj K (d' + m)).NeZero :=
      SimpleOmega94.FrozenValuedExt.ValuedPrice.neZero_of_oRestrict (V := V)
        (SimpleOmega94.FrozenValuedExt.CoordObj.relabel_neZero (Fin.castAdd m) hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenValuedExt.CoordObj.relabel_neZero (Fin.castAdd m) hX) hne ho).symm
  have hpadM_eq : ∀ {d' a b : ℕ} (Q : SimpleOmega94.FrozenValuedExt.ValuedPrice V D (d' + a + b))
      (X : SimpleOmega94.FrozenValuedExt.CoordObj K (d' + b)), X.NeZero →
      let f2 : Fin (d' + b) → Fin (d' + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d' + a) j)
      Q.val ⟨Fin.addCases (Fin.addCases (fun i => X.dims (Fin.castAdd b i)) (fun _ => 1))
          (fun j => X.dims (Fin.natAdd d' j)),
        fun idx => X.entry (Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
            (idx (Fin.castAdd b (Fin.castAdd a i))))
          (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d' + a) j))))⟩ =
      Q.val (SimpleOmega94.FrozenValuedExt.CoordObj.relabel f2 X) := fun {d' a b} Q X hX => by
    have ho := SimpleOmega94.FrozenValuedExt.ValuedPrice.oIso_relabel_f2_padMid (V := V) (a := a) X
    have hne := SimpleOmega94.FrozenValuedExt.ValuedPrice.neZero_of_oRestrict (V := V)
      (SimpleOmega94.FrozenValuedExt.CoordObj.relabel_neZero _ hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenValuedExt.CoordObj.relabel_neZero _ hX) hne ho).symm
  dsimp only
  intro p hp
  let P : SimpleOmega94.FrozenValuedExt.ValuedPrice V D d := toVP p hp
  refine ⟨?_, ?_, ?_⟩
  · intro m dims c hc
    obtain ⟨Q, hExt, hAtt⟩ := P.exists_valued_extension_attaining_beta hD hd (⟨dims, c⟩ : _) hc
    refine ⟨fun n e => Q.val ⟨n, e⟩, fromVP Q, fun n e he => ?_, hAtt⟩
    dsimp only; rw [hpadR_eq Q ⟨n, e⟩ he]; exact hExt ⟨n, e⟩ he
  · intro m k w q_e hw hq_e hdom
    let P_e : Fin k → SimpleOmega94.FrozenValuedExt.ValuedPrice V D (d + m) :=
      fun e => toVP (q_e e) (hq_e e)
    obtain ⟨Q, hExt, hle⟩ := P.exists_valued_convex_comb hD hd w P_e hw (fun X hX => by
      have h1 := hdom X.dims X.entry hX
      refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      congr 1; exact hpadR_eq (P_e e) X hX)
    refine ⟨fun n e => Q.val ⟨n, e⟩, fromVP Q, fun n e he => ?_, fun n e he => hle ⟨n, e⟩ he⟩
    dsimp only; rw [hpadR_eq Q ⟨n, e⟩ he]; exact hExt ⟨n, e⟩ he
  · intro a b q₁ q₂ hq₁ hq₂ he1 he2
    let P₁ : SimpleOmega94.FrozenValuedExt.ValuedPrice V D (d + a) := toVP q₁ hq₁
    let P₂ : SimpleOmega94.FrozenValuedExt.ValuedPrice V D (d + b) := toVP q₂ hq₂
    have hE1 : P.Extends P₁ := fun X hX => by rw [← hpadR_eq P₁ X hX]; exact he1 X.dims X.entry hX
    have hE2 : P.Extends P₂ := fun X hX => by rw [← hpadR_eq P₂ X hX]; exact he2 X.dims X.entry hX
    obtain ⟨Q, hExt1, hle2⟩ := P.exists_valued_amalgamation hD hd P₁ P₂ hE1 hE2
    refine ⟨fun n e => Q.val ⟨n, e⟩, fromVP Q, fun n e he => ?_, fun n e he => ?_⟩
    · dsimp only; rw [hpadR_eq Q ⟨n, e⟩ he]; exact hExt1 ⟨n, e⟩ he
    · dsimp only; rw [hpadM_eq Q ⟨n, e⟩ he]; exact hle2 ⟨n, e⟩ he
