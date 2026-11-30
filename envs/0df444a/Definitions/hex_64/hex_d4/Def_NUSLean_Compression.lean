-- Prove2me | Definitions.hex_64.hex_d4.Def_NUSLean_Compression
-- name    : NUSLean_Compression
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T03:16:59.696776+00:00
-- url     : https://prove2.me/theorems/64d49fc3-a5d0-5ae7-9c80-add1b7e3a71c
-- title:
--   Compression
-- statement:
--   Definitions and structural lemmas for Compression, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply


set_option autoImplicit false
namespace NUS
open MinimalNUS
def departingLive {V : Type*} [DecidableEq V] (i j : V) (ν : Multiset V) : V → ℤ :=
  Pi.single i 1 + Pi.single j 1 - fun v => (ν.count v : ℤ)
def IsUnitRelation {V : Type*} [DecidableEq V] (w : V → ℤ) : Prop :=
  (∃ a, w = Pi.single a 1) ∨
  (∃ a b, a ≠ b ∧ w = Pi.single a 1 - Pi.single b 1) ∨
  (∃ a, w = -(Pi.single a 1)) ∨
  ∃ a b, a ≠ b ∧ w = -(Pi.single a 1 - Pi.single b 1)
def IsEasyDeparture {V : Type*} (i j : V) (ν : Multiset V) : Prop :=
  i ∉ ν ∧ j ∉ ν ∧ ν.card ≤ 1
def IsProperDeparture {V : Type*} (i j : V) (ν : Multiset V) : Prop :=
  i ∉ ν ∧ j ∉ ν ∧ ν.card = 2
structure LiveBlocks (n : ℕ) (V : Type*) where
  block : V → Finset (Fin n)
  owner : Fin n → Option V
  mem_block_iff : ∀ a v, a ∈ block v ↔ owner a = some v
  nonempty : ∀ v, (block v).Nonempty
noncomputable def LiveBlocks.heavy {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (L : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => L ≤ (B.block v).card
def LiveBlocks.mass {n : ℕ} {V : Type*} [Fintype V]
    (B : LiveBlocks n V) : ℕ := ∑ v, (B.block v).card
def liveLabels {n : ℕ} {V : Type*} (B : LiveBlocks n V) : Sym2 (Fin n) → Multiset V :=
  Sym2.lift ⟨fun a b => (B.owner a).toList + (B.owner b).toList, by
    intro a b
    exact add_comm _ _⟩
structure CompressionState {p n : ℕ} (S : MinimalNUS p n) (P : S.Pairing)
    (C V : Type*) [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] where
  Q : Submodule ℤ (Fin n → ℤ)
  le_colLat : Q ≤ S.colLat P
  primitive : ∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q
  basis : Module.Basis (Sum C V) ℤ ((Fin n → ℤ) ⧸ Q)
  blocks : LiveBlocks n V
  live_coord : ∀ a v,
    basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) =
      if blocks.owner a = some v then 1 else 0
namespace CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
noncomputable def projectedRow (st : CompressionState S P C V) (t : Sym2 (Fin n)) : Sum C V → ℤ :=
  st.basis.repr (Submodule.Quotient.mk (S.rho P t))
def CoreBound (st : CompressionState S P C V) (M : ℤ) : Prop :=
  ∀ a : Fin n,
    ∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)| ≤ M
end CompressionState
def initialLiveBlocks (n : ℕ) : LiveBlocks n (Fin n) where
  block i := {i}
  owner a := some a
  mem_block_iff a i := by simp
  nonempty i := ⟨i, by simp⟩
noncomputable def initialCompressionState {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) : CompressionState S P Empty (Fin n) := by
  let e : (Fin n → ℤ) ≃ₗ[ℤ] ((Fin n → ℤ) ⧸ (⊥ : Submodule ℤ (Fin n → ℤ))) :=
    LinearEquiv.ofBijective (⊥ : Submodule ℤ (Fin n → ℤ)).mkQ
      ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ], Submodule.mkQ_surjective _⟩
  let b₀ : Module.Basis (Fin n) ℤ ((Fin n → ℤ) ⧸ (⊥ : Submodule ℤ (Fin n → ℤ))) :=
    (Pi.basisFun ℤ (Fin n)).map e
  let b : Module.Basis (Sum Empty (Fin n)) ℤ
      ((Fin n → ℤ) ⧸ (⊥ : Submodule ℤ (Fin n → ℤ))) :=
    b₀.reindex (Equiv.emptySum Empty (Fin n)).symm
  refine
    { Q := ⊥
      le_colLat := bot_le
      primitive := ?_
      basis := b
      blocks := initialLiveBlocks n
      live_coord := ?_ }
  · intro v c hc hcv
    simpa only [Submodule.mem_bot] using (smul_eq_zero.mp hcv).resolve_left hc
  · intro a v
    have he : e.symm (Submodule.Quotient.mk (Pi.single a 1)) = Pi.single a 1 := by
      rw [e.symm_apply_eq]
      rfl
    simp only [b, Module.Basis.repr_reindex_apply,
      b₀, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, he,
      initialLiveBlocks]
    simp [Pi.single_apply, eq_comm]
def promoteOwner {V : Type*} [DecidableEq V] (T : Finset V) :
    Option V → Option {v : V // v ∉ T}
  | none => none
  | some v => if hv : v ∈ T then none else some ⟨v, hv⟩
@[simp] theorem promoteOwner_eq_some_iff {V : Type*} [DecidableEq V]
    (T : Finset V) (o : Option V) (v : {v : V // v ∉ T}) :
    promoteOwner T o = some v ↔ o = some v.1 := by
  rcases o with _ | w
  · simp [promoteOwner]
  · by_cases hw : w ∈ T
    · have hwv : w ≠ v.1 := by
        intro h
        subst w
        exact v.2 hw
      simp [promoteOwner, hw, hwv]
    · simp [promoteOwner, hw, Subtype.ext_iff]
def LiveBlocks.promote {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (B : LiveBlocks n V) (T : Finset V) : LiveBlocks n {v : V // v ∉ T} where
  block v := B.block v.1
  owner a := promoteOwner T (B.owner a)
  mem_block_iff a v := by
    rw [B.mem_block_iff, promoteOwner_eq_some_iff]
  nonempty v := B.nonempty v.1
def promoteIndexEquiv {C V : Type*} [DecidableEq V] (T : Finset V) :
    Sum (Sum C {v : V // v ∈ T}) {v : V // v ∉ T} ≃ Sum C V where
  toFun
    | Sum.inl (Sum.inl c) => Sum.inl c
    | Sum.inl (Sum.inr v) => Sum.inr v.1
    | Sum.inr v => Sum.inr v.1
  invFun
    | Sum.inl c => Sum.inl (Sum.inl c)
    | Sum.inr v => if hv : v ∈ T then Sum.inl (Sum.inr ⟨v, hv⟩) else Sum.inr ⟨v, hv⟩
  left_inv x := by
    rcases x with (c | v) | v
    · rfl
    · simp [v.2]
    · simp [v.2]
  right_inv x := by
    rcases x with c | v
    · rfl
    · by_cases hv : v ∈ T <;> simp [hv]
noncomputable def CompressionState.promote {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) (T : Finset V) :
    CompressionState S P (Sum C {v : V // v ∈ T}) {v : V // v ∉ T} where
  Q := st.Q
  le_colLat := st.le_colLat
  primitive := st.primitive
  basis := st.basis.reindex (promoteIndexEquiv T).symm
  blocks := st.blocks.promote T
  live_coord a v := by
    rw [Module.Basis.repr_reindex_apply]
    change st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr (v : V)) = _
    rw [st.live_coord]
    have hp : (st.blocks.promote T).owner a = some v ↔
        st.blocks.owner a = some v.1 := promoteOwner_eq_some_iff T _ v
    by_cases h : st.blocks.owner a = some v.1
    · simp [h, hp.mpr h]
    · have h' : (st.blocks.promote T).owner a ≠ some v := fun h' => h (hp.mp h')
      simp [h, h']
@[simp] theorem CompressionState.promote_old_core_coord {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (a : Fin n) (c : C) :
    (st.promote T).basis.repr (Submodule.Quotient.mk (Pi.single a 1))
        (Sum.inl (Sum.inl c)) =
      st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c) := by
  rw [CompressionState.promote, Module.Basis.repr_reindex_apply]
  rfl
@[simp] theorem CompressionState.promote_new_core_coord {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (a : Fin n) (v : {v : V // v ∈ T}) :
    (st.promote T).basis.repr (Submodule.Quotient.mk (Pi.single a 1))
        (Sum.inl (Sum.inr v)) =
      if st.blocks.owner a = some v.1 then 1 else 0 := by
  rw [CompressionState.promote, Module.Basis.repr_reindex_apply]
  change st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr (v : V)) = _
  exact st.live_coord a v.1
@[simp] theorem CompressionState.promote_old_core_coord_row {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (r : Fin n → ℤ) (c : C) :
    (st.promote T).basis.repr (Submodule.Quotient.mk r)
        (Sum.inl (Sum.inl c)) =
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c) := by
  rw [CompressionState.promote, Module.Basis.repr_reindex_apply]
  rfl
@[simp] theorem CompressionState.promote_new_core_coord_row {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (r : Fin n → ℤ)
    (v : {v : V // v ∈ T}) :
    (st.promote T).basis.repr (Submodule.Quotient.mk r)
        (Sum.inl (Sum.inr v)) =
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v.1) := by
  rw [CompressionState.promote, Module.Basis.repr_reindex_apply]
  rfl
@[simp] theorem CompressionState.promote_live_coord_row {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (r : Fin n → ℤ)
    (v : {v : V // v ∉ T}) :
    (st.promote T).basis.repr (Submodule.Quotient.mk r) (Sum.inr v) =
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v.1) := by
  rw [CompressionState.promote, Module.Basis.repr_reindex_apply]
  rfl
def unitElim {C V : Type*} [DecidableEq V] (v : V) (y : Sum C V → ℤ) :
    (Sum C V → ℤ) →ₗ[ℤ] (Sum C {u : V // u ≠ v} → ℤ) where
  toFun z
    | Sum.inl c => z (Sum.inl c) - z (Sum.inr v) * y (Sum.inl c)
    | Sum.inr u => z (Sum.inr u.1) - z (Sum.inr v) * y (Sum.inr u.1)
  map_add' z z' := by
    funext i
    rcases i with c | u <;> simp <;> ring
  map_smul' k z := by
    funext i
    rcases i with c | u <;> simp <;> ring
@[simp] theorem unitElim_apply_left {C V : Type*} [DecidableEq V]
    (v : V) (y z : Sum C V → ℤ) (c : C) :
    unitElim v y z (Sum.inl c) =
      z (Sum.inl c) - z (Sum.inr v) * y (Sum.inl c) := rfl
@[simp] theorem unitElim_apply_right {C V : Type*} [DecidableEq V]
    (v : V) (y z : Sum C V → ℤ) (u : {u : V // u ≠ v}) :
    unitElim v y z (Sum.inr u) =
      z (Sum.inr u.1) - z (Sum.inr v) * y (Sum.inr u.1) := rfl
theorem unitElim_surjective {C V : Type*} [DecidableEq V] (v : V)
    (y : Sum C V → ℤ) : Function.Surjective (unitElim v y) := by
  intro x
  let z : Sum C V → ℤ := fun i => match i with
    | Sum.inl c => x (Sum.inl c)
    | Sum.inr u => if h : u = v then 0 else x (Sum.inr ⟨u, h⟩)
  refine ⟨z, ?_⟩
  funext i
  rcases i with c | u
  · simp [unitElim, z]
  · simp [unitElim, z, u.2]
theorem ker_unitElim {C V : Type*} [DecidableEq V] (v : V) (y : Sum C V → ℤ)
    (hy : y (Sum.inr v) = 1) :
    LinearMap.ker (unitElim v y) = Submodule.span ℤ {y} := by
  ext z
  constructor
  · intro hz
    rw [LinearMap.mem_ker] at hz
    rw [Submodule.mem_span_singleton]
    refine ⟨z (Sum.inr v), ?_⟩
    funext i
    rcases i with c | u
    · have h := congrFun hz (Sum.inl c)
      simp only [unitElim_apply_left, Pi.zero_apply] at h
      change z (Sum.inr v) * y (Sum.inl c) = z (Sum.inl c)
      linarith
    · by_cases huv : u = v
      · subst u
        simp [hy, Pi.smul_apply]
      · have h := congrFun hz (Sum.inr (⟨u, huv⟩ : {u : V // u ≠ v}))
        simp only [unitElim_apply_right, Pi.zero_apply] at h
        change z (Sum.inr v) * y (Sum.inr u) = z (Sum.inr u)
        linarith
  · rw [Submodule.mem_span_singleton]
    rintro ⟨k, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    rcases i with c | u <;>
      simp [unitElim, hy]
theorem ker_primitive {M ι : Type*} [AddCommGroup M] [Module ℤ M]
    (f : M →ₗ[ℤ] (ι → ℤ)) :
    ∀ (x : M) (c : ℤ), c ≠ 0 → c • x ∈ LinearMap.ker f → x ∈ LinearMap.ker f := by
  intro x c hc hcx
  rw [LinearMap.mem_ker] at hcx ⊢
  funext i
  have h := congrFun hcx i
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc
def contractOwner {V : Type*} [DecidableEq V] (v : V)
    (parent : Option {u : V // u ≠ v}) : Option V → Option {u : V // u ≠ v}
  | none => none
  | some u => if h : u = v then parent else some ⟨u, h⟩
@[simp] theorem contractOwner_eq_some_iff {V : Type*} [DecidableEq V] (v : V)
    (parent : Option {u : V // u ≠ v}) (o : Option V) (u : {u : V // u ≠ v}) :
    contractOwner v parent o = some u ↔
      o = some u.1 ∨ (o = some v ∧ parent = some u) := by
  rcases o with _ | w
  · simp [contractOwner]
  · by_cases hwv : w = v
    · subst w
      have hvu : v ≠ u.1 := Ne.symm u.2
      simp [contractOwner, hvu]
    · simp [contractOwner, hwv, Subtype.ext_iff]
theorem contractOwner_indicator {V : Type*} [DecidableEq V] (v : V)
    (parent : Option {u : V // u ≠ v}) (o : Option V) (u : {u : V // u ≠ v}) :
    (if o = some u.1 then (1 : ℤ) else 0) -
        (if o = some v then (1 : ℤ) else 0) *
          (if parent = some u then (-1 : ℤ) else 0) =
      if contractOwner v parent o = some u then 1 else 0 := by
  rcases o with _ | w
  · simp [contractOwner]
  · by_cases hwv : w = v
    · subst w
      have hvu : v ≠ u.1 := Ne.symm u.2
      by_cases hp : parent = some u <;> simp [contractOwner, hvu, hp]
    · by_cases hwu : w = u.1
      · subst w
        simp [contractOwner, u.2]
      · simp [contractOwner, hwv, hwu, Subtype.ext_iff]
def LiveBlocks.contract {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (B : LiveBlocks n V) (v : V) (parent : Option {u : V // u ≠ v}) :
    LiveBlocks n {u : V // u ≠ v} where
  block u := if parent = some u then B.block u.1 ∪ B.block v else B.block u.1
  owner a := contractOwner v parent (B.owner a)
  mem_block_iff a u := by
    rw [contractOwner_eq_some_iff]
    by_cases hp : parent = some u
    · simp only [hp, if_pos, Finset.mem_union]
      rw [B.mem_block_iff, B.mem_block_iff]
      simp [and_comm]
    · simp only [if_neg hp]
      rw [B.mem_block_iff]
      constructor
      · exact Or.inl
      · rintro (h | ⟨-, hpu⟩)
        · exact h
        · exact absurd hpu hp
  nonempty u := by
    obtain ⟨a, ha⟩ := B.nonempty u.1
    refine ⟨a, ?_⟩
    by_cases hp : parent = some u
    · simp [hp, ha]
    · simp [hp, ha]
noncomputable def CompressionState.pivotMap {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (v : V) (y : Sum C V → ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] (Sum C {u : V // u ≠ v} → ℤ) :=
  (unitElim v y).comp
    (st.basis.equivFun.toLinearMap.comp (st.Q.mkQ : (Fin n → ℤ) →ₗ[ℤ] _))
theorem CompressionState.pivotMap_surjective {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (v : V) (y : Sum C V → ℤ) : Function.Surjective (st.pivotMap v y) := by
  intro z
  obtain ⟨w, hw⟩ := unitElim_surjective v y z
  obtain ⟨q, hq⟩ := st.basis.equivFun.surjective w
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective st.Q q
  refine ⟨x, ?_⟩
  change unitElim v y (st.basis.equivFun (st.Q.mkQ x)) = z
  rw [hx, hq, hw]
noncomputable def CompressionState.pivot {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0) :
    CompressionState S P C {u : V // u ≠ v} := by
  let y : Sum C V → ℤ := st.basis.equivFun (Submodule.Quotient.mk r)
  let f := st.pivotMap v y
  have hf : Function.Surjective f := st.pivotMap_surjective v y
  let e : ((Fin n → ℤ) ⧸ LinearMap.ker f) ≃ₗ[ℤ]
      (Sum C {u : V // u ≠ v} → ℤ) := f.quotKerEquivOfSurjective hf
  let b : Module.Basis (Sum C {u : V // u ≠ v}) ℤ
      ((Fin n → ℤ) ⧸ LinearMap.ker f) :=
    (Pi.basisFun ℤ (Sum C {u : V // u ≠ v})).map e.symm
  refine
    { Q := LinearMap.ker f
      le_colLat := ?_
      primitive := ker_primitive f
      basis := b
      blocks := st.blocks.contract v parent
      live_coord := ?_ }
  · intro x hx
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    have hz : st.basis.equivFun (Submodule.Quotient.mk x) ∈
        LinearMap.ker (unitElim v y) := by
      rw [LinearMap.mem_ker]
      exact hx0
    have hy' : y (Sum.inr v) = 1 := hy
    rw [ker_unitElim v y hy', Submodule.mem_span_singleton] at hz
    obtain ⟨k, hk⟩ := hz
    have hquot : (Submodule.Quotient.mk x : (Fin n → ℤ) ⧸ st.Q) =
        k • (Submodule.Quotient.mk r : (Fin n → ℤ) ⧸ st.Q) := by
      apply st.basis.equivFun.injective
      simpa [y] using hk.symm
    have hdiff : x - k • r ∈ st.Q := by
      have hker : x - k • r ∈ LinearMap.ker st.Q.mkQ := by
        have hquot' : st.Q.mkQ x = k • st.Q.mkQ r := hquot
        rw [LinearMap.mem_ker, map_sub, map_smul, hquot']
        exact sub_self _
      rw [Submodule.ker_mkQ] at hker
      exact hker
    have h1 : x - k • r ∈ S.colLat P := st.le_colLat hdiff
    have h2 : k • r ∈ S.colLat P := (S.colLat P).smul_mem k hr
    have hadd := (S.colLat P).add_mem h1 h2
    (convert hadd using 1; module)
  · intro a u
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Pi.basisFun_repr, e]
    change unitElim v y
      (st.basis.equivFun (Submodule.Quotient.mk (Pi.single a 1))) (Sum.inr u) = _
    rw [unitElim_apply_right]
    change st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr u.1) -
      st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
        st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) = _
    rw [st.live_coord, st.live_coord]
    have hlu := hlive u
    change st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) =
      (if parent = some u then -1 else 0) at hlu
    rw [hlu]
    change _ = if contractOwner v parent (st.blocks.owner a) = some u then 1 else 0
    exact contractOwner_indicator v parent (st.blocks.owner a) u
theorem mem_equivMultiset_iff {V : Type*} (u : V) (z : Sym2 V) :
    u ∈ ((Sym2.equivMultiset V) z : Multiset V) ↔ u ∈ z := by
  induction z using Sym2.inductionOn with
  | hf a b =>
      change u ∈ ({a, b} : Multiset V) ↔ u ∈ s(a, b)
      simp [Sym2.mem_iff]
noncomputable def properConfiguration {V : Type*} [DecidableEq V]
    (j : V) (ν : Multiset V) (hj : j ∉ ν) (hν : ν.card = 2) : Configuration V where
  j := j
  τ := (Sym2.equivMultiset V).symm ⟨ν, hν⟩
  not_mem := by
    intro h
    apply hj
    have hm : ((Sym2.equivMultiset V)
        ((Sym2.equivMultiset V).symm ⟨ν, hν⟩) : Multiset V) = ν := congrArg Subtype.val
      ((Sym2.equivMultiset V).apply_symm_apply ⟨ν, hν⟩)
    have h' : j ∈ ((Sym2.equivMultiset V)
        ((Sym2.equivMultiset V).symm ⟨ν, hν⟩) : Multiset V) :=
      (mem_equivMultiset_iff j _).mpr h
    rwa [hm] at h'
@[simp] theorem properConfiguration_j {V : Type*} [DecidableEq V]
    (j : V) (ν : Multiset V) (hj : j ∉ ν) (hν : ν.card = 2) :
    (properConfiguration j ν hj hν).j = j := rfl
abbrev OrderedDistinct (V : Type*) := {ij : V × V // ij.1 ≠ ij.2}
structure DepartingSystem {p n : ℕ} {S : MinimalNUS p n} (P : S.Pairing)
    {V : Type*} [Fintype V] [DecidableEq V] (B : LiveBlocks n V) where
  t : OrderedDistinct V → Sym2 (Fin n)
  mem_rectangle : ∀ e,
    t e ∈ MinimalNUS.rectangle (B.block e.1.1) (B.block e.1.2)
  leaves_rectangle : ∀ e,
    P.μ (t e) ∉ MinimalNUS.rectangle (B.block e.1.1) (B.block e.1.2)
namespace DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
def row (D : DepartingSystem P B) (e : OrderedDistinct V) : Fin n → ℤ :=
  S.rho P (D.t e)
def liveType (D : DepartingSystem P B) (e : OrderedDistinct V) : Multiset V :=
  liveLabels B (P.μ (D.t e))
end DepartingSystem
abbrev OtherLabel {V : Type*} (i : V) := {j : V // j ≠ i}
def anchorPair {V : Type*} (i : V) (j : OtherLabel i) : OrderedDistinct V :=
  ⟨(i, j.1), Ne.symm j.2⟩
def DepartingSystem.IsDirectAnchor {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {V : Type*} [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) : Prop :=
  ∃ j : OtherLabel i, j.1 ∈ D.liveType (anchorPair i j)
noncomputable def DepartingSystem.easyLabels {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {V : Type*} [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) :
    Finset (OtherLabel i) := by
  classical
  exact Finset.univ.filter fun j =>
    IsEasyDeparture i j.1 (D.liveType (anchorPair i j))
noncomputable def DepartingSystem.properLabels {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {V : Type*} [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) :
    Finset (OtherLabel i) := by
  classical
  exact Finset.univ.filter fun j =>
    IsProperDeparture i j.1 (D.liveType (anchorPair i j))
noncomputable def DepartingSystem.properTypes {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {V : Type*} [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) :
    Finset (Multiset V) := by
  classical
  exact (D.properLabels i).image fun j => D.liveType (anchorPair i j)
def DepartingSystem.SampleCoversAnchor {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {V : Type*} [Fintype V] [DecidableEq V]
    {B : LiveBlocks n V} (D : DepartingSystem P B) (i : V) (T : Finset V) : Prop :=
  (∃ j : OtherLabel i, j ∈ D.easyLabels i ∧ j.1 ∈ T) ∨
  ∃ j : OtherLabel i, j ∈ D.properLabels i ∧ j.1 ∈ T ∧
    ∃ u ∈ T, u ∈ D.liveType (anchorPair i j)
def CompressionState.IsEdgeRow {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (r : Fin n → ℤ) : Option V → Option V → Prop
  | none, none => False
  | none, some b =>
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)) = Pi.single b 1
  | some a, none =>
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)) = -(Pi.single a 1)
  | some a, some b =>
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)) =
        Pi.single a 1 - Pi.single b 1
noncomputable def CompressionState.unitGraph {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) (R : ℤ) :
    SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun x y => ∃ r : Fin n → ℤ,
    r ∈ S.colLat P ∧
    (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R ∧
    st.IsEdgeRow r x y
noncomputable def CompressionState.isolatedLive {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (R : ℤ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ w, ¬(st.unitGraph R).Adj (some v) w
structure ForestPivotPlan {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (R : ℤ) where
  parent : V → Option (Option V)
  rank : Option V → ℕ
  decreases : ∀ v y, parent v = some y → rank y < rank (some v)
  rank_le_three : ∀ v : V, rank (some v) ≤ 3
  pivotData : ∀ v y, parent v = some y →
    ∃ (r : Fin n → ℤ) (_hr : r ∈ S.colLat P)
        (pivParent : Option {u : V // u ≠ v}),
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v) = 1 ∧
      (∀ u : {u : V // u ≠ v},
        st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) =
          if pivParent = some u then -1 else 0) ∧
      Option.map Subtype.val pivParent = y ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R
namespace ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
abbrev Roots (plan : ForestPivotPlan st R) := {v : V // plan.parent v = none}
abbrev Active (plan : ForestPivotPlan st R) := {v : V // plan.parent v ≠ none}
noncomputable def activeParent (plan : ForestPivotPlan st R)
    (v : plan.Active) : Option V :=
  Classical.choose (Option.ne_none_iff_exists'.mp v.2)
theorem parent_activeParent (plan : ForestPivotPlan st R) (v : plan.Active) :
    plan.parent v.1 = some (plan.activeParent v) :=
  Classical.choose_spec (Option.ne_none_iff_exists'.mp v.2)
def terminalRoot (plan : ForestPivotPlan st R) (v : V) : Option plan.Roots :=
  match h : plan.parent v with
  | none => some ⟨v, h⟩
  | some none => none
  | some (some w) => terminalRoot plan w
termination_by plan.rank (some v)
decreasing_by exact plan.decreases v (some w) h
@[simp] theorem terminalRoot_of_root (plan : ForestPivotPlan st R)
    (v : plan.Roots) : plan.terminalRoot v.1 = some v := by
  rw [terminalRoot]
  split <;> rename_i hpar
  · apply congrArg some
    exact Subtype.ext rfl
  · rw [v.2] at hpar
    contradiction
  · rw [v.2] at hpar
    contradiction
theorem terminalRoot_of_live_parent (plan : ForestPivotPlan st R) {v w : V}
    (h : plan.parent v = some (some w)) :
    plan.terminalRoot v = plan.terminalRoot w := by
  rw [terminalRoot]
  split <;> simp_all
theorem terminalRoot_of_core_parent (plan : ForestPivotPlan st R) {v : V}
    (h : plan.parent v = some none) : plan.terminalRoot v = none := by
  rw [terminalRoot]
  split <;> simp_all
noncomputable def chosenRow (plan : ForestPivotPlan st R) {v : V} {y : Option V}
    (h : plan.parent v = some y) : Fin n → ℤ :=
  Classical.choose (plan.pivotData v y h)
theorem chosenRow_mem (plan : ForestPivotPlan st R) {v : V} {y : Option V}
    (h : plan.parent v = some y) : plan.chosenRow h ∈ S.colLat P :=
  Classical.choose (Classical.choose_spec (plan.pivotData v y h))
noncomputable def chosenPivotParent (plan : ForestPivotPlan st R)
    {v : V} {y : Option V} (h : plan.parent v = some y) :
    Option {u : V // u ≠ v} :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (plan.pivotData v y h)))
theorem chosenRow_spec (plan : ForestPivotPlan st R) {v : V} {y : Option V}
    (h : plan.parent v = some y) :
    st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inr v) = 1 ∧
    (∀ u : {u : V // u ≠ v},
      st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inr u.1) =
        if plan.chosenPivotParent h = some u then -1 else 0) ∧
    Option.map Subtype.val (plan.chosenPivotParent h) = y ∧
    (∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c)|) ≤ R := by
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (plan.pivotData v y h)))
noncomputable def activeRow (plan : ForestPivotPlan st R)
    (v : plan.Active) : Fin n → ℤ :=
  plan.chosenRow (plan.parent_activeParent v)
theorem activeRow_mem (plan : ForestPivotPlan st R) (v : plan.Active) :
    plan.activeRow v ∈ S.colLat P :=
  plan.chosenRow_mem (plan.parent_activeParent v)
noncomputable def pivotMatrix (plan : ForestPivotPlan st R) :
    Matrix plan.Active plan.Active ℤ := fun v u =>
  st.basis.repr (Submodule.Quotient.mk (plan.activeRow v)) (Sum.inr u.1)
@[simp] theorem pivotMatrix_diag (plan : ForestPivotPlan st R)
    (v : plan.Active) : plan.pivotMatrix v v = 1 := by
  exact (plan.chosenRow_spec (plan.parent_activeParent v)).1
theorem rank_lt_of_pivotMatrix_ne_zero (plan : ForestPivotPlan st R)
    {v u : plan.Active} (hvu : plan.pivotMatrix v u ≠ 0) :
    u = v ∨ plan.rank (some u.1) < plan.rank (some v.1) := by
  classical
  let hp := plan.parent_activeParent v
  have hs := plan.chosenRow_spec hp
  change st.basis.repr (Submodule.Quotient.mk (plan.chosenRow hp))
    (Sum.inr u.1) ≠ 0 at hvu
  by_cases huv : u.1 = v.1
  · exact Or.inl (Subtype.ext huv)
  · let u' : {x : V // x ≠ v.1} := ⟨u.1, huv⟩
    have hu := hs.2.1 u'
    by_cases hpu : plan.chosenPivotParent hp = some u'
    · have hy : plan.activeParent v = some u.1 := by
        have hm := hs.2.2.1
        simpa [hpu, u'] using hm.symm
      right
      have hp' : plan.parent v.1 = some (some u.1) := hp.trans (congrArg some hy)
      exact plan.decreases v.1 (some u.1) hp'
    · rw [if_neg hpu] at hu
      exact absurd hu hvu
theorem pivotMatrix_det_eq_one (plan : ForestPivotPlan st R) :
    (plan.pivotMatrix).det = 1 := by
  classical
  let e : plan.Active ≃ Fin (Fintype.card plan.Active) := Fintype.equivFin plan.Active
  let key : plan.Active → (ℕ ×ₗ Fin (Fintype.card plan.Active)) := fun v =>
    toLex (plan.rank (some v.1), e v)
  letI : LinearOrder plan.Active := LinearOrder.lift' key (by
    intro u v huv
    apply e.injective
    exact congrArg (fun z => (ofLex z).2) huv)
  have htri : (plan.pivotMatrix).BlockTriangular OrderDual.toDual := by
    intro i j hij
    by_contra hn
    rcases plan.rank_lt_of_pivotMatrix_ne_zero hn with hji | hrank
    · subst j
      exact (lt_irrefl _ hij)
    · have hij' : i < j := by exact hij
      change key i < key j at hij'
      have hrle : plan.rank (some i.1) ≤ plan.rank (some j.1) :=
        (Prod.Lex.lt_iff'.mp hij').1
      omega
  rw [Matrix.det_of_lowerTriangular _ htri]
  simp
theorem pivotMatrix_isUnit (plan : ForestPivotPlan st R) :
    IsUnit (plan.pivotMatrix).det := by
  rw [plan.pivotMatrix_det_eq_one]
  exact isUnit_one
theorem chosenPivotParent_eq_none (plan : ForestPivotPlan st R) {v : V}
    (h : plan.parent v = some none) : plan.chosenPivotParent h = none := by
  have hm := (plan.chosenRow_spec h).2.2.1
  cases hp : plan.chosenPivotParent h with
  | none => rfl
  | some u =>
      rw [hp] at hm
      simp at hm
theorem chosenPivotParent_of_live (plan : ForestPivotPlan st R) {v w : V}
    (h : plan.parent v = some (some w)) :
    ∃ (hwv : w ≠ v), plan.chosenPivotParent h = some ⟨w, hwv⟩ := by
  have hm := (plan.chosenRow_spec h).2.2.1
  cases hp : plan.chosenPivotParent h with
  | none =>
      rw [hp] at hm
      simp at hm
  | some u =>
      have huw : u.1 = w := by
        simpa [hp] using hm
      subst w
      exact ⟨u.2, congrArg some (Subtype.ext rfl)⟩
theorem chosenRow_live_core_parent (plan : ForestPivotPlan st R) {v : V}
    (h : plan.parent v = some none) :
    (fun u => st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h))
      (Sum.inr u)) = Pi.single v 1 := by
  have hs := plan.chosenRow_spec h
  have hp := plan.chosenPivotParent_eq_none h
  funext u
  by_cases huv : u = v
  · subst u
    simpa [Pi.single_apply] using hs.1
  · let u' : {u : V // u ≠ v} := ⟨u, huv⟩
    have hu := hs.2.1 u'
    simp [hp, huv, u'] at hu ⊢
    exact hu
theorem chosenRow_live_live_parent (plan : ForestPivotPlan st R) {v w : V}
    (h : plan.parent v = some (some w)) :
    (fun u => st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h))
      (Sum.inr u)) = Pi.single v 1 - Pi.single w 1 := by
  obtain ⟨hwv, hp⟩ := plan.chosenPivotParent_of_live h
  have hs := plan.chosenRow_spec h
  funext u
  by_cases huv : u = v
  · subst u
    simpa [Pi.single_apply, Ne.symm hwv] using hs.1
  · let u' : {u : V // u ≠ v} := ⟨u, huv⟩
    have hu := hs.2.1 u'
    by_cases huw : u = w
    · subst u
      have heq : (⟨w, hwv⟩ : {u : V // u ≠ v}) = u' := Subtype.ext rfl
      simp [hp, heq, hwv, u'] at hu ⊢
      exact hu
    · have hne : some ⟨w, hwv⟩ ≠ some u' := by
        intro e
        exact huw (congrArg Subtype.val (Option.some.inj e)).symm
      simp [hp, hne, huv, huw, u'] at hu ⊢
      exact hu
def rootImage (plan : ForestPivotPlan st R) (v : V) : plan.Roots → ℤ :=
  match plan.terminalRoot v with
  | none => 0
  | some w => Pi.single w 1
noncomputable def coreImage (plan : ForestPivotPlan st R) (v : V) : C → ℤ :=
  match h : plan.parent v with
  | none => 0
  | some none => fun c =>
      -st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c)
  | some (some w) => fun c => plan.coreImage w c -
      st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c)
termination_by plan.rank (some v)
decreasing_by exact plan.decreases v (some w) h
@[simp] theorem rootImage_of_root (plan : ForestPivotPlan st R)
    (v : plan.Roots) : plan.rootImage v.1 = Pi.single v 1 := by
  simp [rootImage]
@[simp] theorem coreImage_of_root (plan : ForestPivotPlan st R)
    (v : plan.Roots) : plan.coreImage v.1 = 0 := by
  rw [coreImage]
  split <;> rename_i hpar
  · rfl
  · rw [v.2] at hpar
    contradiction
  · rw [v.2] at hpar
    contradiction
theorem rootImage_of_core_parent (plan : ForestPivotPlan st R) {v : V}
    (h : plan.parent v = some none) : plan.rootImage v = 0 := by
  simp [rootImage, plan.terminalRoot_of_core_parent h]
theorem rootImage_of_live_parent (plan : ForestPivotPlan st R) {v w : V}
    (h : plan.parent v = some (some w)) :
    plan.rootImage v = plan.rootImage w := by
  simp [rootImage, plan.terminalRoot_of_live_parent h]
theorem coreImage_of_core_parent (plan : ForestPivotPlan st R) {v : V}
    (h : plan.parent v = some none) (c : C) :
    plan.coreImage v c =
      -st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) := by
  have hf : plan.coreImage v = fun c =>
      -st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) := by
    rw [coreImage]
    split
    · rename_i heq
      simp [h] at heq
    · rfl
    · rename_i w' heq
      simp [h] at heq
  exact congrFun hf c
theorem coreImage_of_live_parent (plan : ForestPivotPlan st R) {v w : V}
    (h : plan.parent v = some (some w)) (c : C) :
    plan.coreImage v c = plan.coreImage w c -
      st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) := by
  have hf : plan.coreImage v = fun c => plan.coreImage w c -
      st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) := by
    rw [coreImage]
    split
    · rename_i heq
      simp [h] at heq
    · rename_i heq
      simp [h] at heq
    · rename_i w' heq
      have hw : w = w' := by simpa [h] using heq
      subst w'
      rfl
  exact congrFun hf c
noncomputable def forestMap (plan : ForestPivotPlan st R) :
    (Sum C V → ℤ) →ₗ[ℤ] (Sum C plan.Roots → ℤ) where
  toFun z
    | Sum.inl c => z (Sum.inl c) + ∑ v : V, z (Sum.inr v) * plan.coreImage v c
    | Sum.inr w => ∑ v : V, z (Sum.inr v) * plan.rootImage v w
  map_add' z z' := by
    funext i
    rcases i with c | w
    · simp only [Pi.add_apply]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
  map_smul' k z := by
    funext i
    rcases i with c | w
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      calc
        k * z (Sum.inl c) + ∑ v : V,
            k * z (Sum.inr v) * plan.coreImage v c =
          k * z (Sum.inl c) + ∑ v : V,
            k * (z (Sum.inr v) * plan.coreImage v c) := by
              apply congrArg (fun x => k * z (Sum.inl c) + x)
              apply Finset.sum_congr rfl
              intro v hv
              ring
        _ = k * z (Sum.inl c) + k * ∑ v : V,
            z (Sum.inr v) * plan.coreImage v c := by rw [Finset.mul_sum]
        _ = k * (z (Sum.inl c) + ∑ v : V,
            z (Sum.inr v) * plan.coreImage v c) := by ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      calc
        (∑ v : V, k * z (Sum.inr v) * plan.rootImage v w) =
            ∑ v : V, k * (z (Sum.inr v) * plan.rootImage v w) := by
              apply Finset.sum_congr rfl
              intro v hv
              ring
        _ = k * ∑ v : V, z (Sum.inr v) * plan.rootImage v w := by
              rw [Finset.mul_sum]
theorem forestMap_surjective (plan : ForestPivotPlan st R) :
    Function.Surjective plan.forestMap := by
  classical
  intro x
  let z : Sum C V → ℤ
    | Sum.inl c => x (Sum.inl c)
    | Sum.inr v => if h : plan.parent v = none then x (Sum.inr ⟨v, h⟩) else 0
  refine ⟨z, ?_⟩
  funext i
  rcases i with c | w
  · change z (Sum.inl c) + ∑ v : V, z (Sum.inr v) * plan.coreImage v c =
      x (Sum.inl c)
    have hzero : ∑ v : V, z (Sum.inr v) * plan.coreImage v c = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      by_cases hroot : plan.parent v = none
      · let vr : plan.Roots := ⟨v, hroot⟩
        have hc := congrFun (plan.coreImage_of_root vr) c
        simp [z, hroot, vr, hc]
      · simp [z, hroot]
    rw [hzero, add_zero]
  · change (∑ v : V, z (Sum.inr v) * plan.rootImage v w) = x (Sum.inr w)
    rw [Finset.sum_eq_single w.1]
    · have hw := plan.rootImage_of_root w
      simp [z, w.2, hw]
    · intro v hv hvw
      by_cases hroot : plan.parent v = none
      · let vr : plan.Roots := ⟨v, hroot⟩
        have hvrw : vr ≠ w := by
          intro e
          exact hvw (congrArg Subtype.val e)
        have hr := plan.rootImage_of_root vr
        simp [z, hroot, vr, hr, hvrw]
      · simp [z, hroot]
    · simp
theorem sum_single_mul (a : V) (f : V → ℤ) :
    ∑ x : V, (Pi.single a (1 : ℤ) : V → ℤ) x * f x = f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [hba]
  · simp
theorem sum_single_sub_mul (a b : V) (f : V → ℤ) :
    ∑ x : V, ((Pi.single a (1 : ℤ) : V → ℤ) -
      (Pi.single b (1 : ℤ) : V → ℤ)) x * f x = f a - f b := by
  simp_rw [Pi.sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib, sum_single_mul, sum_single_mul]
theorem chosenRow_mem_ker_forestMap (plan : ForestPivotPlan st R)
    {v : V} {y : Option V} (h : plan.parent v = some y) :
    (fun i => st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) i) ∈
      LinearMap.ker plan.forestMap := by
  classical
  rw [LinearMap.mem_ker]
  funext i
  rcases y with _ | w
  · have hlive := plan.chosenRow_live_core_parent h
    rcases i with c | q
    · change st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) +
          ∑ u : V, st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h))
            (Sum.inr u) * plan.coreImage u c = 0
      simp_rw [congrFun hlive]
      rw [sum_single_mul, plan.coreImage_of_core_parent h c]
      ring
    · change (∑ u : V, st.basis.repr
          (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inr u) *
            plan.rootImage u q) = 0
      simp_rw [congrFun hlive]
      rw [sum_single_mul, plan.rootImage_of_core_parent h]
      rfl
  · have hlive := plan.chosenRow_live_live_parent h
    rcases i with c | q
    · change st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c) +
          ∑ u : V, st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h))
            (Sum.inr u) * plan.coreImage u c = 0
      simp_rw [congrFun hlive]
      rw [sum_single_sub_mul, plan.coreImage_of_live_parent h c]
      ring
    · change (∑ u : V, st.basis.repr
          (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inr u) *
            plan.rootImage u q) = 0
      simp_rw [congrFun hlive]
      rw [sum_single_sub_mul, plan.rootImage_of_live_parent h]
      ring
theorem eq_zero_of_mem_ker_of_active_zero (plan : ForestPivotPlan st R)
    (z : Sum C V → ℤ) (hz : z ∈ LinearMap.ker plan.forestMap)
    (hactive : ∀ v : plan.Active, z (Sum.inr v.1) = 0) : z = 0 := by
  classical
  have hmap : plan.forestMap z = 0 := LinearMap.mem_ker.mp hz
  have hlive : ∀ v : V, z (Sum.inr v) = 0 := by
    intro v
    by_cases hv : plan.parent v = none
    · let vr : plan.Roots := ⟨v, hv⟩
      have hout := congrFun hmap (Sum.inr vr)
      change (∑ u : V, z (Sum.inr u) * plan.rootImage u vr) = 0 at hout
      have hsum : (∑ u : V, z (Sum.inr u) * plan.rootImage u vr) =
          z (Sum.inr v) := by
        rw [Finset.sum_eq_single v]
        · have hr := plan.rootImage_of_root vr
          simp [vr, hr]
        · intro u hu huv
          by_cases huA : plan.parent u ≠ none
          · have hzA := hactive ⟨u, huA⟩
            simp [hzA]
          · have huR : plan.parent u = none := not_ne_iff.mp huA
            let ur : plan.Roots := ⟨u, huR⟩
            have hurne : ur ≠ vr := by
              intro e
              exact huv (congrArg Subtype.val e)
            have hr := plan.rootImage_of_root ur
            simp [ur, hr, hurne]
        · simp
      linarith
    · exact hactive ⟨v, hv⟩
  funext i
  rcases i with c | v
  · have hout := congrFun hmap (Sum.inl c)
    change z (Sum.inl c) + ∑ v : V, z (Sum.inr v) * plan.coreImage v c = 0 at hout
    have hsum : ∑ v : V, z (Sum.inr v) * plan.coreImage v c = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [hlive v, zero_mul]
    rw [hsum, add_zero] at hout
    simpa using hout
  · simp [hlive v]
noncomputable def activeRowCoords (plan : ForestPivotPlan st R)
    (v : plan.Active) : Sum C V → ℤ := fun i =>
  st.basis.repr (Submodule.Quotient.mk (plan.activeRow v)) i
theorem activeRowCoords_mem_ker (plan : ForestPivotPlan st R)
    (v : plan.Active) : plan.activeRowCoords v ∈ LinearMap.ker plan.forestMap := by
  exact plan.chosenRow_mem_ker_forestMap (plan.parent_activeParent v)
theorem exists_activeRowCoords_sum (plan : ForestPivotPlan st R)
    (z : Sum C V → ℤ) (hz : z ∈ LinearMap.ker plan.forestMap) :
    ∃ k : plan.Active → ℤ,
      z = ∑ v : plan.Active, k v • plan.activeRowCoords v := by
  classical
  have hunit : IsUnit plan.pivotMatrix :=
    (Matrix.isUnit_iff_isUnit_det plan.pivotMatrix).mpr plan.pivotMatrix_isUnit
  let target : plan.Active → ℤ := fun u => z (Sum.inr u.1)
  obtain ⟨k, hk⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hunit) target
  let q : Sum C V → ℤ := ∑ v : plan.Active, k v • plan.activeRowCoords v
  have hqker : q ∈ LinearMap.ker plan.forestMap := by
    apply Submodule.sum_mem
    intro v hv
    exact Submodule.smul_mem _ _ (plan.activeRowCoords_mem_ker v)
  have hqactive : ∀ u : plan.Active, q (Sum.inr u.1) = target u := by
    intro u
    have hku := congrFun hk u
    change (∑ v : plan.Active, k v * plan.pivotMatrix v u) = target u at hku
    change (∑ v : plan.Active, k v • plan.activeRowCoords v) (Sum.inr u.1) = target u
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, activeRowCoords,
      pivotMatrix, activeRow] using hku
  have hdker : z - q ∈ LinearMap.ker plan.forestMap :=
    (LinearMap.ker plan.forestMap).sub_mem hz hqker
  have hdactive : ∀ u : plan.Active, (z - q) (Sum.inr u.1) = 0 := by
    intro u
    change z (Sum.inr u.1) - q (Sum.inr u.1) = 0
    rw [hqactive u]
    simp [target]
  have hd0 := plan.eq_zero_of_mem_ker_of_active_zero (z - q) hdker hdactive
  refine ⟨k, ?_⟩
  exact sub_eq_zero.mp hd0
def contractedBlocks (plan : ForestPivotPlan st R) : LiveBlocks n plan.Roots where
  block w := Finset.univ.filter fun a =>
    st.blocks.owner a >>= plan.terminalRoot = some w
  owner a := st.blocks.owner a >>= plan.terminalRoot
  mem_block_iff a w := by simp
  nonempty w := by
    obtain ⟨a, ha⟩ := st.blocks.nonempty w.1
    refine ⟨a, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [(st.blocks.mem_block_iff a w.1).mp ha]
    simp
noncomputable def ambientForestMap (plan : ForestPivotPlan st R) :
    (Fin n → ℤ) →ₗ[ℤ] (Sum C plan.Roots → ℤ) :=
  plan.forestMap.comp
    (st.basis.equivFun.toLinearMap.comp (st.Q.mkQ : (Fin n → ℤ) →ₗ[ℤ] _))
theorem ambientForestMap_surjective (plan : ForestPivotPlan st R) :
    Function.Surjective plan.ambientForestMap := by
  intro z
  obtain ⟨w, hw⟩ := plan.forestMap_surjective z
  obtain ⟨q, hq⟩ := st.basis.equivFun.surjective w
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective st.Q q
  refine ⟨x, ?_⟩
  change plan.forestMap (st.basis.equivFun (st.Q.mkQ x)) = z
  rw [hx, hq, hw]
noncomputable def contract (plan : ForestPivotPlan st R) :
    CompressionState S P C plan.Roots := by
  let f := plan.ambientForestMap
  have hf : Function.Surjective f := plan.ambientForestMap_surjective
  let e : ((Fin n → ℤ) ⧸ LinearMap.ker f) ≃ₗ[ℤ]
      (Sum C plan.Roots → ℤ) := f.quotKerEquivOfSurjective hf
  let b : Module.Basis (Sum C plan.Roots) ℤ
      ((Fin n → ℤ) ⧸ LinearMap.ker f) :=
    (Pi.basisFun ℤ (Sum C plan.Roots)).map e.symm
  refine
    { Q := LinearMap.ker f
      le_colLat := ?_
      primitive := ker_primitive f
      basis := b
      blocks := plan.contractedBlocks
      live_coord := ?_ }
  · intro x hx
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    let z : Sum C V → ℤ := st.basis.equivFun (Submodule.Quotient.mk x)
    have hz : z ∈ LinearMap.ker plan.forestMap := by
      rw [LinearMap.mem_ker]
      exact hx0
    obtain ⟨k, hk⟩ := plan.exists_activeRowCoords_sum z hz
    let q : Fin n → ℤ := ∑ v : plan.Active, k v • plan.activeRow v
    have hqmem : q ∈ S.colLat P := by
      apply Submodule.sum_mem
      intro v hv
      exact (S.colLat P).smul_mem _ (plan.activeRow_mem v)
    have hqcoord : st.basis.equivFun (Submodule.Quotient.mk q) =
        ∑ v : plan.Active, k v • plan.activeRowCoords v := by
      change st.basis.equivFun (st.Q.mkQ
        (∑ v : plan.Active, k v • plan.activeRow v)) = _
      rw [map_sum]
      simp_rw [map_smul]
      ext i
      simp [Finset.sum_apply, activeRowCoords, activeRow]
    have hquot : (Submodule.Quotient.mk x : (Fin n → ℤ) ⧸ st.Q) =
        Submodule.Quotient.mk q := by
      apply st.basis.equivFun.injective
      rw [hqcoord]
      exact hk
    have hdiff : x - q ∈ st.Q := by
      have hquot' : st.Q.mkQ x = st.Q.mkQ q := hquot
      rw [← Submodule.ker_mkQ st.Q, LinearMap.mem_ker, map_sub, hquot', sub_self]
    have hdiff' := st.le_colLat hdiff
    have hadd := (S.colLat P).add_mem hdiff' hqmem
    (convert hadd using 1; module)
  · intro a w
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr,
      e]
    change (∑ v : V,
      st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
        plan.rootImage v w) = _
    rcases howner : st.blocks.owner a with _ | v
    · have hzero : ∑ v : V,
          st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
            plan.rootImage v w = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [st.live_coord]
        simp [howner]
      rw [hzero]
      simp [contractedBlocks, howner]
    · rw [Finset.sum_eq_single v]
      · rw [st.live_coord]
        by_cases hr : plan.terminalRoot v = some w
        · have hri : plan.rootImage v w = 1 := by
            simp [rootImage, hr]
          simp [contractedBlocks, howner, hr, hri]
        · have hri : plan.rootImage v w = 0 := by
            rcases htr : plan.terminalRoot v with _ | q
            · simp [rootImage, htr]
            · have hqw : q ≠ w := by
                intro e
                apply hr
                rw [htr, e]
              simp [rootImage, htr, hqw]
          simp [contractedBlocks, howner, hr, hri]
      · intro u hu huv
        rw [st.live_coord]
        simp [howner, Ne.symm huv]
      · simp
noncomputable def finishRound (plan : ForestPivotPlan st R) (L : ℕ) :=
  plan.contract.promote (plan.contract.blocks.heavy L)
end ForestPivotPlan
structure PackedCompressionState {p n : ℕ} (S : MinimalNUS p n) (P : S.Pairing) where
  C : Type
  V : Type
  fintypeC : Fintype C
  decEqC : DecidableEq C
  fintypeV : Fintype V
  decEqV : DecidableEq V
  st : @CompressionState p n S P C V fintypeC decEqC fintypeV decEqV
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
def coreCard (X : PackedCompressionState S P) : ℕ := @Fintype.card X.C X.fintypeC
def liveCard (X : PackedCompressionState S P) : ℕ := @Fintype.card X.V X.fintypeV
def mass (X : PackedCompressionState S P) : ℕ := @LiveBlocks.mass n X.V X.fintypeV X.st.blocks
noncomputable def initial (S : MinimalNUS p n) (P : S.Pairing) :
    PackedCompressionState S P where
  C := Empty
  V := Fin n
  fintypeC := inferInstance
  decEqC := inferInstance
  fintypeV := inferInstance
  decEqV := inferInstance
  st := initialCompressionState S P
structure RoundResult (X : PackedCompressionState S P) (M : ℤ) (L : ℕ) (D₀ : ℝ) where
  next : PackedCompressionState S P
  sampleCost : ℕ
  heavyCost : ℕ
  coreCard_eq : next.coreCard = X.coreCard + sampleCost + heavyCost
  live_shrink : 3 * next.liveCard ≤ 2 * X.liveCard
  sample_bound : (sampleCost : ℝ) ≤ D₀ * Real.sqrt X.liveCard
  coreBound : next.st.CoreBound (30 * M)
  light : ∀ v, (next.st.blocks.block v).card < L
  mass_charge : next.mass + L * heavyCost ≤ X.mass
structure IterationResult (X : PackedCompressionState S P) (M : ℤ)
    (L mstar : ℕ) (D₀ : ℝ) where
  final : PackedCompressionState S P
  rounds : ℕ
  sampleCost : ℕ
  heavyCost : ℕ
  terminal : final.liveCard < mstar
  coreCard_eq : final.coreCard = X.coreCard + sampleCost + heavyCost
  sample_bound : (sampleCost : ℝ) ≤ 12 * D₀ * Real.sqrt X.liveCard
  mass_charge : final.mass + L * heavyCost ≤ X.mass
  coreBound : final.st.CoreBound (30 ^ rounds * M)
  light : ∀ v, (final.st.blocks.block v).card < L
  rounds_le : rounds ≤ 2 * Nat.log 2 X.liveCard + 2
end PackedCompressionState
end NUS


