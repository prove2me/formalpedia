-- Prove2me | solution 1 for MinrankTW.join_step
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:10:53.524439+00:00
-- url     : https://prove2.me/submissions/5a1d30c7-f3a9-4aa2-941c-33f4b863b194

import Mathlib
import Definitions.hex_51.hex_11.Def_MinrankTW_relJoin
import Definitions.hex_f5.hex_29.Def_MinrankTW_relOfPartial
import Definitions.hex_5a.hex_12.Def_MinrankTW_interiorRank

open MinrankTW Matrix

theorem js_mem {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (x : Fin n → F) (y : Fin m → F) :
    (x, y) ∈ relOfPartial M Ir Br Ic Bc ↔ (∀ j ∉ Bc, x j = 0) ∧ (∀ i ∉ Br, y i = 0) ∧
    ∃ u : Fin n → F, (∀ j ∉ Ic, u j = 0) ∧ (∀ i ∈ Ir, (M *ᵥ (u + x)) i = 0) ∧
      ∀ i ∈ Br, (M *ᵥ (u + x)) i = y i := Iff.rfl

theorem js_join {F : Type} [Field F] {α γ : Type} (R₁ R₂ : Submodule F ((α → F) × (γ → F)))
    (x : α → F) (y : γ → F) :
    (x, y) ∈ relJoin R₁ R₂ ↔ ∃ y₁ y₂, (x, y₁) ∈ R₁ ∧ (x, y₂) ∈ R₂ ∧ y = y₁ + y₂ := Iff.rfl

theorem js_congr {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (w w' : Fin n → F)
    (h : ∀ i k, M i k = 0 ∨ w k = w' k) : M *ᵥ w = M *ᵥ w' := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h i k with h | h
  · simp [h]
  · rw [h]

theorem js_row {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (w : Fin n → F) (i : Fin m)
    (h : ∀ k, M i k = 0) : (M *ᵥ w) i = 0 := by
  simp [Matrix.mulVec, dotProduct, h]

theorem js_finrank_prod {F : Type} [Field F] {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (p : Submodule F V) (q : Submodule F W) :
    Module.finrank F (p.prod q) = Module.finrank F p + Module.finrank F q := by
  rw [← Module.finrank_prod]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem js_rank_blocks {F : Type} [Field F] {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (A : Matrix ι₁ κ₁ F) (D : Matrix ι₂ κ₂ F) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  classical
  let e₁ := LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ F F
  let e₂ := LinearEquiv.sumArrowLequivProdArrow κ₁ κ₂ F F
  have key : e₁.toLinearMap ∘ₗ (fromBlocks A 0 0 D).mulVecLin =
      (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ e₂.toLinearMap := by
    apply LinearMap.ext
    intro v
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
    apply Prod.ext
    · funext i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply, e₁, e₂,
        LinearEquiv.sumArrowLequivProdArrow_apply_fst, LinearMap.prodMap_apply]
      rw [hv, fromBlocks_mulVec]
      simp
      rfl
    · funext i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply, e₁, e₂,
        LinearEquiv.sumArrowLequivProdArrow_apply_snd, LinearMap.prodMap_apply]
      rw [hv, fromBlocks_mulVec]
      simp
      rfl
  unfold Matrix.rank
  have h1 : Module.finrank F (LinearMap.range (fromBlocks A 0 0 D).mulVecLin) =
      Module.finrank F (LinearMap.range (e₁.toLinearMap ∘ₗ (fromBlocks A 0 0 D).mulVecLin)) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq e₁ _).symm
  rw [h1, key, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e₂), LinearMap.range_prodMap,
    js_finrank_prod]

theorem solution {F : Type} [Field F] [Fintype F] {m n : ℕ} (Mu Mv : Matrix (Fin m) (Fin n) F)
    (Iur Ivr Br : Finset (Fin m)) (Iuc Ivc Bc : Finset (Fin n))
    (hr : Disjoint Iur Ivr) (hc : Disjoint Iuc Ivc)
    (hrB : Disjoint (Iur ∪ Ivr) Br) (hcB : Disjoint (Iuc ∪ Ivc) Bc)
    (hu : ∀ i j, (i ∈ Ivr ∨ j ∈ Ivc) → Mu i j = 0)
    (hv : ∀ i j, (i ∈ Iur ∨ j ∈ Iuc) → Mv i j = 0)
    (Ωu Ωv : Finset (Fin m × Fin n)) (hΩ : Disjoint Ωu Ωv)
    (hΩu : ∀ i j, (i, j) ∉ Ωu → Mu i j = 0) (hΩv : ∀ i j, (i, j) ∉ Ωv → Mv i j = 0) :
    (∀ i j, Mu i j = (if (i, j) ∈ Ωu then (Mu + Mv) i j else 0) ∧
      Mv i j = (if (i, j) ∈ Ωv then (Mu + Mv) i j else 0)) ∧
    relOfPartial (Mu + Mv) (Iur ∪ Ivr) Br (Iuc ∪ Ivc) Bc =
      relJoin (relOfPartial Mu Iur Br Iuc Bc) (relOfPartial Mv Ivr Br Ivc Bc) ∧
    interiorRank (Mu + Mv) (Iur ∪ Ivr) (Iuc ∪ Ivc) =
      interiorRank Mu Iur Iuc + interiorRank Mv Ivr Ivc := by
  classical
  refine ⟨fun i j => ⟨?_, ?_⟩, ?_, ?_⟩
  · by_cases h : (i, j) ∈ Ωu
    · have : (i, j) ∉ Ωv := Finset.disjoint_left.1 hΩ h
      simp [h, hΩv i j this]
    · simp [h, hΩu i j h]
  · by_cases h : (i, j) ∈ Ωv
    · have : (i, j) ∉ Ωu := Finset.disjoint_right.1 hΩ h
      simp [h, hΩu i j this]
    · simp [h, hΩv i j h]
  · ext ⟨x, y⟩
    rw [js_join, js_mem]
    constructor
    · rintro ⟨hx, hy, u, hu0, h0, h1⟩
      set u1 : Fin n → F := fun j => if j ∈ Iuc then u j else 0 with hu1
      set u2 : Fin n → F := fun j => if j ∈ Ivc then u j else 0 with hu2
      have e1 : Mu *ᵥ (u + x) = Mu *ᵥ (u1 + x) := js_congr _ _ _ fun i k => by
        by_cases hk : k ∈ Iuc
        · right; simp [hu1, hk]
        · by_cases hk' : k ∈ Ivc
          · left; exact hu i k (Or.inr hk')
          · right; simp [hu1, hk, hu0 k (by simp [hk, hk'])]
      have e2 : Mv *ᵥ (u + x) = Mv *ᵥ (u2 + x) := js_congr _ _ _ fun i k => by
        by_cases hk : k ∈ Ivc
        · right; simp [hu2, hk]
        · by_cases hk' : k ∈ Iuc
          · left; exact hv i k (Or.inr hk')
          · right; simp [hu2, hk, hu0 k (by simp [hk, hk'])]
      have es : ∀ i, ((Mu + Mv) *ᵥ (u + x)) i = (Mu *ᵥ (u1 + x)) i + (Mv *ᵥ (u2 + x)) i := by
        intro i; rw [Matrix.add_mulVec, Pi.add_apply, e1, e2]
      refine ⟨fun i => if i ∈ Br then (Mu *ᵥ (u1 + x)) i else 0,
        fun i => if i ∈ Br then (Mv *ᵥ (u2 + x)) i else 0, ?_, ?_, ?_⟩
      · refine ⟨hx, fun i hi => by simp [hi], u1, fun j hj => by simp [hu1, hj], fun i hi => ?_,
          fun i hi => by simp [hi]⟩
        have := h0 i (Finset.mem_union_left _ hi)
        rw [es, js_row Mv _ i (fun k => hv i k (Or.inl hi)), add_zero] at this
        exact this
      · refine ⟨hx, fun i hi => by simp [hi], u2, fun j hj => by simp [hu2, hj], fun i hi => ?_,
          fun i hi => by simp [hi]⟩
        have := h0 i (Finset.mem_union_right _ hi)
        rw [es, js_row Mu _ i (fun k => hu i k (Or.inl hi)), zero_add] at this
        exact this
      · funext i
        by_cases hi : i ∈ Br
        · simp only [Pi.add_apply, hi, if_true]; rw [← es, h1 i hi]
        · simp [hi, hy i hi]
    · rintro ⟨y1, y2, ⟨hx, hy1, u1, hu1, h01, h11⟩, ⟨_, hy2, u2, hu2, h02, h12⟩, rfl⟩
      have e1 : Mu *ᵥ (u1 + u2 + x) = Mu *ᵥ (u1 + x) := js_congr _ _ _ fun i k => by
        by_cases hk' : k ∈ Ivc
        · left; exact hu i k (Or.inr hk')
        · right; simp [hu2 k hk']
      have e2 : Mv *ᵥ (u1 + u2 + x) = Mv *ᵥ (u2 + x) := js_congr _ _ _ fun i k => by
        by_cases hk' : k ∈ Iuc
        · left; exact hv i k (Or.inr hk')
        · right; simp [hu1 k hk']
      have es : ∀ i, ((Mu + Mv) *ᵥ (u1 + u2 + x)) i =
          (Mu *ᵥ (u1 + x)) i + (Mv *ᵥ (u2 + x)) i := by
        intro i; rw [Matrix.add_mulVec, Pi.add_apply, e1, e2]
      refine ⟨hx, fun i hi => by
        have a : y1 i = 0 := hy1 i hi
        have b : y2 i = 0 := hy2 i hi
        show y1 i + y2 i = 0
        rw [a, b, add_zero], u1 + u2, fun j hj => ?_,
        fun i hi => ?_, fun i hi => ?_⟩
      · have h1 : j ∉ Iuc := fun h => hj (Finset.mem_union_left _ h)
        have h2 : j ∉ Ivc := fun h => hj (Finset.mem_union_right _ h)
        simp [hu1 j h1, hu2 j h2]
      · rw [es]
        rcases Finset.mem_union.1 hi with hi | hi
        · rw [h01 i hi, js_row Mv _ i (fun k => hv i k (Or.inl hi)), add_zero]
        · rw [h02 i hi, js_row Mu _ i (fun k => hu i k (Or.inl hi)), add_zero]
      · rw [es, h11 i hi, h12 i hi]; rfl
  · unfold interiorRank
    let er : (↥Iur ⊕ ↥Ivr) ≃ ↥(Iur ∪ Ivr) := Equiv.ofBijective
      (Sum.elim (fun i => ⟨i.1, Finset.mem_union_left _ i.2⟩)
        (fun i => ⟨i.1, Finset.mem_union_right _ i.2⟩)) ⟨by
          rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
          · simp only [Sum.elim_inl, Subtype.mk.injEq] at h; subst h; rfl
          · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h; subst h
            exact absurd hb (Finset.disjoint_left.1 hr ha)
          · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h; subst h
            exact absurd ha (Finset.disjoint_left.1 hr hb)
          · simp only [Sum.elim_inr, Subtype.mk.injEq] at h; subst h; rfl, by
          rintro ⟨a, ha⟩
          rcases Finset.mem_union.1 ha with h | h
          · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
          · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
    let ec : (↥Iuc ⊕ ↥Ivc) ≃ ↥(Iuc ∪ Ivc) := Equiv.ofBijective
      (Sum.elim (fun i => ⟨i.1, Finset.mem_union_left _ i.2⟩)
        (fun i => ⟨i.1, Finset.mem_union_right _ i.2⟩)) ⟨by
          rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
          · simp only [Sum.elim_inl, Subtype.mk.injEq] at h; subst h; rfl
          · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h; subst h
            exact absurd hb (Finset.disjoint_left.1 hc ha)
          · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h; subst h
            exact absurd ha (Finset.disjoint_left.1 hc hb)
          · simp only [Sum.elim_inr, Subtype.mk.injEq] at h; subst h; rfl, by
          rintro ⟨a, ha⟩
          rcases Finset.mem_union.1 ha with h | h
          · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
          · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
    rw [← Matrix.rank_submatrix _ er ec, ← js_rank_blocks]
    congr 1
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · show Mu i j + Mv i j = Mu i j
      rw [hv i j (Or.inl hi), add_zero]
    · show Mu i j + Mv i j = 0
      rw [hv i j (Or.inl hi), hu i j (Or.inr hj), add_zero]
    · show Mu i j + Mv i j = 0
      rw [hu i j (Or.inl hi), hv i j (Or.inr hj), add_zero]
    · show Mu i j + Mv i j = Mv i j
      rw [hu i j (Or.inl hi), zero_add]
