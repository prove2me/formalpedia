-- Prove2me | solution 1 for MinrankTW.relation_update_table
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:06:25.779401+00:00
-- url     : https://prove2.me/submissions/0f7fad28-d358-4ca5-aeaa-77c53160e8ba

import Mathlib
import Definitions.hex_f5.hex_29.Def_MinrankTW_relOfPartial

open MinrankTW Matrix

theorem rut_mem {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (x : Fin n → F) (y : Fin m → F) :
    (x, y) ∈ relOfPartial M Ir Br Ic Bc ↔ (∀ j ∉ Bc, x j = 0) ∧ (∀ i ∉ Br, y i = 0) ∧
    ∃ u : Fin n → F, (∀ j ∉ Ic, u j = 0) ∧ (∀ i ∈ Ir, (M *ᵥ (u + x)) i = 0) ∧
      ∀ i ∈ Br, (M *ᵥ (u + x)) i = y i := Iff.rfl

theorem rut_upd {ι : Type} [DecidableEq ι] {F : Type} [Zero F] (y : ι → F) (i : ι) (h : y i = 0) :
    Function.update y i 0 = y := by
  rw [← h]; exact Function.update_eq_self i y

theorem rut_col {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (j : Fin n) (hcol : ∀ i, M i j = 0) (w w' : Fin n → F)
    (h : ∀ k, k ≠ j → w k = w' k) : M *ᵥ w = M *ᵥ w' := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk; simp [hcol]
  · rw [h k hk]

theorem rut_single {F : Type} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) (α : F) (w : Fin n → F) :
    (M + Matrix.single i j α) *ᵥ w = M *ᵥ w + Pi.single i (α * w j) := by
  funext k
  rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases hk : k = i
  · subst hk; simp
  · have : ¬ i = k := fun h => hk h.symm
    simp [hk, this]

theorem solution {F : Type} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (hr : Disjoint Ir Br) (hc : Disjoint Ic Bc) :
    (∀ i : Fin m, i ∉ Br → i ∉ Ir → (∀ j, M i j = 0) →
      (relOfPartial M Ir (insert i Br) Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (x, Function.update y i 0)}) ∧
    (∀ j : Fin n, j ∉ Bc → j ∉ Ic → (∀ i, M i j = 0) →
      (relOfPartial M Ir Br Ic (insert j Bc) : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, ∃ v : F, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧
          p = (Function.update x j v, y)}) ∧
    (∀ (i : Fin m) (j : Fin n) (α : F), i ∈ Br → j ∈ Bc →
      (relOfPartial (M + Matrix.single i j α) Ir Br Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (x, y + Pi.single i (α * x j))}) ∧
    (∀ i : Fin m, i ∈ Br →
      (relOfPartial M (insert i Ir) (Br.erase i) Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ y i = 0 ∧
          p = (x, Function.update y i 0)}) ∧
    (∀ j : Fin n, j ∈ Bc →
      (relOfPartial M Ir Br (insert j Ic) (Bc.erase j) : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (Function.update x j 0, y)}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- introduce row
    intro i hiB hiI hrow
    have hrow0 : ∀ w : Fin n → F, (M *ᵥ w) i = 0 := fun w => by
      simp [Matrix.mulVec, dotProduct, hrow]
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, rut_mem, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, u, hu, h0, h1⟩
      have hyi : y i = 0 := by rw [← h1 i (Finset.mem_insert_self _ _)]; exact hrow0 _
      refine ⟨x, y, ⟨hx, fun k hk => ?_, u, hu, h0,
        fun k hk => h1 k (Finset.mem_insert_of_mem hk)⟩, rfl, (rut_upd y i hyi).symm⟩
      by_cases hki : k = i
      · subst hki; exact hyi
      · exact hy k (by simp [hki, hk])
    · rintro ⟨x', y', ⟨hx, hy, u, hu, h0, h1⟩, rfl, rfl⟩
      rw [rut_upd y' i (hy i hiB)]
      refine ⟨hx, fun k hk => hy k fun h => hk (Finset.mem_insert_of_mem h), u, hu, h0,
        fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hy k hiB]; exact hrow0 _
      · exact h1 k hk
  · -- introduce column
    intro j hjB hjI hcol
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, rut_mem, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, u, hu, h0, h1⟩
      have e : M *ᵥ (u + Function.update x j 0) = M *ᵥ (u + x) :=
        rut_col M j hcol _ _ fun k hk => by simp [Function.update, hk]
      refine ⟨Function.update x j 0, y, x j, ⟨fun k hk => ?_, hy, u, hu, ?_, ?_⟩, ?_, rfl⟩
      · by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]; exact hx k (by simp [hkj, hk])
      · rw [e]; exact h0
      · rw [e]; exact h1
      · simp
    · rintro ⟨x', y', v, ⟨hx, hy, u, hu, h0, h1⟩, rfl, rfl⟩
      have e : M *ᵥ (u + Function.update x' j v) = M *ᵥ (u + x') :=
        rut_col M j hcol _ _ fun k hk => by simp [Function.update, hk]
      refine ⟨fun k hk => ?_, hy, u, hu, ?_, ?_⟩
      · have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hkj]
        exact hx k fun h => hk (Finset.mem_insert_of_mem h)
      · rw [e]; exact h0
      · rw [e]; exact h1
  · -- assign
    intro i j α hi hj
    have hjI : j ∉ Ic := fun h => Finset.disjoint_left.1 hc h hj
    have hiI : i ∉ Ir := fun h => Finset.disjoint_left.1 hr h hi
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, rut_mem, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, u, hu, h0, h1⟩
      have huj : (u + x) j = x j := by simp [hu j hjI]
      refine ⟨x, y - Pi.single i (α * x j), ⟨hx, fun k hk => ?_, u, hu, fun k hk => ?_,
        fun k hk => ?_⟩, rfl, by simp⟩
      · have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp [hy k hk, hki]
      · have := h0 k hk
        rw [rut_single, huj] at this
        have hki : k ≠ i := fun h => hiI (h ▸ hk)
        simpa [hki] using this
      · have := h1 k hk
        rw [rut_single, huj] at this
        rw [Pi.sub_apply, ← this]; simp
    · rintro ⟨x', y', ⟨hx, hy, u, hu, h0, h1⟩, rfl, rfl⟩
      have huj : (u + x) j = x j := by simp [hu j hjI]
      refine ⟨hx, fun k hk => ?_, u, hu, fun k hk => ?_, fun k hk => ?_⟩
      · have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp [hy k hk, hki]
      · have hki : k ≠ i := fun h => hiI (h ▸ hk)
        rw [rut_single, huj]
        simp [hki, h0 k hk]
      · rw [rut_single, huj]
        simp [h1 k hk]
  · -- forget row
    intro i hi
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, rut_mem, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, u, hu, h0, h1⟩
      have hyi : y i = 0 := hy i (by simp)
      refine ⟨x, y, ⟨hx, fun k hk => hy k (fun h => hk (Finset.mem_of_mem_erase h)), u, hu,
        fun k hk => h0 k (Finset.mem_insert_of_mem hk), fun k hk => ?_⟩, hyi, rfl,
        (rut_upd y i hyi).symm⟩
      by_cases hki : k = i
      · subst hki; rw [hyi]; exact h0 k (Finset.mem_insert_self _ _)
      · exact h1 k (Finset.mem_erase.2 ⟨hki, hk⟩)
    · rintro ⟨x', y', ⟨hx, hy, u, hu, h0, h1⟩, hyi, rfl, rfl⟩
      rw [rut_upd y' i hyi]
      refine ⟨hx, fun k hk => ?_, u, hu, fun k hk => ?_,
        fun k hk => h1 k (Finset.mem_of_mem_erase hk)⟩
      · by_cases hki : k = i
        · subst hki; exact hyi
        · exact hy k fun h => hk (Finset.mem_erase.2 ⟨hki, h⟩)
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · rw [h1 k hi, hyi]
        · exact h0 k hk
  · -- forget column
    intro j hj
    have hjI : j ∉ Ic := fun h => Finset.disjoint_left.1 hc h hj
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, rut_mem, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, u, hu, h0, h1⟩
      have hxj : x j = 0 := hx j (by simp)
      have e : Function.update u j 0 + (x + Pi.single j (u j)) = u + x := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hxj]
        · simp [Function.update, hk]
      refine ⟨x + Pi.single j (u j), y, ⟨fun k hk => ?_, hy, Function.update u j 0,
        fun k hk => ?_, ?_, ?_⟩, ?_, rfl⟩
      · have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [hkj, hx k (fun h => hk (Finset.mem_of_mem_erase h))]
      · by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]; exact hu k (by simp [hkj, hk])
      · rw [e]; exact h0
      · rw [e]; exact h1
      · funext k
        by_cases hk : k = j
        · subst hk; simp [hxj]
        · simp [Function.update, hk]
    · rintro ⟨x', y', ⟨hx, hy, u, hu, h0, h1⟩, rfl, rfl⟩
      have e : (u + Pi.single j (x' j)) + Function.update x' j 0 = u + x' := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update, hk]
      refine ⟨fun k hk => ?_, hy, u + Pi.single j (x' j), fun k hk => ?_, ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          exact hx k fun h => hk (Finset.mem_erase.2 ⟨hkj, h⟩)
      · have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self _ _)
        simp [hkj, hu k (fun h => hk (Finset.mem_insert_of_mem h))]
      · rw [e]; exact h0
      · rw [e]; exact h1
