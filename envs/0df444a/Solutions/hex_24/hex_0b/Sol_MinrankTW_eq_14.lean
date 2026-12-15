-- Prove2me | solution 1 for MinrankTW.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:35:54.978912+00:00
-- url     : https://prove2.me/submissions/50f2b5ed-437a-40db-8f4f-7edd2135e76d

import Mathlib
import Definitions.hex_b6.hex_63.Def_MinrankTW_rankEnum
import Definitions.hex_f5.hex_29.Def_MinrankTW_relOfPartial
import Definitions.hex_5a.hex_12.Def_MinrankTW_interiorRank
import Definitions.hex_4d.hex_4a.Def_MinrankTW_NiceTree
import Definitions.hex_e5.hex_98.Def_MinrankTW_dpTable

open MinrankTW Matrix Polynomial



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

theorem rut_main {F : Type} [Field F] [Fintype F] {m n : ℕ}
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



section
variable {F : Type} [Field F] {m n : ℕ}

theorem ri_H {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] (S : Submodule F V) (f : V →ₗ[F] W) :
    Module.finrank F (S.map f) + Module.finrank F (S ⊓ LinearMap.ker f : Submodule F V) =
      Module.finrank F S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]

/-- restriction to rows in `B` of `M w`. -/
def riψ (M : Matrix (Fin m) (Fin n) F) (B : Finset (Fin m)) : (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun w k := if k ∈ B then (M *ᵥ w) k else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ B <;> simp [h, mulVec_add]
  map_smul' r w := by
    funext k; by_cases h : k ∈ B <;> simp [h, mulVec_smul]

def riπ (B : Finset (Fin n)) : (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun w j := if j ∈ B then w j else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ B <;> simp [h]
  map_smul' r w := by
    funext k; by_cases h : k ∈ B <;> simp [h]

def riS (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n)) :
    Submodule F (Fin n → F) :=
  LinearMap.ker (riπ (F := F) Cᶜ) ⊓ LinearMap.ker (riψ M I)

theorem ri_mem_kerψ (M : Matrix (Fin m) (Fin n) F) (B : Finset (Fin m)) (w : Fin n → F) :
    w ∈ LinearMap.ker (riψ M B) ↔ ∀ k ∈ B, (M *ᵥ w) k = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k hk
    have := congrFun h k
    simpa [riψ, hk] using this
  · intro h; funext k
    by_cases hk : k ∈ B
    · simp [riψ, hk, h k hk]
    · simp [riψ, hk]

theorem ri_mem_kerπ (B : Finset (Fin n)) (w : Fin n → F) :
    w ∈ LinearMap.ker (riπ (F := F) B) ↔ ∀ k ∈ B, w k = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k hk
    have := congrFun h k
    simpa [riπ, hk] using this
  · intro h; funext k
    by_cases hk : k ∈ B
    · simp [riπ, hk, h k hk]
    · simp [riπ, hk]

theorem ri_mem_S (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n))
    (w : Fin n → F) :
    w ∈ riS M I C ↔ (∀ j ∉ C, w j = 0) ∧ ∀ k ∈ I, (M *ᵥ w) k = 0 := by
  unfold riS
  rw [Submodule.mem_inf, ri_mem_kerψ, ri_mem_kerπ]
  simp

def riρ (C : Finset (Fin n)) : (C → F) →ₗ[F] (Fin n → F) where
  toFun v j := if h : j ∈ C then v ⟨j, h⟩ else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ C <;> simp [h]
  map_smul' r w := by
    funext k; by_cases h : k ∈ C <;> simp [h]

theorem ri_ρ_inj (C : Finset (Fin n)) : Function.Injective (riρ (F := F) C) := by
  intro v v' h
  funext ⟨j, hj⟩
  have := congrFun h j
  simpa [riρ, hj] using this

theorem ri_mulρ (M : Matrix (Fin m) (Fin n) F) (C : Finset (Fin n)) (v : C → F) (k : Fin m) :
    (M *ᵥ riρ C v) k = ∑ j : C, M k j * v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun j _ hj => by simp [riρ, hj]),
    ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [riρ]

theorem ri_N (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n)) :
    Module.finrank F (riS M I C) + interiorRank M I C = C.card := by
  set N := M.submatrix (fun i : I => (i : Fin m)) (fun j : C => (j : Fin n)) with hN
  have hS : riS M I C = (LinearMap.ker N.mulVecLin).map (riρ C) := by
    ext w
    rw [ri_mem_S, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      have hw : riρ C (fun j : C => w j) = w := by
        funext j; by_cases hj : j ∈ C
        · simp [riρ, hj]
        · simp [riρ, hj, h1 j hj]
      refine ⟨fun j : C => w j, ?_, hw⟩
      rw [LinearMap.mem_ker]
      funext ⟨k, hk⟩
      have := h2 k hk
      rw [← hw, ri_mulρ] at this
      simpa [hN, Matrix.mulVec, dotProduct] using this
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun j hj => by simp [riρ, hj], fun k hk => ?_⟩
      rw [ri_mulρ]
      rw [LinearMap.mem_ker] at hv
      have := congrFun hv ⟨k, hk⟩
      simpa [hN, Matrix.mulVec, dotProduct] using this
  have h3 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  rw [hS, (Submodule.equivMapOfInjective (riρ C) (ri_ρ_inj C) _).finrank_eq.symm]
  unfold interiorRank Matrix.rank
  rw [← hN]
  omega
end

section
variable {F : Type} [Field F] {m n : ℕ}

theorem ri_Z (M : Matrix (Fin m) (Fin n) F) (I B : Finset (Fin m)) (Ic Bc : Finset (Fin n)) :
    relZero (relOfPartial M I B Ic Bc) = (riS M I Ic).map (riψ M B) := by
  ext y
  rw [Submodule.mem_map]
  change (0, y) ∈ relOfPartial M I B Ic Bc ↔ _
  constructor
  · rintro ⟨_, hy, u, hu, h0, h1⟩
    simp only [add_zero] at h0 h1 hy
    refine ⟨u, (ri_mem_S M I Ic u).2 ⟨hu, h0⟩, ?_⟩
    funext k
    by_cases hk : k ∈ B
    · simp [riψ, hk, h1 k hk]
    · simp [riψ, hk, hy k hk]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := (ri_mem_S M I Ic u).1 hu
    refine ⟨fun _ _ => rfl, fun i hi => by simp [riψ, hi], u, h1, fun i hi => ?_, fun i hi => ?_⟩
    · simpa using h2 i hi
    · simp [riψ, hi]

theorem ri_G (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (C B : Finset (Fin n))
    (hd : Disjoint C B) :
    relDom (relOfPartial M Ir Br C B) = (riS M Ir (C ∪ B)).map (riπ B) := by
  ext x
  unfold relDom
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hx, hy, u, hu, h0, h1⟩, rfl⟩
    simp only [LinearMap.fst_apply] at hx h0 h1 ⊢
    refine ⟨u + x', (ri_mem_S _ _ _ _).2 ⟨fun j hj => ?_, h0⟩, ?_⟩
    · have a : j ∉ C := fun h => hj (Finset.mem_union_left _ h)
      have b : j ∉ B := fun h => hj (Finset.mem_union_right _ h)
      simp [hu j a, hx j b]
    · funext j
      by_cases hj : j ∈ B
      · have a : j ∉ C := fun h => Finset.disjoint_left.1 hd h hj
        simp [riπ, hj, hu j a]
      · simp [riπ, hj, hx j hj]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (ri_mem_S _ _ _ _).1 hw
    have e : (fun j => if j ∈ B then 0 else w j) + riπ B w = w := by
      funext j; by_cases hj : j ∈ B <;> simp [riπ, hj]
    refine ⟨(riπ B w, fun i => if i ∈ Br then (M *ᵥ w) i else 0),
      ⟨fun j hj => by simp [riπ, hj], fun i hi => by simp [hi],
        fun j => if j ∈ B then 0 else w j, fun j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩, rfl⟩
    · by_cases hjB : j ∈ B
      · simp [hjB]
      · simp [hjB, h1 j (by simp [hj, hjB])]
    · dsimp only; rw [e]; exact h2 i hi
    · dsimp only; rw [e]; simp [hi]

def rif (M : Matrix (Fin m) (Fin n) F) (i : Fin m) : (Fin n → F) →ₗ[F] F :=
  (LinearMap.proj i) ∘ₗ M.mulVecLin

theorem ri_le_one {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule F V) (f : V →ₗ[F] F) :
    Module.finrank F S ≤ Module.finrank F (S ⊓ LinearMap.ker f : Submodule F V) + 1 := by
  have h := ri_H S f
  have h1 : Module.finrank F (S.map f) ≤ 1 := by
    have := Submodule.finrank_le (S.map f)
    simpa using this
  omega

end

theorem ri_main {F : Type} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (hr : Disjoint Ir Br) (hc : Disjoint Ic Bc) :
    (∀ (i : Fin m) (j : Fin n) (α : F), i ∈ Br → j ∈ Bc →
      interiorRank (M + Matrix.single i j α) Ir Ic = interiorRank M Ir Ic) ∧
    (∀ i : Fin m, i ∈ Br →
      ((interiorRank M (insert i Ir) Ic : ℤ) - interiorRank M Ir Ic =
        (Module.finrank F (relZero (relOfPartial M Ir Br Ic Bc)) : ℤ) -
          Module.finrank F (relZero (relOfPartial M (insert i Ir) (Br.erase i) Ic Bc))) ∧
      (interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic ∨
        interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic + 1)) ∧
    (∀ j : Fin n, j ∈ Bc →
      ((interiorRank M Ir (insert j Ic) : ℤ) - interiorRank M Ir Ic =
        1 + (Module.finrank F (relDom (relOfPartial M Ir Br (insert j Ic) (Bc.erase j))) : ℤ) -
          Module.finrank F (relDom (relOfPartial M Ir Br Ic Bc))) ∧
      (interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic ∨
        interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j α hi hj
    unfold interiorRank
    congr 1
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have hai : i ≠ a := fun h => Finset.disjoint_left.1 hr ha (h ▸ hi)
    simp [Matrix.single_apply, hai]
  · intro i hi
    have hZ := ri_H (riS M Ir Ic) (riψ M Br)
    have hZ' := ri_H (riS M (insert i Ir) Ic) (riψ M (Br.erase i))
    rw [← ri_Z M Ir Br Ic Bc] at hZ
    rw [← ri_Z M (insert i Ir) (Br.erase i) Ic Bc] at hZ'
    have hK2 : (riS M Ir Ic ⊓ LinearMap.ker (riψ M Br) : Submodule F (Fin n → F)) =
        riS M (insert i Ir) Ic ⊓ LinearMap.ker (riψ M (Br.erase i)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, ri_mem_kerψ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, fun k hk => ?_⟩, fun k hk => h3 k (Finset.mem_of_mem_erase hk)⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact h3 k hi
        · exact h2 k hk
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, fun k hk => h2 k (Finset.mem_insert_of_mem hk)⟩, fun k hk => ?_⟩
        by_cases hki : k = i
        · subst hki; exact h2 k (Finset.mem_insert_self _ _)
        · exact h3 k (Finset.mem_erase.2 ⟨hki, hk⟩)
    rw [hK2] at hZ
    have hN := ri_N M Ir Ic
    have hN' := ri_N M (insert i Ir) Ic
    have hK3 : riS M (insert i Ir) Ic =
        (riS M Ir Ic ⊓ LinearMap.ker (rif M i) : Submodule F (Fin n → F)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, LinearMap.mem_ker, rif, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun k hk => h2 k (Finset.mem_insert_of_mem hk)⟩,
          h2 i (Finset.mem_insert_self _ _)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact h3
        · exact h2 k hk
    have hle := ri_le_one (riS M Ir Ic) (rif M i)
    rw [← hK3] at hle
    have hmono : Module.finrank F (riS M (insert i Ir) Ic) ≤ Module.finrank F (riS M Ir Ic) := by
      apply Submodule.finrank_mono
      rw [hK3]; exact inf_le_left
    constructor
    · omega
    · omega
  · intro j hj
    have hjI : j ∉ Ic := fun h => Finset.disjoint_left.1 hc h hj
    have hd' : Disjoint (insert j Ic) (Bc.erase j) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Finset.notMem_erase _ _ hk'
      · exact Finset.disjoint_left.1 hc hk (Finset.mem_of_mem_erase hk')
    have hun : insert j Ic ∪ Bc.erase j = Ic ∪ Bc := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | h) | ⟨_, h⟩)
        · exact Or.inr hj
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases hk : k = j
          · exact Or.inl (Or.inl hk)
          · exact Or.inr ⟨hk, h⟩
    have hK1 : ∀ (C B : Finset (Fin n)), Disjoint C B →
        (riS M Ir (C ∪ B) ⊓ LinearMap.ker (riπ (F := F) B) : Submodule F (Fin n → F)) =
          riS M Ir C := by
      intro C B hd
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, ri_mem_kerπ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun k hk => ?_, h2⟩
        by_cases hkB : k ∈ B
        · exact h3 k hkB
        · exact h1 k (by simp [hk, hkB])
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun k hk => h1 k fun h => hk (Finset.mem_union_left _ h), h2⟩,
          fun k hk => h1 k fun h => Finset.disjoint_left.1 hd h hk⟩
    have hG := ri_H (riS M Ir (Ic ∪ Bc)) (riπ (F := F) Bc)
    rw [← ri_G M Ir Br Ic Bc hc, hK1 Ic Bc hc] at hG
    have hG' := ri_H (riS M Ir (insert j Ic ∪ Bc.erase j)) (riπ (F := F) (Bc.erase j))
    rw [← ri_G M Ir Br (insert j Ic) (Bc.erase j) hd', hK1 _ _ hd', hun] at hG'
    have hN := ri_N M Ir Ic
    have hN' := ri_N M Ir (insert j Ic)
    rw [Finset.card_insert_of_notMem hjI] at hN'
    have hK4 : riS M Ir Ic =
        (riS M Ir (insert j Ic) ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j) :
          Submodule F (Fin n → F)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, LinearMap.mem_ker, LinearMap.proj_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun k hk => h1 k fun h => hk (Finset.mem_insert_of_mem h), h2⟩, h1 j hjI⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun k hk => ?_, h2⟩
        by_cases hkj : k = j
        · subst hkj; exact h3
        · exact h1 k (by simp [hkj, hk])
    have hle := ri_le_one (riS M Ir (insert j Ic))
      (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j)
    rw [← hK4] at hle
    have hmono : Module.finrank F (riS M Ir Ic) ≤ Module.finrank F (riS M Ir (insert j Ic)) := by
      apply Submodule.finrank_mono
      rw [hK4]; exact inf_le_left
    constructor
    · omega
    · omega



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

theorem js_main {F : Type} [Field F] [Fintype F] {m n : ℕ} (Mu Mv : Matrix (Fin m) (Fin n) F)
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


section e14A
variable {F : Type} [Field F] {m n : ℕ}

theorem e14_zeroAt {ι : Type} [DecidableEq ι] (k : ι) (y : ι → F) :
    zeroAt (F := F) k y = Function.update y k 0 := by
  funext l
  by_cases h : l = k
  · simp [zeroAt, h]
  · simp [zeroAt, h]

theorem e14_A1 (i : Fin m) (R : Submodule F ((Fin n → F) × (Fin m → F))) :
    (introRowRel i R : Set ((Fin n → F) × (Fin m → F))) =
      {p | ∃ x y, (x, y) ∈ R ∧ p = (x, Function.update y i 0)} := by
  ext p
  simp only [introRowRel, SetLike.mem_coe, Submodule.mem_map, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨x, y, h, by simp [e14_zeroAt]⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨(x, y), h, by simp [e14_zeroAt]⟩

theorem e14_A5 (j : Fin n) (R : Submodule F ((Fin n → F) × (Fin m → F))) :
    (forgetColRel j R : Set ((Fin n → F) × (Fin m → F))) =
      {p | ∃ x y, (x, y) ∈ R ∧ p = (Function.update x j 0, y)} := by
  ext p
  simp only [forgetColRel, SetLike.mem_coe, Submodule.mem_map, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨x, y, h, by simp [e14_zeroAt]⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨(x, y), h, by simp [e14_zeroAt]⟩

theorem e14_A4 (i : Fin m) (R : Submodule F ((Fin n → F) × (Fin m → F))) :
    (forgetRowRel i R : Set ((Fin n → F) × (Fin m → F))) =
      {p | ∃ x y, (x, y) ∈ R ∧ y i = 0 ∧ p = (x, Function.update y i 0)} := by
  ext p
  simp only [forgetRowRel, SetLike.mem_coe, Submodule.mem_map, Set.mem_setOf_eq,
    Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, h0⟩, rfl⟩
    exact ⟨x, y, h, by simpa using h0, by simp [e14_zeroAt]⟩
  · rintro ⟨x, y, h, h0, rfl⟩
    exact ⟨(x, y), ⟨h, by simpa using h0⟩, by simp [e14_zeroAt]⟩

theorem e14_A3 (i : Fin m) (j : Fin n) (α : F) (R : Submodule F ((Fin n → F) × (Fin m → F))) :
    (assignRel i j α R : Set ((Fin n → F) × (Fin m → F))) =
      {p | ∃ x y, (x, y) ∈ R ∧ p = (x, y + Pi.single i (α * x j))} := by
  ext p
  simp only [assignRel, SetLike.mem_coe, Submodule.mem_map, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨x, y, h, by simp⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨(x, y), h, by simp⟩

theorem e14_A2 (j : Fin n) (R : Submodule F ((Fin n → F) × (Fin m → F))) :
    (introColRel j R : Set ((Fin n → F) × (Fin m → F))) =
      {p | ∃ x y, ∃ v : F, (x, y) ∈ R ∧ p = (Function.update x j v, y)} := by
  ext p
  simp only [introColRel, SetLike.mem_coe, Set.mem_setOf_eq, Submodule.mem_sup,
    Submodule.mem_map, Submodule.mem_span_singleton]
  have key : ∀ (x : Fin n → F) (v : F), Function.update x j 0 + v • (Pi.single j 1 : Fin n → F) =
      Function.update x j v := by
    intro x v; funext l
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, h, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    refine ⟨x, y, v, h, ?_⟩
    simp [e14_zeroAt, key]
  · rintro ⟨x, y, v, h, rfl⟩
    refine ⟨_, ⟨(x, y), h, rfl⟩, _, ⟨v, rfl⟩, ?_⟩
    simp [e14_zeroAt, key]

open Classical in
theorem e14_L1 {ι A κ : Type} [Finite ι] [AddCommMonoid A] (𝓜 : Finset κ) (r : κ → ι)
    (φ : ι → ι) (R' : ι) (g : ι → κ → A) :
    ∑ᶠ (R : ι) (_ : φ R = R'), ∑ M ∈ 𝓜.filter (fun M => r M = R), g R M =
      ∑ M ∈ 𝓜.filter (fun M => φ (r M) = R'), g (r M) M := by
  haveI := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  simp only [finsum_eq_if]
  calc ∑ R : ι, (if φ R = R' then ∑ M ∈ 𝓜.filter (fun M => r M = R), g R M else 0)
      = ∑ R : ι, ∑ M ∈ 𝓜, (if φ R = R' ∧ r M = R then g R M else 0) := by
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases h : φ R = R'
        · rw [if_pos h, Finset.sum_filter]
          refine Finset.sum_congr rfl fun M _ => ?_
          simp [h]
        · simp [h]
    _ = ∑ M ∈ 𝓜, ∑ R : ι, (if φ R = R' ∧ r M = R then g R M else 0) := Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [Finset.sum_eq_single (r M)]
        · simp
        · intro R _ hR
          have : ¬ r M = R := fun h => hR h.symm
          simp [this]
        · simp

theorem e14_inv (t : NiceTree m n) (ht : t.WF) :
    Disjoint t.forgottenRows t.bagRows ∧ Disjoint t.forgottenCols t.bagCols ∧
    ∀ p ∈ t.assigned, (p.1 ∈ t.bagRows ∨ p.1 ∈ t.forgottenRows) ∧
      (p.2 ∈ t.bagCols ∨ p.2 ∈ t.forgottenCols) := by
  induction t with
  | leaf => simp [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned]
  | introRow i t ih =>
    obtain ⟨h, h1, h2⟩ := ht
    obtain ⟨a, b, c⟩ := ih h
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_insert] at *
    grind
  | introCol i t ih =>
    obtain ⟨h, h1, h2⟩ := ht
    obtain ⟨a, b, c⟩ := ih h
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_insert] at *
    grind
  | assign i j t ih =>
    obtain ⟨h, h1, h2, h3⟩ := ht
    obtain ⟨a, b, c⟩ := ih h
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_insert] at *
    grind
  | forgetRow i t ih =>
    obtain ⟨h, h1⟩ := ht
    obtain ⟨a, b, c⟩ := ih h
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_erase] at *
    grind
  | forgetCol i t ih =>
    obtain ⟨h, h1⟩ := ht
    obtain ⟨a, b, c⟩ := ih h
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_erase] at *
    grind
  | join t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, e1, e2, d1, d2, d3⟩ := ht
    obtain ⟨a, b, c⟩ := ih₁ h1
    obtain ⟨a', b', c'⟩ := ih₂ h2
    simp only [NiceTree.forgottenRows, NiceTree.bagRows, NiceTree.forgottenCols,
      NiceTree.bagCols, NiceTree.assigned, Finset.disjoint_left, Finset.mem_union] at *
    rw [← e1] at a' c'
    rw [← e2] at b' c'
    grind

end e14A

section e14B
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}

def e14Adm (S : Fin m → Fin n → Finset F) (Ω : Finset (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, ((i, j) ∈ Ω → M i j ∈ S i j) ∧ ((i, j) ∉ Ω → M i j = 0)

open Classical in
noncomputable def e14restr {F : Type} [Field F] {m n : ℕ} (Ω : Finset (Fin m × Fin n))
    (N : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  fun i j => if (i, j) ∈ Ω then N i j else 0

open Classical in
theorem e14_step {κ ι : Type} [Finite ι] (𝓜 : Finset κ) (r r' : κ → ι) (k k' : κ → ℕ)
    (φ : ι → ι) (c : ι → ι → ℕ) (f : ι → ℕ[X])
    (hf : ∀ R, f R = ∑ M ∈ 𝓜.filter (fun M => r M = R), X ^ k M)
    (h1 : ∀ M ∈ 𝓜, φ (r M) = r' M) (h2 : ∀ M ∈ 𝓜, c (r M) (r' M) + k M = k' M) (R' : ι) :
    ∑ᶠ (R : ι) (_ : φ R = R'), X ^ c R R' * f R =
      ∑ M ∈ 𝓜.filter (fun M => r' M = R'), X ^ k' M := by
  simp only [hf, Finset.mul_sum]
  rw [e14_L1 𝓜 r φ R' (fun R M => X ^ c R R' * X ^ k M)]
  refine Finset.sum_congr (Finset.filter_congr fun M hM => by rw [h1 M hM]) fun M hM => ?_
  obtain ⟨hM1, hM2⟩ := Finset.mem_filter.1 hM
  rw [← pow_add, ← h2 M hM1, hM2]

open Classical in
theorem e14_step0 {κ ι : Type} [Finite ι] (𝓜 : Finset κ) (r r' : κ → ι) (k k' : κ → ℕ)
    (φ : ι → ι) (f : ι → ℕ[X])
    (hf : ∀ R, f R = ∑ M ∈ 𝓜.filter (fun M => r M = R), X ^ k M)
    (h1 : ∀ M ∈ 𝓜, φ (r M) = r' M) (h2 : ∀ M ∈ 𝓜, k M = k' M) (R' : ι) :
    ∑ᶠ (R : ι) (_ : φ R = R'), f R =
      ∑ M ∈ 𝓜.filter (fun M => r' M = R'), X ^ k' M := by
  have := e14_step 𝓜 r r' k k' φ (fun _ _ => 0) f hf h1 (fun M hM => by simpa using h2 M hM) R'
  simpa using this

open Classical in
theorem e14_L2 {κ₁ κ₂ ι A : Type} [Finite ι] [CommSemiring A] (𝓜₁ : Finset κ₁) (𝓜₂ : Finset κ₂)
    (r₁ : κ₁ → ι) (r₂ : κ₂ → ι) (J : ι → ι → ι) (R : ι) (a : κ₁ → A) (b : κ₂ → A) :
    ∑ᶠ (R₁ : ι) (R₂ : ι) (_ : J R₁ R₂ = R),
        (∑ M ∈ 𝓜₁.filter (fun M => r₁ M = R₁), a M) * (∑ M ∈ 𝓜₂.filter (fun M => r₂ M = R₂), b M) =
      ∑ p ∈ (𝓜₁ ×ˢ 𝓜₂).filter (fun p => J (r₁ p.1) (r₂ p.2) = R), a p.1 * b p.2 := by
  haveI := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  simp only [finsum_eq_sum_of_fintype, finsum_eq_if]
  rw [← Finset.sum_product']
  calc ∑ q ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), (if J q.1 q.2 = R then
        (∑ M ∈ 𝓜₁.filter (fun M => r₁ M = q.1), a M) *
          (∑ M ∈ 𝓜₂.filter (fun M => r₂ M = q.2), b M) else 0)
      = ∑ q ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ∑ p ∈ 𝓜₁ ×ˢ 𝓜₂,
          (if J q.1 q.2 = R ∧ r₁ p.1 = q.1 ∧ r₂ p.2 = q.2 then a p.1 * b p.2 else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hJ : J q.1 q.2 = R
        · rw [if_pos hJ, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum,
            ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : r₁ p.1 = q.1 <;> by_cases h2 : r₂ p.2 = q.2 <;> simp [h1, h2, hJ]
        · simp [hJ]
    _ = ∑ p ∈ 𝓜₁ ×ˢ 𝓜₂, ∑ q ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
          (if J q.1 q.2 = R ∧ r₁ p.1 = q.1 ∧ r₂ p.2 = q.2 then a p.1 * b p.2 else 0) :=
        Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (r₁ p.1, r₂ p.2)]
        · simp
        · rintro ⟨q1, q2⟩ _ hq
          have : ¬ (r₁ p.1 = q1 ∧ r₂ p.2 = q2) := fun h => hq (by rw [h.1, h.2])
          simp only [this, and_false, if_false]
        · simp

theorem e14_bot (M : Matrix (Fin m) (Fin n) F) (Ir : Finset (Fin m)) (Ic : Finset (Fin n)) :
    relOfPartial M Ir ∅ Ic ∅ = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ ⟨hx, hy, -⟩
  rw [Submodule.mem_bot]
  apply Prod.ext
  · funext j; exact hx j (Finset.notMem_empty j)
  · funext i; exact hy i (Finset.notMem_empty i)

instance e14_fin : Finite (Submodule F ((Fin n → F) × (Fin m → F))) :=
  Finite.of_injective (fun R => (R : Set ((Fin n → F) × (Fin m → F)))) SetLike.coe_injective

open Classical in
theorem e14_main (S : Fin m → Fin n → Finset F) (t : NiceTree m n) (ht : t.WF) :
    ∀ R : Submodule F ((Fin n → F) × (Fin m → F)),
      dpTable S t R =
        ∑ M ∈ ((Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).filter
            (fun M => e14Adm S t.assigned M)).filter (fun M =>
            relOfPartial M t.forgottenRows t.bagRows t.forgottenCols t.bagCols = R),
          X ^ interiorRank M t.forgottenRows t.forgottenCols := by
  induction t with
  | leaf =>
    intro R
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    have h0 : ∀ M : Matrix (Fin m) (Fin n) F, interiorRank M ∅ ∅ = 0 := by
      intro M
      unfold interiorRank
      have := Matrix.rank_le_card_width
        (M.submatrix (fun i : (∅ : Finset (Fin m)) => (i : Fin m))
          (fun j : (∅ : Finset (Fin n)) => (j : Fin n)))
      simpa using this
    simp only [h0, pow_zero, e14_bot]
    have hA : ∀ M : Matrix (Fin m) (Fin n) F, e14Adm S ∅ M ↔ M = 0 := by
      intro M
      constructor
      · intro h; ext i j; exact (h i j).2 (Finset.notMem_empty _)
      · rintro rfl i j; exact ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => rfl⟩
    by_cases hR : R = ⊥
    · subst hR
      rw [if_pos rfl, Finset.sum_const, Finset.filter_true_of_mem (fun _ _ => rfl)]
      simp [hA, Finset.filter_eq']
    · rw [if_neg hR, Finset.filter_false_of_mem (fun _ _ h => hR h.symm), Finset.sum_empty]
  | introRow i t ih =>
    intro R'
    obtain ⟨h, h1, h2⟩ := ht
    obtain ⟨ia, ib, ic⟩ := e14_inv t h
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    refine e14_step0 _ _ _ _ _ (introRowRel i) _ (ih h) (fun M hM => ?_) (fun M hM => rfl) R'
    have hA : e14Adm S t.assigned M := (Finset.mem_filter.1 hM).2
    have hrow : ∀ j, M i j = 0 := fun j => (hA i j).2 fun hmem => by
      rcases (ic _ hmem).1 with h' | h'
      · exact h1 h'
      · exact h2 h'
    exact SetLike.coe_injective (by
      rw [e14_A1]; exact ((rut_main M _ _ _ _ ia ib).1 i h1 h2 hrow).symm)
  | introCol j t ih =>
    intro R'
    obtain ⟨h, h1, h2⟩ := ht
    obtain ⟨ia, ib, ic⟩ := e14_inv t h
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    refine e14_step0 _ _ _ _ _ (introColRel j) _ (ih h) (fun M hM => ?_) (fun M hM => rfl) R'
    have hA : e14Adm S t.assigned M := (Finset.mem_filter.1 hM).2
    have hcol : ∀ i, M i j = 0 := fun i => (hA i j).2 fun hmem => by
      rcases (ic _ hmem).2 with h' | h'
      · exact h1 h'
      · exact h2 h'
    exact SetLike.coe_injective (by
      rw [e14_A2]; exact ((rut_main M _ _ _ _ ia ib).2.1 j h1 h2 hcol).symm)
  | forgetRow i t ih =>
    intro R'
    obtain ⟨h, h1⟩ := ht
    obtain ⟨ia, ib, ic⟩ := e14_inv t h
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    have hrel : ∀ M : Matrix (Fin m) (Fin n) F,
        forgetRowRel i (relOfPartial M t.forgottenRows t.bagRows t.forgottenCols t.bagCols) =
          relOfPartial M (insert i t.forgottenRows) (t.bagRows.erase i) t.forgottenCols
            t.bagCols := fun M => SetLike.coe_injective (by
      rw [e14_A4]; exact ((rut_main M _ _ _ _ ia ib).2.2.2.1 i h1).symm)
    refine e14_step _ _ _ _ _ (forgetRowRel i)
      (fun R R' => Module.finrank F (relZero R) - Module.finrank F (relZero R')) _ (ih h)
      (fun M hM => hrel M) (fun M hM => ?_) R'
    obtain ⟨e1, e2⟩ := (ri_main M _ _ _ _ ia ib).2.1 i h1
    omega
  | forgetCol j t ih =>
    intro R'
    obtain ⟨h, h1⟩ := ht
    obtain ⟨ia, ib, ic⟩ := e14_inv t h
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    have hrel : ∀ M : Matrix (Fin m) (Fin n) F,
        forgetColRel j (relOfPartial M t.forgottenRows t.bagRows t.forgottenCols t.bagCols) =
          relOfPartial M t.forgottenRows t.bagRows (insert j t.forgottenCols)
            (t.bagCols.erase j) := fun M => SetLike.coe_injective (by
      rw [e14_A5]; exact ((rut_main M _ _ _ _ ia ib).2.2.2.2 j h1).symm)
    refine e14_step _ _ _ _ _ (forgetColRel j)
      (fun R R' => 1 + Module.finrank F (relDom R') - Module.finrank F (relDom R)) _ (ih h)
      (fun M hM => hrel M) (fun M hM => ?_) R'
    obtain ⟨e1, e2⟩ := (ri_main M _ _ _ _ ia ib).2.2 j h1
    omega
  | assign i j t ih =>
    intro R'
    obtain ⟨h, hi, hj, hnot⟩ := ht
    obtain ⟨ia, ib, ic⟩ := e14_inv t h
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    have hL : ∀ a : F, ∑ᶠ (R : Submodule F ((Fin n → F) × (Fin m → F)))
        (_ : assignRel i j a R = R'), dpTable S t R =
        ∑ M ∈ ((Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).filter
            (fun M => e14Adm S t.assigned M)).filter (fun M =>
            relOfPartial (M + Matrix.single i j a) t.forgottenRows t.bagRows t.forgottenCols
              t.bagCols = R'),
          X ^ interiorRank (M + Matrix.single i j a) t.forgottenRows t.forgottenCols := by
      intro a
      refine e14_step0 _ _ _ _ _ (assignRel i j a) _ (ih h) (fun M hM => ?_) (fun M hM => ?_) R'
      · exact SetLike.coe_injective (by
          rw [e14_A3]; exact ((rut_main M _ _ _ _ ia ib).2.2.1 i j a hi hj).symm)
      · exact ((ri_main M _ _ _ _ ia ib).1 i j a hi hj).symm
    simp only [hL]
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
      (g := fun N : Matrix (Fin m) (Fin n) F => N i j) (t := S i j) (fun N hN => ?_) _)
    swap
    · have hA := (Finset.mem_filter.1 (Finset.mem_filter.1 hN).1).2
      exact (hA i j).1 (Finset.mem_insert_self _ _)
    refine Finset.sum_congr rfl fun a ha => ?_
    refine Finset.sum_equiv (Equiv.addRight (Matrix.single i j a)) (fun M => ?_) (fun M _ => rfl)
    have hE : ∀ i' j', (M + Matrix.single i j a) i' j' =
        M i' j' + if (i = i' ∧ j = j') then a else 0 := by
      intro i' j'; simp [Matrix.single_apply]
    have key : e14Adm S t.assigned M ↔
        e14Adm S (insert (i, j) t.assigned) (M + Matrix.single i j a) ∧
          (M + Matrix.single i j a) i j = a := by
      constructor
      · intro hA
        have h0 : M i j = 0 := (hA i j).2 hnot
        refine ⟨fun i' j' => ?_, by rw [hE, h0]; simp⟩
        by_cases hp : i = i' ∧ j = j'
        · obtain ⟨rfl, rfl⟩ := hp
          rw [hE, h0]
          simp only [and_self, if_true, zero_add]
          exact ⟨fun _ => ha, fun hn => absurd (Finset.mem_insert_self _ _) hn⟩
        · rw [hE, if_neg hp, add_zero]
          refine ⟨fun hmem => (hA i' j').1 ?_, fun hn => (hA i' j').2 fun hm =>
            hn (Finset.mem_insert_of_mem hm)⟩
          rcases Finset.mem_insert.1 hmem with heq | hm
          · exact absurd ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩ hp
          · exact hm
      · rintro ⟨hA', hij⟩ i' j'
        by_cases hp : i = i' ∧ j = j'
        · obtain ⟨rfl, rfl⟩ := hp
          rw [hE] at hij
          simp only [and_self, if_true] at hij
          exact ⟨fun hmem => absurd hmem hnot, fun _ => by simpa using hij⟩
        · have hv := hA' i' j'
          rw [hE, if_neg hp, add_zero] at hv
          refine ⟨fun hmem => hv.1 (Finset.mem_insert_of_mem hmem), fun hn => hv.2 fun hm => ?_⟩
          rcases Finset.mem_insert.1 hm with heq | hm
          · exact hp ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
          · exact hn hm
    refine ⟨fun hM => ?_, fun hM => ?_⟩
    · obtain ⟨hM1, hP⟩ := Finset.mem_filter.1 hM
      have hA := (Finset.mem_filter.1 hM1).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, (key.1 hA).1⟩, hP⟩, (key.1 hA).2⟩
    · obtain ⟨hM1, hij⟩ := Finset.mem_filter.1 hM
      obtain ⟨hM2, hP⟩ := Finset.mem_filter.1 hM1
      have hA := (Finset.mem_filter.1 hM2).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, key.2 ⟨hA, hij⟩⟩, hP⟩
  | join t₁ t₂ ih₁ ih₂ =>
    intro R
    obtain ⟨h1, h2, e1, e2, d1, d2, d3⟩ := ht
    obtain ⟨ia₁, ib₁, ic₁⟩ := e14_inv t₁ h1
    obtain ⟨ia₂, ib₂, ic₂⟩ := e14_inv t₂ h2
    rw [← e1] at ia₂ ic₂
    rw [← e2] at ib₂ ic₂
    have ih₂' := ih₂ h2
    rw [← e1, ← e2] at ih₂'
    simp only [dpTable, NiceTree.assigned, NiceTree.forgottenRows, NiceTree.bagRows,
      NiceTree.forgottenCols, NiceTree.bagCols]
    unfold joinConv
    simp only [ih₁ h1, ih₂']
    refine Eq.trans (e14_L2 _ _ (fun M : Matrix (Fin m) (Fin n) F =>
        relOfPartial M t₁.forgottenRows t₁.bagRows t₁.forgottenCols t₁.bagCols)
      (fun M : Matrix (Fin m) (Fin n) F =>
        relOfPartial M t₂.forgottenRows t₁.bagRows t₂.forgottenCols t₁.bagCols) relJoin R
      (fun M => X ^ interiorRank M t₁.forgottenRows t₁.forgottenCols)
      (fun M => X ^ interiorRank M t₂.forgottenRows t₂.forgottenCols)) ?_
    have hjs : ∀ M₁ M₂ : Matrix (Fin m) (Fin n) F, e14Adm S t₁.assigned M₁ →
        e14Adm S t₂.assigned M₂ →
        relOfPartial (M₁ + M₂) (t₁.forgottenRows ∪ t₂.forgottenRows) t₁.bagRows
            (t₁.forgottenCols ∪ t₂.forgottenCols) t₁.bagCols =
          relJoin (relOfPartial M₁ t₁.forgottenRows t₁.bagRows t₁.forgottenCols t₁.bagCols)
            (relOfPartial M₂ t₂.forgottenRows t₁.bagRows t₂.forgottenCols t₁.bagCols) ∧
        interiorRank (M₁ + M₂) (t₁.forgottenRows ∪ t₂.forgottenRows)
            (t₁.forgottenCols ∪ t₂.forgottenCols) =
          interiorRank M₁ t₁.forgottenRows t₁.forgottenCols +
            interiorRank M₂ t₂.forgottenRows t₂.forgottenCols := by
      intro M₁ M₂ hA₁ hA₂
      refine (js_main M₁ M₂ _ _ _ _ _ _ d1 d2 (Finset.disjoint_union_left.2 ⟨ia₁, ia₂⟩)
        (Finset.disjoint_union_left.2 ⟨ib₁, ib₂⟩) ?_ ?_ t₁.assigned t₂.assigned d3
        (fun i j => (hA₁ i j).2) (fun i j => (hA₂ i j).2)).2
      · intro i j hij
        refine (hA₁ i j).2 fun hmem => ?_
        obtain ⟨hr', hc'⟩ := ic₁ (i, j) hmem
        rcases hij with hi | hj
        · rcases hr' with hb | hf
          · exact Finset.disjoint_left.1 ia₂ hi hb
          · exact Finset.disjoint_left.1 d1 hf hi
        · rcases hc' with hb | hf
          · exact Finset.disjoint_left.1 ib₂ hj hb
          · exact Finset.disjoint_left.1 d2 hf hj
      · intro i j hij
        refine (hA₂ i j).2 fun hmem => ?_
        obtain ⟨hr', hc'⟩ := ic₂ (i, j) hmem
        rcases hij with hi | hj
        · rcases hr' with hb | hf
          · exact Finset.disjoint_left.1 ia₁ hi hb
          · exact Finset.disjoint_left.1 d1 hi hf
        · rcases hc' with hb | hf
          · exact Finset.disjoint_left.1 ib₁ hj hb
          · exact Finset.disjoint_left.1 d2 hj hf
    have hright : ∀ N : Matrix (Fin m) (Fin n) F, e14Adm S (t₁.assigned ∪ t₂.assigned) N →
        e14restr t₁.assigned N + e14restr t₂.assigned N = N := by
      intro N hN
      ext i j
      by_cases q1 : (i, j) ∈ t₁.assigned
      · have q2 : (i, j) ∉ t₂.assigned := Finset.disjoint_left.1 d3 q1
        simp [e14restr, q1, q2]
      · by_cases q2 : (i, j) ∈ t₂.assigned
        · simp [e14restr, q1, q2]
        · have := (hN i j).2 (by simp [q1, q2])
          simp [e14restr, q1, q2, this]
    have hAr : ∀ (Ω Ω' : Finset (Fin m × Fin n)) (N : Matrix (Fin m) (Fin n) F), Ω ⊆ Ω' →
        e14Adm S Ω' N → e14Adm S Ω (e14restr Ω N) := by
      intro Ω Ω' N hsub hN i j
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · simp only [e14restr, hm, if_true]; exact (hN i j).1 (hsub hm)
      · simp only [e14restr, hm, if_false]
    refine Finset.sum_nbij' (fun p => p.1 + p.2)
      (fun N => (e14restr t₁.assigned N, e14restr t₂.assigned N)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨M₁, M₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hA₁, hA₂⟩, hR⟩ := hp
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun i j => ⟨fun hm => ?_, fun hm => ?_⟩⟩, (hjs M₁ M₂ hA₁ hA₂).1.trans hR⟩
      · rcases Finset.mem_union.1 hm with q | q
        · have : M₂ i j = 0 := (hA₂ i j).2 (Finset.disjoint_left.1 d3 q)
          show M₁ i j + M₂ i j ∈ S i j
          rw [this, add_zero]; exact (hA₁ i j).1 q
        · have : M₁ i j = 0 := (hA₁ i j).2 (Finset.disjoint_right.1 d3 q)
          show M₁ i j + M₂ i j ∈ S i j
          rw [this, zero_add]; exact (hA₂ i j).1 q
      · show M₁ i j + M₂ i j = 0
        rw [(hA₁ i j).2 fun q => hm (Finset.mem_union_left _ q),
          (hA₂ i j).2 fun q => hm (Finset.mem_union_right _ q), add_zero]
    · intro N hN
      obtain ⟨hN1, hR⟩ := Finset.mem_filter.1 hN
      have hA := (Finset.mem_filter.1 hN1).2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have a1 := hAr _ _ N Finset.subset_union_left hA
      have a2 := hAr _ _ N Finset.subset_union_right hA
      refine ⟨⟨a1, a2⟩, ?_⟩
      rw [← (hjs _ _ a1 a2).1, hright N hA]; exact hR
    · rintro ⟨M₁, M₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hA₁, hA₂⟩, hR⟩ := hp
      apply Prod.ext
      · ext i j
        by_cases q : (i, j) ∈ t₁.assigned
        · have : M₂ i j = 0 := (hA₂ i j).2 (Finset.disjoint_left.1 d3 q)
          simp [e14restr, q, this]
        · simp [e14restr, q, (hA₁ i j).2 q]
      · ext i j
        by_cases q : (i, j) ∈ t₂.assigned
        · have : M₁ i j = 0 := (hA₁ i j).2 (Finset.disjoint_right.1 d3 q)
          simp [e14restr, q, this]
        · simp [e14restr, q, (hA₂ i j).2 q]
    · intro N hN
      exact hright N (Finset.mem_filter.1 (Finset.mem_filter.1 hN).1).2
    · rintro ⟨M₁, M₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hA₁, hA₂⟩, hR⟩ := hp
      dsimp only
      rw [← pow_add, (hjs M₁ M₂ hA₁ hA₂).2]

end e14B

section e14C
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}

theorem e14_rank_supp (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n))
    (h : ∀ i j, M i j ≠ 0 → i ∈ I ∧ j ∈ C) : interiorRank M I C = M.rank := by
  unfold interiorRank
  set N := M.submatrix (fun i : I => (i : Fin m)) (fun j : C => (j : Fin n)) with hN
  have hcol : ∀ j : C, riρ I (N.col j) = M.col j := by
    intro j
    funext i
    by_cases hi : i ∈ I
    · simp [riρ, hi, hN, Matrix.col]
    · have : M i j = 0 := by
        by_contra h0
        exact hi (h i j h0).1
      simp [riρ, hi, Matrix.col, this]
  have hspan : Submodule.span F (Set.range M.col) =
      (Submodule.span F (Set.range N.col)).map (riρ I) := by
    rw [Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ C
      · exact Submodule.subset_span ⟨N.col ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, hcol ⟨j, hj⟩⟩
      · have : M.col j = 0 := by
          funext i
          by_contra h0
          exact hj (h i j h0).2
        rw [this]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨j, (hcol j).symm⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hspan]
  exact (Submodule.equivMapOfInjective (riρ I) (ri_ρ_inj I) _).finrank_eq

end e14C

open Classical in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (S : Fin m → Fin n → Finset F) :
    (∀ t : NiceTree m n, t.WF → ∀ R : Submodule F ((Fin n → F) × (Fin m → F)),
      dpTable S t R =
        ∑ M ∈ (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).filter (fun M =>
            (∀ i j, ((i, j) ∈ t.assigned → M i j ∈ S i j) ∧ ((i, j) ∉ t.assigned → M i j = 0)) ∧
            relOfPartial M t.forgottenRows t.bagRows t.forgottenCols t.bagCols = R),
          X ^ interiorRank M t.forgottenRows t.forgottenCols) ∧
    (∀ t : NiceTree m n, (∀ i j, (S i j).Nonempty) → t.WF → t.bagRows = ∅ → t.bagCols = ∅ →
      (∀ i j, (i, j) ∈ t.assigned ↔ ∃ a ∈ S i j, a ≠ 0) →
      dpTable S t ⊥ = rankEnum S) := by
  refine ⟨fun t ht R => ?_, fun t hS ht hbr hbc hΩ => ?_⟩
  · rw [e14_main S t ht R]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext M
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  · rw [e14_main S t ht ⊥]
    unfold rankEnum
    obtain ⟨ia, ib, ic⟩ := e14_inv t ht
    have hiff : ∀ M : Matrix (Fin m) (Fin n) F, e14Adm S t.assigned M ↔ IsCompletion S M := by
      intro M
      constructor
      · intro hA i j
        by_cases hm : (i, j) ∈ t.assigned
        · exact (hA i j).1 hm
        · rw [(hA i j).2 hm]
          obtain ⟨a, ha⟩ := hS i j
          have : a = 0 := by
            by_contra h0
            exact hm ((hΩ i j).2 ⟨a, ha, h0⟩)
          rw [← this]; exact ha
      · intro hC i j
        refine ⟨fun _ => hC i j, fun hm => ?_⟩
        by_contra h0
        exact hm ((hΩ i j).2 ⟨M i j, hC i j, h0⟩)
    refine Finset.sum_congr ?_ ?_
    · ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbr, hbc, e14_bot, hiff]
      simp
    · intro M hM
      have hA : e14Adm S t.assigned M := (hiff M).2 (Finset.mem_filter.1 hM).2
      congr 1
      apply e14_rank_supp
      intro i j h0
      have hm : (i, j) ∈ t.assigned := by
        by_contra hm
        exact h0 ((hA i j).2 hm)
      obtain ⟨h1, h2⟩ := ic (i, j) hm
      rw [hbr] at h1
      rw [hbc] at h2
      simpa using And.intro h1 h2

