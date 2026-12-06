-- Prove2me | solution 1 for SubspaceConv.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:35:00.169041+00:00
-- url     : https://prove2.me/submissions/1175084c-7f70-44aa-8e28-07a07984b7c5

import Mathlib
import Definitions.hex_02.hex_0b.Def_SubspaceConv_crossSub

namespace SubspaceConv

namespace L1

variable {F : Type} [Field F] {n : ℕ}

theorem mem_hyp (v : Fin (n+1) → F) : v ∈ hyperplane F n ↔ v (Fin.last n) = 0 := by
  simp [hyperplane, LinearMap.mem_ker]

theorem mem_inside (B : Submodule F (Fin n → F)) (v : Fin (n+1) → F) :
    v ∈ insideSub B ↔ (fun i => v (Fin.castSucc i)) ∈ B ∧ v (Fin.last n) = 0 := by
  unfold insideSub
  rw [Submodule.mem_inf, Submodule.mem_comap, mem_hyp]
  rfl

theorem snoc_cs (x : Fin n → F) (c : F) : (fun i => (Fin.snoc x c : Fin (n+1) → F) (Fin.castSucc i)) = x := by
  funext i; simp

theorem snoc_last (x : Fin n → F) (c : F) : (Fin.snoc x c : Fin (n+1) → F) (Fin.last n) = c := by
  simp

theorem mem_cross (B : Submodule F (Fin n → F)) (x : Fin n → F) (v : Fin (n+1) → F) :
    v ∈ crossSub B x ↔ (fun i => v (Fin.castSucc i)) - v (Fin.last n) • x ∈ B := by
  unfold crossSub
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mem_inside] at hu
    have e1 : (fun i => (u + c • (Fin.snoc x 1 : Fin (n+1) → F)) (Fin.castSucc i)) =
        (fun i => u (Fin.castSucc i)) + c • x := by
      funext i; simp
    have e2 : (u + c • (Fin.snoc x 1 : Fin (n+1) → F)) (Fin.last n) = c := by
      simp [hu.2]
    rw [e1, e2]
    simpa using hu.1
  · intro h
    refine ⟨v - v (Fin.last n) • (Fin.snoc x 1 : Fin (n+1) → F), ?_,
      v (Fin.last n) • (Fin.snoc x 1 : Fin (n+1) → F),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by abel⟩
    rw [mem_inside]
    constructor
    · convert h using 1
      funext i; simp
    · simp

theorem part3 (B₁ B₂ : Submodule F (Fin n → F)) (x₁ x₂ : Fin n → F) :
    crossSub B₁ x₁ ≤ crossSub B₂ x₂ ↔ B₁ ≤ B₂ ∧ x₁ - x₂ ∈ B₂ := by
  constructor
  · intro h
    constructor
    · intro b hb
      have hm : (Fin.snoc b 0 : Fin (n+1) → F) ∈ crossSub B₁ x₁ := by
        rw [mem_cross, snoc_cs, snoc_last]; simpa using hb
      have := h hm
      rw [mem_cross, snoc_cs, snoc_last] at this
      simpa using this
    · have hm : (Fin.snoc x₁ 1 : Fin (n+1) → F) ∈ crossSub B₁ x₁ := by
        rw [mem_cross, snoc_cs, snoc_last]; simp
      have := h hm
      rw [mem_cross, snoc_cs, snoc_last] at this
      simpa using this
  · rintro ⟨hB, hx⟩ v hv
    rw [mem_cross] at hv ⊢
    have := B₂.add_mem (hB hv) (B₂.smul_mem (v (Fin.last n)) hx)
    convert this using 1
    rw [smul_sub]; abel

/-- The embedding `b ↦ (b, 0)`. -/
def emb : (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun b := Fin.snoc b 0
  map_add' a b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem emb_inj : Function.Injective (emb : (Fin n → F) →ₗ[F] (Fin (n+1) → F)) := by
  intro a b h
  have := congrArg (fun v : Fin (n+1) → F => fun i => v (Fin.castSucc i)) h
  simpa [emb, snoc_cs] using this

theorem inside_eq_map (B : Submodule F (Fin n → F)) : insideSub B = B.map emb := by
  ext v
  rw [mem_inside, Submodule.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, ?_⟩
    show (Fin.snoc (fun i => v (Fin.castSucc i)) 0 : Fin (n+1) → F) = v
    rw [← h2]
    exact Fin.snoc_init_self v
  · rintro ⟨b, hb, rfl⟩
    show (fun i => (Fin.snoc b 0 : Fin (n+1) → F) (Fin.castSucc i)) ∈ B ∧
      (Fin.snoc b 0 : Fin (n+1) → F) (Fin.last n) = 0
    rw [snoc_cs, snoc_last]
    exact ⟨hb, rfl⟩

theorem part2 (B : Submodule F (Fin n → F)) (x : Fin n → F) :
    ¬ crossSub B x ≤ hyperplane F n ∧
      crossSub B x ⊓ hyperplane F n = insideSub B ∧
      Module.finrank F (crossSub B x) = Module.finrank F B + 1 := by
  have hw : (Fin.snoc x 1 : Fin (n+1) → F) ∈ crossSub B x := by
    rw [mem_cross, snoc_cs, snoc_last]; simp
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h hw
    rw [mem_hyp, snoc_last] at this
    exact one_ne_zero this
  · ext v
    rw [Submodule.mem_inf, mem_cross, mem_hyp, mem_inside]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, zero_smul, sub_zero] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2, zero_smul, sub_zero]; exact h1, h2⟩
  · have hdisj : insideSub B ⊓ Submodule.span F {(Fin.snoc x 1 : Fin (n+1) → F)} = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨h1, h2⟩ := hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
      rw [mem_inside] at h1
      have : c = 0 := by simpa using h1.2
      simp [this]
    have hne : (Fin.snoc x 1 : Fin (n+1) → F) ≠ 0 := by
      intro h
      have := congrFun h (Fin.last n)
      simp at this
    have key := Submodule.finrank_sup_add_finrank_inf_eq (insideSub B)
      (Submodule.span F {(Fin.snoc x 1 : Fin (n+1) → F)})
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at key
    have hB : Module.finrank F (insideSub B) = Module.finrank F B := by
      rw [inside_eq_map]
      exact ((Submodule.equivMapOfInjective _ emb_inj B).finrank_eq).symm
    unfold crossSub
    omega

theorem part1 (U : Submodule F (Fin (n+1) → F)) (hU : ¬ U ≤ hyperplane F n) :
    ∃ B : Submodule F (Fin n → F), ∃ x : Fin n → F, U = crossSub B x ∧
      ∀ (B' : Submodule F (Fin n → F)) (x' : Fin n → F),
        U = crossSub B' x' → B' = B ∧ x' - x ∈ B := by
  obtain ⟨u, huU, hu⟩ := Set.not_subset.1 hU
  rw [SetLike.mem_coe, mem_hyp] at hu
  set w := (u (Fin.last n))⁻¹ • u
  have hwU : w ∈ U := U.smul_mem _ huU
  have hwl : w (Fin.last n) = 1 := by simp [w, hu]
  set x : Fin n → F := fun i => w (Fin.castSucc i)
  have hwx : w = Fin.snoc x 1 := by
    rw [← hwl]; exact (Fin.snoc_init_self w).symm
  set B := U.comap emb
  have hUB : U = crossSub B x := by
    ext v
    rw [mem_cross]
    show v ∈ U ↔ (emb ((fun i => v (Fin.castSucc i)) - v (Fin.last n) • x)) ∈ U
    have : emb ((fun i => v (Fin.castSucc i)) - v (Fin.last n) • x) = v - v (Fin.last n) • w := by
      rw [hwx]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [emb]
    rw [this]
    constructor
    · intro h; exact U.sub_mem h (U.smul_mem _ hwU)
    · intro h
      have := U.add_mem h (U.smul_mem (v (Fin.last n)) hwU)
      simpa using this
  refine ⟨B, x, hUB, fun B' x' h => ?_⟩
  have hBB : B' = B := by
    ext b
    have e1 : b ∈ B' ↔ emb b ∈ crossSub B' x' := by
      rw [mem_cross]; show _ ↔ (fun i => (Fin.snoc b 0 : Fin (n+1) → F) (Fin.castSucc i)) -
        (Fin.snoc b 0 : Fin (n+1) → F) (Fin.last n) • x' ∈ B'
      rw [snoc_cs, snoc_last]; simp
    rw [e1, ← h]
    rfl
  refine ⟨hBB, ?_⟩
  have := (part3 B' B x' x).1 (by rw [← h, ← hUB])
  rw [hBB] at this
  exact this.2

end L1

end SubspaceConv

open SubspaceConv in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (∀ U : Submodule F (Fin (n+1) → F), ¬ U ≤ hyperplane F n →
      ∃ B : Submodule F (Fin n → F), ∃ x : Fin n → F, U = crossSub B x ∧
        ∀ (B' : Submodule F (Fin n → F)) (x' : Fin n → F),
          U = crossSub B' x' → B' = B ∧ x' - x ∈ B) ∧
    (∀ (B : Submodule F (Fin n → F)) (x : Fin n → F),
      ¬ crossSub B x ≤ hyperplane F n ∧
      crossSub B x ⊓ hyperplane F n = insideSub B ∧
      Module.finrank F (crossSub B x) = Module.finrank F B + 1) ∧
    (∀ (B₁ B₂ : Submodule F (Fin n → F)) (x₁ x₂ : Fin n → F),
      crossSub B₁ x₁ ≤ crossSub B₂ x₂ ↔ B₁ ≤ B₂ ∧ x₁ - x₂ ∈ B₂) :=
  ⟨L1.part1, L1.part2, L1.part3⟩

#print axioms solution
