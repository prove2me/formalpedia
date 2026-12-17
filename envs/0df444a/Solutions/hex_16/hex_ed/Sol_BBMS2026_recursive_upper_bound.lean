-- Prove2me | solution 1 for BBMS2026.recursive_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:38:17.492781+00:00
-- url     : https://prove2.me/submissions/569e9cdc-1eb3-468d-abed-f168e89402ae

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib
set_option autoImplicit false

namespace BBMS2026

open Finset

lemma le_P {m d : ℕ} (A : Finset (Equiv.Perm (Fin m))) (hA : IsChebArray d A) : A.card ≤ P m d := by
  unfold P
  apply le_csSup
  · refine ⟨Nat.card (Equiv.Perm (Fin m)), ?_⟩
    rintro k ⟨B, _, rfl⟩
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ B
  · exact ⟨A, hA, rfl⟩

lemma P_le {m d N : ℕ} (h : ∀ A : Finset (Equiv.Perm (Fin m)), IsChebArray d A → A.card ≤ N) :
    P m d ≤ N := by
  unfold P
  apply csSup_le
  · exact ⟨0, ∅, by simp [IsChebArray], by simp⟩
  · rintro k ⟨A, hA, rfl⟩
    exact h A hA

lemma topSet_card (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun v : Fin n => n - k ≤ (v : ℕ))).card = k := by
  have : (Finset.univ.filter (fun v : Fin n => n - k ≤ (v : ℕ))).map Fin.valEmbedding
      = Finset.Ico (n - k) n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this]
  simp
  omega

/-- positions of the top `k` values -/
def topPos {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => n - k ≤ ((σ i : Fin n) : ℕ))

lemma topPos_card {n : ℕ} (k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) : (topPos k σ).card = k := by
  refine Eq.trans ?_ (topSet_card n k hk)
  unfold topPos
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro a _ b _ h; exact σ.injective h
  · intro v hv
    refine ⟨σ.symm v, ?_, by simp⟩
    simpa using hv


lemma chebDist_self {m : ℕ} (x : Equiv.Perm (Fin m)) : chebDist x x = 0 := by
  unfold chebDist
  simp [Nat.dist_self]

lemma fiber_bound (n d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hkn : k ≤ n) (T : Finset (Fin n))
    (hT : T.card = k) (B : Finset (Equiv.Perm (Fin n))) (hB : IsChebArray d B)
    (hBT : ∀ σ ∈ B, topPos k σ = T) : B.card ≤ P (n - k) d := by
  classical
  have hU : Tᶜ.card = n - k := by rw [Finset.card_compl, hT, Fintype.card_fin]
  let e : Fin (n - k) ≃ {i // i ∈ Tᶜ} := (Finset.equivFinOfCardEq hU).symm
  have hlt : ∀ σ ∈ B, ∀ i, i ∉ T → ((σ i : Fin n) : ℕ) < n - k := by
    intro σ hσ i hi
    by_contra h
    apply hi
    rw [← hBT σ hσ]
    simp [topPos]
    omega
  let gfun : Equiv.Perm (Fin n) → Fin (n - k) → Fin (n - k) := fun σ j =>
    if h : ((σ (e j).1 : Fin n) : ℕ) < n - k then ⟨_, h⟩ else j
  have gval : ∀ σ ∈ B, ∀ j, ((gfun σ j : Fin (n - k)) : ℕ) = ((σ (e j).1 : Fin n) : ℕ) := by
    intro σ hσ j
    have hj : ((σ (e j).1 : Fin n) : ℕ) < n - k := hlt σ hσ _ (Finset.mem_compl.mp (e j).2)
    simp [gfun, hj]
  have ginj : ∀ σ ∈ B, Function.Injective (gfun σ) := by
    intro σ hσ j j' h
    have h1 := gval σ hσ j
    have h2 := gval σ hσ j'
    rw [h] at h1
    have : (σ (e j).1 : Fin n) = σ (e j').1 := Fin.ext (by omega)
    have := σ.injective this
    exact e.injective (Subtype.ext this)
  let red : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n - k)) := fun σ =>
    if h : Function.Injective (gfun σ) then
      Equiv.ofBijective (gfun σ) (Finite.injective_iff_bijective.mp h) else 1
  have rval : ∀ σ ∈ B, ∀ j, ((red σ j : Fin (n - k)) : ℕ) = ((σ (e j).1 : Fin n) : ℕ) := by
    intro σ hσ j
    have h := ginj σ hσ
    have : red σ j = gfun σ j := by simp [red, h]
    rw [this]
    exact gval σ hσ j
  have key : ∀ σ ∈ B, ∀ τ ∈ B, σ ≠ τ → d ≤ chebDist (red σ) (red τ) := by
    intro σ hσ τ hτ hne
    have h := hB σ hσ τ hτ hne
    have hle : chebDist σ τ ≤ max (k - 1) (chebDist (red σ) (red τ)) := by
      unfold chebDist
      apply Finset.sup_le
      intro i _
      by_cases hi : i ∈ T
      · have h1 : n - k ≤ ((σ i : Fin n) : ℕ) := by
          have := hBT σ hσ
          rw [← this] at hi
          simpa [topPos] using hi
        have h2 : n - k ≤ ((τ i : Fin n) : ℕ) := by
          have := hBT τ hτ
          rw [← this] at hi
          simpa [topPos] using hi
        have := (σ i).isLt
        have := (τ i).isLt
        unfold Nat.dist
        apply le_max_of_le_left
        omega
      · apply le_max_of_le_right
        have hmem : i ∈ Tᶜ := by simpa using hi
        set j := e.symm ⟨i, hmem⟩ with hj
        have hij : (e j).1 = i := by simp [hj]
        calc Nat.dist ((σ i : Fin n) : ℕ) ((τ i : Fin n) : ℕ)
            = Nat.dist ((red σ j : Fin (n - k)) : ℕ) ((red τ j : Fin (n - k)) : ℕ) := by
              rw [rval σ hσ, rval τ hτ, hij]
          _ ≤ _ := Finset.le_sup (f := fun i => Nat.dist ((red σ i : Fin (n - k)) : ℕ)
              ((red τ i : Fin (n - k)) : ℕ)) (Finset.mem_univ j)
    rcases le_max_iff.mp (h.trans hle) with h1 | h1
    · omega
    · exact h1
  have hinj : Set.InjOn red (B : Set (Equiv.Perm (Fin n))) := by
    intro σ hσ τ hτ h
    by_contra hne
    have := key σ hσ τ hτ hne
    rw [h, chebDist_self] at this
    omega
  rw [← Finset.card_image_of_injOn hinj]
  apply le_P
  intro x hx y hy hxy
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
  have hne : σ ≠ τ := fun h => hxy (by rw [h])
  exact key σ hσ τ hτ hne


theorem main (n d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : d < n) :
    P n d ≤ P (n - k) d * n.choose k := by
  classical
  apply P_le
  intro A hA
  have hkn : k ≤ n := by omega
  have h := Finset.card_le_mul_card_image (f := topPos (n := n) k) A (P (n - k) d) (by
    intro T hT
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hT
    apply fiber_bound n d k hk hkd hkn (topPos k σ) (topPos_card k hkn σ)
    · intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      exact hA x hx.1 y hy.1 hxy
    · intro τ hτ
      exact (Finset.mem_filter.mp hτ).2)
  have himg : (A.image (topPos (n := n) k)).card ≤ n.choose k := by
    have : A.image (topPos (n := n) k) ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      intro T hT
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hT
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, topPos_card k hkn σ⟩
    have h2 := Finset.card_le_card this
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h2
  exact h.trans (Nat.mul_le_mul_left _ himg)

end BBMS2026

theorem solution (n d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : d < n) :
    BBMS2026.P n d ≤ BBMS2026.P (n - k) d * n.choose k := BBMS2026.main n d k hk hkd hdn
