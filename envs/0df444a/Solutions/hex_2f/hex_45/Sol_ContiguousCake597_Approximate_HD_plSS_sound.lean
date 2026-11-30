-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.plSS_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:06.991564+00:00
-- url     : https://prove2.me/submissions/b5d6002b-31ef-489f-a760-a51df5625769

import Definitions.hex_de.hex_40.Def_ContiguousCake597_Approximate_HDPL

namespace ContiguousCake597.Approximate.HD

theorem plG_eq_sum (C : ColInst) (y : Fin 3 → ℕ) (i : Fin 3) :
    plG C y i = ∑ u ∈ Finset.range 64, dirZ (C.col (plQ y u)) i := by
  rw [plG, Finset.sum_range, ← List.sum_ofFn]
  congr 1

theorem dirZ_bound (c : Fin 4) (i : Fin 3) : -1 ≤ dirZ c i ∧ dirZ c i ≤ 1 := by
  unfold dirZ; split_ifs <;> norm_num

theorem dirZ_eq (c : Fin 4) (i : Fin 3) :
    dirZ c i = (if c = i.succ then 1 else 0) - (if c = 0 then 1 else 0) := by
  fin_cases c <;> fin_cases i <;> decide

/-- One fine step changes `G` by at most `2` in every component. -/
theorem plG_step_succ (C : ColInst) (y y' : Fin 3 → ℕ) (j : Fin 3)
    (hj : ∀ k, k ≠ j → y k = y' k) (h1 : y' j = y j + 1) (i : Fin 3) :
    |plG C y i - plG C y' i| ≤ 2 := by
  rw [plG_eq_sum, plG_eq_sum, ← Finset.sum_sub_distrib]
  have hu0 : 63 - y j % 64 ∈ Finset.range 64 := by simp; omega
  rw [Finset.sum_eq_single_of_mem _ hu0]
  · have := dirZ_bound (C.col (plQ y (63 - y j % 64))) i
    have := dirZ_bound (C.col (plQ y' (63 - y j % 64))) i
    rw [abs_le]; constructor <;> linarith
  · intro u hu hne
    have : plQ y u = plQ y' u := by
      funext k
      simp only [plQ]
      by_cases hk : k = j
      · subst hk; rw [h1]; simp at hu; omega
      · rw [hj k hk]
    rw [this, sub_self]

theorem plG_step (C : ColInst) (y y' : Fin 3 → ℕ) (j : Fin 3)
    (hj : ∀ k, k ≠ j → y k = y' k) (h1 : y j ≤ y' j + 1) (h2 : y' j ≤ y j + 1) (i : Fin 3) :
    |plG C y i - plG C y' i| ≤ 2 := by
  rcases (show y j = y' j ∨ y' j = y j + 1 ∨ y j = y' j + 1 by omega) with h | h | h
  · have : y = y' := by
      funext k; by_cases hk : k = j
      · subst hk; exact h
      · exact hj k hk
    subst this; simp
  · exact plG_step_succ C y y' j hj h i
  · rw [abs_sub_comm]; exact plG_step_succ C y' y j (fun k hk => (hj k hk).symm) h i

/-- Lipschitz bound on a fine `2×2×2` cube. -/
theorem plG_lip (C : ColInst) (y y' : Fin 3 → ℕ) (h : ∀ k, y k ≤ y' k + 1 ∧ y' k ≤ y k + 1)
    (i : Fin 3) : |plG C y i - plG C y' i| ≤ 6 := by
  let z : ℕ → Fin 3 → ℕ := fun m k => if k.val < m then y' k else y k
  have hz0 : z 0 = y := by funext k; simp [z]
  have hz3 : z 3 = y' := by funext k; simp [z, k.isLt]
  have hstep : ∀ m : Fin 3, |plG C (z m.val) i - plG C (z (m.val + 1)) i| ≤ 2 := by
    intro m
    apply plG_step C _ _ m
    · intro k hk
      have : k.val ≠ m.val := fun h => hk (Fin.ext h)
      simp only [z]
      split_ifs <;> first | rfl | omega
    · simp only [z]; have := h m; split_ifs <;> omega
    · simp only [z]; have := h m; split_ifs <;> omega
  have a := hstep 0
  have b := hstep 1
  have c := hstep 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at a b c
  rw [← hz0, ← hz3]
  rw [abs_le] at a b c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem plQ_le (C : ColInst) (y : Fin 3 → ℕ) (hy : ∀ k, y k ≤ 64 * C.L k) (u : ℕ) (hu : u < 64)
    (k : Fin 3) : plQ y u k ≤ C.L k := by
  have := hy k; simp only [plQ]; omega

/-- On the lower face `y i = 0`, `G_i ≥ 0`. -/
theorem plG_low (C : ColInst) (hC : C.Valid) (y : Fin 3 → ℕ) (hy : ∀ k, y k ≤ 64 * C.L k)
    (i : Fin 3) (hi : y i = 0) : 0 ≤ plG C y i := by
  rw [plG_eq_sum]
  apply Finset.sum_nonneg
  intro u hu
  simp at hu
  have hp := hC.2 (plQ y u) (plQ_le C y hy u hu)
  have hq : plQ y u i = 0 := by simp only [plQ]; omega
  obtain ⟨k, hk0, hkmax, hcol⟩ := hp.1 ⟨i, hq⟩
  have hik := hkmax i hq
  unfold dirZ
  rw [hcol]
  have hk1 : (k : ℕ) + 1 ≠ 0 := by omega
  simp only [hk1, if_false]
  split_ifs <;> norm_num

/-- On the upper face `y i = 64 L_i`, `G_i ≤ 0`. -/
theorem plG_high (C : ColInst) (hC : C.Valid) (y : Fin 3 → ℕ) (hy : ∀ k, y k ≤ 64 * C.L k)
    (i : Fin 3) (hi : y i = 64 * C.L i) : plG C y i ≤ 0 := by
  rw [plG_eq_sum]
  apply Finset.sum_nonpos
  intro u hu
  simp at hu
  have hp := hC.2 (plQ y u) (plQ_le C y hy u hu)
  have hL := hC.1 i
  have hq : plQ y u i = C.L i := by simp only [plQ]; omega
  by_cases hz : ∃ k, plQ y u k = 0
  · obtain ⟨k, hk0, -, hcol⟩ := hp.1 hz
    have hki : k.val ≠ i.val := by
      intro h; have : k = i := Fin.ext h
      subst this; omega
    unfold dirZ
    rw [hcol]
    split_ifs <;> omega
  · push Not at hz
    rw [hp.2 hz ⟨i, hq⟩]
    simp [dirZ]

/-- If all components of `G` are small, every colour occurs among the vertices `plQ y u`. -/
theorem plG_small_pan (C : ColInst) (y : Fin 3 → ℕ) (h : ∀ i, |plG C y i| ≤ 6) (c : Fin 4) :
    ∃ u < 64, C.col (plQ y u) = c := by
  by_contra hc
  push Not at hc
  let w : Fin 4 → ℤ := fun k => ∑ u ∈ Finset.range 64, if C.col (plQ y u) = k then 1 else 0
  have hG : ∀ i : Fin 3, plG C y i = w i.succ - w 0 := by
    intro i
    rw [plG_eq_sum]
    simp only [w, dirZ_eq, Finset.sum_sub_distrib]
  have hw0 : ∀ k, 0 ≤ w k := fun k => Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  have hwc : w c = 0 := by
    apply Finset.sum_eq_zero
    intro u hu; simp at hu; simp [hc u hu]
  have hsum : w 0 + w 1 + w 2 + w 3 = 64 := by
    have : ∑ k : Fin 4, w k = 64 := by
      simp only [w]
      rw [Finset.sum_comm]
      simp
    simpa [Fin.sum_univ_four] using this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [hG, abs_le] at h0 h1 h2
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  have := hw0 0; have := hw0 1; have := hw0 2; have := hw0 3
  fin_cases c <;> simp at hwc <;> omega

theorem plLab_iff (C : ColInst) (x : Fin 3 → ℕ) (i : Fin 3) :
    plLab C x i = true ↔ (x i = 1 ∨ 0 < plG C (fun j => x j - 1) i) := by
  simp [plLab]

theorem plSS_boundary (C : ColInst) (h : C.Valid) : (plSS C).Boundary := by
  refine ⟨fun i => by have := h.1 i; show 2 ≤ 64 * C.L i + 1; omega, ?_⟩
  intro x hx i
  have hx' : ∀ k, 1 ≤ x k ∧ x k ≤ 64 * C.L k + 1 := hx
  change Fin 3 → ℕ at x
  change Fin 3 at i
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · show plLab C x i = true
    rw [plLab_iff]; exact Or.inl h1
  · change x i = 64 * C.L i + 1 at h1
    show plLab C x i = false
    have hL := h.1 i
    have hG := plG_high C h (fun j => x j - 1) (fun k => by have := hx' k; omega) i
      (by show x i - 1 = _; omega)
    cases hb : plLab C x i
    · rfl
    · rw [plLab_iff] at hb
      rcases hb with hb | hb
      · omega
      · linarith

theorem plSS_sound (C : ColInst) (h : C.Valid) (X : List (Fin 3 → ℕ)) (hX : (plSS C).Sol X) :
    ∃ x ∈ X, C.PanCube (plCoarse C x) := by
  obtain ⟨hbox, hclose0, hlab0⟩ := hX
  have hbox' : ∀ x ∈ X, ∀ k, 1 ≤ x k ∧ x k ≤ 64 * C.L k + 1 := fun x hx => hbox x hx
  have hclose : ∀ x ∈ X, ∀ y ∈ X, ∀ i : Fin 3, x i ≤ y i + 1 ∧ y i ≤ x i + 1 := hclose0
  have hlab : ∀ (i : Fin 3) (b : Bool), ∃ x ∈ X, plLab C x i = b := hlab0
  obtain ⟨x0, hx0, -⟩ := hlab 0 true
  refine ⟨x0, hx0, ?_⟩
  let y : Fin 3 → ℕ := fun j => x0 j - 1
  have hsmall : ∀ i, |plG C y i| ≤ 6 := by
    intro i
    obtain ⟨xt, hxt, ht⟩ := hlab i true
    obtain ⟨xf, hxf, hf⟩ := hlab i false
    have hGt : 0 ≤ plG C (fun j => xt j - 1) i := by
      rw [plLab_iff] at ht
      rcases ht with ht | ht
      · apply plG_low C h _ (fun k => by have := hbox' xt hxt k; omega)
        show xt i - 1 = 0; omega
      · exact ht.le
    have hGf : plG C (fun j => xf j - 1) i ≤ 0 := by
      by_contra hc
      push Not at hc
      have : plLab C xf i = true := (plLab_iff C xf i).2 (Or.inr hc)
      rw [hf] at this; exact absurd this (by simp)
    have l1 := plG_lip C y (fun j => xt j - 1) (fun k => by
      have := hclose x0 hx0 xt hxt k; have := hbox' x0 hx0 k; have := hbox' xt hxt k
      simp only [y]; omega) i
    have l2 := plG_lip C y (fun j => xf j - 1) (fun k => by
      have := hclose x0 hx0 xf hxf k; have := hbox' x0 hx0 k; have := hbox' xf hxf k
      simp only [y]; omega) i
    rw [abs_le] at l1 l2 ⊢
    constructor <;> linarith [l1.1, l1.2, l2.1, l2.2]
  refine ⟨fun i => by
    have := h.1 i; simp only [plCoarse]; omega, fun c => ?_⟩
  obtain ⟨u, hu, hcu⟩ := plG_small_pan C y hsmall c
  refine ⟨fun k => decide (plCoarse C x0 k < plQ y u k), ?_⟩
  rw [← hcu]
  congr 1
  funext k
  have hb := hbox' x0 hx0 k
  have hL := h.1 k
  simp only [plCoarse, plQ, y]
  by_cases hlt : min ((x0 k - 1) / 64) (C.L k - 1) < (x0 k - 1 + u) / 64
  · simp only [hlt, decide_true, Bool.toNat_true]; omega
  · simp only [hlt, decide_false, Bool.toNat_false]; omega

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (C : ColInst) (h : C.Valid) (X : List (Fin 3 → ℕ)) (hX : (plSS C).Sol X) :
    ∃ x ∈ X, C.PanCube (plCoarse C x) :=
  plSS_sound C h X hX
