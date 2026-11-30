-- Prove2me | solution 1 for MetricTSPSublinear.cycle_metric_cutLP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:02:11.440067+00:00
-- url     : https://prove2.me/submissions/d46f69ac-7cd6-45c8-b598-04e3477f7105

import Mathlib
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear

theorem solution (n : ℕ) (hn : 3 ≤ n) :
    cutLP (fun i j : Fin n => min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|))
      Finset.univ = (n : ℝ) / 2 := by
  classical
  set d : Fin n → Fin n → ℝ :=
    fun i j => min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) with hd
  have hcost : ∀ i j : Fin n, DoublingMST.edgeCost d s(i, j) = d i j := by
    intro i j
    simp only [DoublingMST.edgeCost, Sym2.lift_mk, hd, abs_sub_comm ((j : ℕ) : ℝ), min_self]
  have hd1 : ∀ i j : Fin n, i ≠ j → 1 ≤ d i j := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    simp only [hd]
    rcases lt_or_gt_of_ne hne with h | h
    · have e : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (by simp only [sub_nonneg]; exact_mod_cast h.le)]
      rw [e]
      have h1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
        have : (i : ℕ) + 1 ≤ (j : ℕ) := h
        have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (1 : ℝ) ≤ (n : ℝ) - (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
        have : (j : ℕ) + 1 ≤ n := hj
        have : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact le_min h1 h2
    · have e : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
        rw [abs_of_nonneg (by simp only [sub_nonneg]; exact_mod_cast h.le)]
      rw [e]
      have h1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
        have : (j : ℕ) + 1 ≤ (i : ℕ) := h
        have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (1 : ℝ) ≤ (n : ℝ) - (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by
        have : (i : ℕ) + 1 ≤ n := hi
        have : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact le_min h1 h2
  have hmemcut : ∀ (S B : Finset (Fin n)) (i j : Fin n), s(i, j) ∈ cutEdges S B ↔
      (i ∈ B ∧ j ∈ S \ B) ∨ (j ∈ B ∧ i ∈ S \ B) := by
    intro S B i j
    simp only [cutEdges, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact Or.inl ⟨ha, hb⟩
      · subst h1; subst h2; exact Or.inr ⟨ha, hb⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨(i, j), ⟨ha, hb⟩, rfl⟩
      · exact ⟨(j, i), ⟨ha, hb⟩, Sym2.eq_swap⟩
  have hcutsub : ∀ B : Finset (Fin n), cutEdges Finset.univ B ⊆ pairsIn Finset.univ := by
    intro B e he
    induction e using Sym2.ind with
    | h i j =>
      rw [hmemcut] at he
      simp only [pairsIn, Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true,
        true_and, Sym2.mk_isDiag_iff]
      rintro rfl
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (Finset.mem_sdiff.1 h2).2 h1
  -- lower bound via singleton cuts
  have hcount : ∀ e ∈ pairsIn (Finset.univ : Finset (Fin n)),
      ((Finset.univ.filter (fun v : Fin n => e ∈ cutEdges Finset.univ {v})).card : ℝ) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | h u w =>
      have huw : u ≠ w := by
        intro h; subst h
        simp [pairsIn] at he
      have : Finset.univ.filter (fun v : Fin n => s(u, w) ∈ cutEdges Finset.univ {v}) = {u, w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemcut, Finset.mem_singleton,
          Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact Or.inl h1.symm
          · exact Or.inr h1.symm
        · rintro (h | h)
          · subst h; exact Or.inl ⟨rfl, fun h => huw h.symm⟩
          · subst h; exact Or.inr ⟨rfl, fun h => huw h⟩
      rw [this, Finset.card_pair huw]; norm_num
  have hlow : ∀ x : Sym2 (Fin n) → ℝ, IsCutFeasible Finset.univ x →
      (n : ℝ) / 2 ≤ ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x e := by
    intro x ⟨hx0, hxc⟩
    have hsing : (n : ℝ) ≤ ∑ v : Fin n, ∑ e ∈ cutEdges Finset.univ {v}, x e := by
      calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun v _ => hxc _ (Finset.subset_univ _) ⟨v, by simp⟩ (by
            intro h
            have h0 : (⟨0, by omega⟩ : Fin n) ∈ ({v} : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ _
            have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({v} : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ _
            rw [Finset.mem_singleton] at h0 h1
            have := h0.trans h1.symm
            simp [Fin.ext_iff] at this)
    have hswap : ∑ v : Fin n, ∑ e ∈ cutEdges Finset.univ {v}, x e = ∑ e ∈ pairsIn Finset.univ, 2 * x e := by
      calc ∑ v : Fin n, ∑ e ∈ cutEdges Finset.univ {v}, x e
          = ∑ v : Fin n, ∑ e ∈ pairsIn Finset.univ, if e ∈ cutEdges Finset.univ {v} then x e else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext e; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨hcutsub _ h, h⟩, fun h => h.2⟩
        _ = ∑ e ∈ pairsIn Finset.univ, ∑ v : Fin n, if e ∈ cutEdges Finset.univ {v} then x e else 0 :=
            Finset.sum_comm
        _ = ∑ e ∈ pairsIn Finset.univ, 2 * x e := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount e he]
    have hge : ∑ e ∈ pairsIn Finset.univ, x e ≤ ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x e := by
      refine Finset.sum_le_sum fun e he => ?_
      induction e using Sym2.ind with
      | h u w =>
        have huw : u ≠ w := by
          intro h; subst h
          simp [pairsIn] at he
        rw [hcost]
        have := hd1 u w huw
        nlinarith [hx0 s(u, w)]
    rw [hswap, ← Finset.mul_sum] at hsing
    linarith
  -- the cycle edges
  obtain ⟨nx, hnx_val⟩ : ∃ nx : Fin n → Fin n,
      ∀ i : Fin n, ((nx i : Fin n) : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0 :=
    ⟨fun i => if h : (i : ℕ) + 1 < n then ⟨(i : ℕ) + 1, h⟩ else ⟨0, by omega⟩,
      fun i => by by_cases h : (i : ℕ) + 1 < n <;> simp [h]⟩
  have hivt : ∀ (p : ℕ → Prop) (a b : ℕ), a ≤ b → p a → ¬ p b →
      ∃ i, a ≤ i ∧ i < b ∧ p i ∧ ¬ p (i + 1) := by
    intro p a b
    induction b with
    | zero => intro hab hpa hpb; have : a = 0 := by omega
              subst this; exact absurd hpa hpb
    | succ b ih =>
      intro hab hpa hpb
      have hab' : a ≤ b := by
        rcases Nat.lt_or_ge b a with h | h
        · have : a = b + 1 := by omega
          subst this; exact absurd hpa hpb
        · exact h
      by_cases hb : p b
      · exact ⟨b, hab', by omega, hb, hpb⟩
      · obtain ⟨i, h1, h2, h3, h4⟩ := ih hab' hpa hb
        exact ⟨i, h1, by omega, h3, h4⟩
  have hexit : ∀ P : Fin n → Prop, (∃ a, P a) → (∃ b, ¬ P b) → ∃ i, P i ∧ ¬ P (nx i) := by
    intro P ⟨a, ha⟩ ⟨b, hb⟩
    let p : ℕ → Prop := fun k => ∀ h : k < n, P ⟨k, h⟩
    have hp : ∀ i : Fin n, p i ↔ P i := fun i => ⟨fun h => h i.isLt, fun h _ => h⟩
    have hstep : ∀ i : ℕ, (hi : i + 1 < n) → p i → ¬ p (i + 1) →
        P ⟨i, by omega⟩ ∧ ¬ P (nx ⟨i, by omega⟩) := by
      intro i hi h1 h2
      refine ⟨h1 _, ?_⟩
      have : nx ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := Fin.ext (by rw [hnx_val]; simp [hi])
      rw [this]; intro h; exact h2 (fun _ => h)
    rcases lt_or_ge (a : ℕ) (b : ℕ) with hab | hab
    · obtain ⟨i, h1, h2, h3, h4⟩ := hivt p a b hab.le ((hp a).2 ha) (fun h => hb ((hp b).1 h))
      have hi : i + 1 < n := by clear h3 h4; have := b.isLt; omega
      exact ⟨_, hstep i hi h3 h4⟩
    · have hba : (b : ℕ) < (a : ℕ) := by
        rcases lt_or_eq_of_le hab with h | h
        · exact h
        · exact absurd (by rw [show a = b from Fin.ext h.symm] at ha; exact ha) hb
      by_cases hlast : P ⟨n - 1, by omega⟩
      · by_cases h0 : P ⟨0, by omega⟩
        · have hb0 : 0 < (b : ℕ) := by
            rcases Nat.eq_zero_or_pos (b : ℕ) with h | h
            · exact absurd (by rw [show b = ⟨0, by omega⟩ from Fin.ext h]; exact h0) hb
            · exact h
          obtain ⟨i, h1, h2, h3, h4⟩ := hivt p 0 b hb0.le (fun _ => h0) (fun h => hb ((hp b).1 h))
          have hi : i + 1 < n := by clear h3 h4; have := b.isLt; omega
          exact ⟨_, hstep i hi h3 h4⟩
        · refine ⟨⟨n - 1, by omega⟩, hlast, ?_⟩
          have : nx ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
            rw [hnx_val]; simp only; rw [if_neg (by omega)])
          rw [this]; exact h0
      · have ha' : (a : ℕ) ≤ n - 1 := by have := a.isLt; omega
        obtain ⟨i, h1, h2, h3, h4⟩ := hivt p a (n - 1) ha' ((hp a).2 ha) (fun h => hlast (h _))
        have hi : i + 1 < n := by clear h3 h4; omega
        exact ⟨_, hstep i hi h3 h4⟩
  set f : Fin n → Sym2 (Fin n) := fun i => s(i, nx i) with hf
  have hne_nx : ∀ i : Fin n, i ≠ nx i := by
    intro i h
    have := congrArg Fin.val h
    rw [hnx_val] at this
    split_ifs at this with h1 <;> omega
  have hfinj : Function.Injective f := by
    intro a b h
    simp only [hf] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have e1 := congrArg Fin.val h1
      have e2 := congrArg Fin.val h2
      rw [hnx_val] at e1 e2
      have ha := a.isLt
      have hb := b.isLt
      split_ifs at e1 e2 <;> omega
  have hc1 : ∀ i : Fin n, DoublingMST.edgeCost d (f i) = 1 := by
    intro i
    simp only [hf]
    rw [hcost]
    simp only [hd]
    rw [hnx_val]
    have hi := i.isLt
    split_ifs with h
    · push_cast
      rw [show ((i : ℕ) : ℝ) - ((i : ℕ) + 1) = -1 by ring, abs_neg, abs_one]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [min_eq_left (by linarith)]
    · have hi' : (i : ℕ) = n - 1 := by omega
      push_cast
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      have : ((i : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [hi']; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [this]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [min_eq_right (by linarith)]; ring
  set Pth := Finset.univ.image f with hPth
  set x0 : Sym2 (Fin n) → ℝ := fun e => if e ∈ Pth then 1 / 2 else 0 with hx0
  have hPsub : Pth ⊆ pairsIn Finset.univ := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    simp only [pairsIn, Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true,
      true_and, Sym2.mk_isDiag_iff, hf]
    exact hne_nx i
  have hobj : ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x0 e = (n : ℝ) / 2 := by
    simp only [hx0, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have : (pairsIn Finset.univ).filter (fun e => e ∈ Pth) = Pth := by
      ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
    rw [this, hPth, Finset.sum_image (fun a _ b _ h => hfinj h)]
    simp only [hc1, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hx0nn : ∀ e, 0 ≤ x0 e := fun e => by simp only [hx0]; split_ifs <;> norm_num
  have hfeas : IsCutFeasible Finset.univ x0 := by
    refine ⟨hx0nn, ?_⟩
    intro B _ hBne hBne'
    have hnot : ∃ b, ¬ (b ∈ B) := by
      by_contra h; push Not at h
      exact hBne' (Finset.eq_univ_of_forall h)
    obtain ⟨i, hi1, hi2⟩ := hexit (· ∈ B) hBne hnot
    obtain ⟨j, hj1, hj2⟩ := hexit (· ∉ B) (by obtain ⟨b, hb⟩ := hnot; exact ⟨b, hb⟩)
      (by obtain ⟨a, ha⟩ := hBne; exact ⟨a, not_not.2 ha⟩)
    have hfi : f i ∈ cutEdges Finset.univ B := by
      simp only [hf]; rw [hmemcut]; left; exact ⟨hi1, by simp [hi2]⟩
    have hfj : f j ∈ cutEdges Finset.univ B := by
      simp only [hf]; rw [hmemcut]; right; exact ⟨not_not.1 hj2, by simp [hj1]⟩
    have hij : f i ≠ f j := by
      intro h; have := hfinj h; subst this; exact hj1 hi1
    have hsub : ({f i, f j} : Finset (Sym2 (Fin n))) ⊆ cutEdges Finset.univ B := by
      intro e he; rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hfi
      · exact hfj
    calc (1 : ℝ) = ∑ e ∈ ({f i, f j} : Finset (Sym2 (Fin n))), x0 e := by
          rw [Finset.sum_pair hij]
          simp only [hx0, hPth, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply,
            if_true]
          norm_num
      _ ≤ ∑ e ∈ cutEdges Finset.univ B, x0 e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx0nn e)
  unfold cutLP
  apply le_antisymm
  · apply csInf_le
    · exact ⟨(n : ℝ) / 2, by rintro t ⟨x, hx, rfl⟩; exact hlow x hx⟩
    · exact ⟨x0, hfeas, hobj.symm⟩
  · apply le_csInf
    · exact ⟨_, x0, hfeas, rfl⟩
    · rintro t ⟨x, hx, rfl⟩; exact hlow x hx
