-- Prove2me | solution 1 for DDNNFNeg.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:54:59.3541+00:00
-- url     : https://prove2.me/submissions/b4d51f95-2489-470b-8968-a0d640b991e9

import Mathlib
import Definitions.hex_14.hex_ef.Def_DDNNFNeg_fG
import Definitions.hex_c3.hex_8a.Def_DDNNFNeg_IsProperEdgeColoring
import Definitions.hex_e7.hex_d6.Def_DDNNFNeg_IsRectangle
import Definitions.hex_48.hex_a2.Def_DDNNFNeg_IsFree
import Definitions.hex_73.hex_72.Def_DDNNFNeg_indepSets
import Definitions.hex_2e.hex_e1.Def_DDNNFNeg_condFrac

namespace CCDD
open DDNNFNeg

theorem mix_mem {n : ℕ} (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (x1 x2 : Fin n → Bool) (h1 : x1 ∈ R) (h2 : x2 ∈ R) :
    (fun a => if a ∈ A then x1 a else x2 a) ∈ R := by
  obtain ⟨S, T, rfl⟩ := hR
  refine ⟨?_, ?_⟩
  · have : (fun a : A => if (a : Fin n) ∈ A then x1 a else x2 a) = fun a : A => x1 a := by
      funext a; rw [if_pos a.2]
    rw [this]; exact h1.1
  · have : (fun b : ↥(Aᶜ) => if (b : Fin n) ∈ A then x1 b else x2 b) = fun b : ↥(Aᶜ) => x2 b := by
      funext b; rw [if_neg (Finset.mem_compl.1 b.2)]
    rw [this]; exact h2.2

theorem indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool)
    (hx : x ∈ indepSets G) (a b : Fin n) (hab : G.Adj a b) (ha : x a = true) (hb : x b = true) :
    False := by
  unfold indepSets at hx
  exact (Finset.mem_filter.1 hx).2 a b hab ⟨ha, hb⟩

/-- every edge of the mixed assignment is one of the chosen edges -/
theorem cross {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z x1 x2 : Fin n → Bool) (hx1 : x1 ∈ indepSets G) (hx2 : x2 ∈ indepSets G)
    (hz1 : ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x1 t = z t)
    (hz2 : ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x2 t = z t)
    (a b : Fin n) (hab : G.Adj a b) (haA : a ∈ A) (hbA : b ∉ A)
    (ha : x1 a = true) (hb : x2 b = true) : ∃ j, a = u j ∧ b = v j := by
  have h1 : ∃ j, a = u j := by
    by_contra hc
    push_neg at hc
    have hz : ∀ j, a ≠ u j ∧ a ≠ v j := fun j => ⟨hc j, fun h => hvA j (h ▸ haA)⟩
    have : x2 a = true := by rw [hz2 a hz, ← hz1 a hz]; exact ha
    exact indep G x2 hx2 a b hab this hb
  have h2 : ∃ l, b = v l := by
    by_contra hc
    push_neg at hc
    have hz : ∀ j, b ≠ u j ∧ b ≠ v j := fun j => ⟨fun h => hbA (h ▸ huA j), hc j⟩
    have : x1 b = true := by rw [hz1 b hz, ← hz2 b hz]; exact hb
    exact indep G x1 hx1 a b hab ha this
  obtain ⟨j, rfl⟩ := h1
  obtain ⟨l, rfl⟩ := h2
  by_cases hjl : j = l
  · subst hjl; exact ⟨j, rfl, rfl⟩
  · exfalso
    have m1 : v l ∈ edgeNbhd G s(u j, v j) := by
      unfold edgeNbhd
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨u j, by simp, hab⟩⟩
    have m2 : v l ∈ edgeNbhd G s(u l, v l) := by
      unfold edgeNbhd
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by simp)⟩
    exact Finset.disjoint_left.1 (hdisj j l hjl) m1 m2

end CCDD

open DDNNFNeg CCDD in
theorem claim55 {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 3) (hc : IsProperEdgeColoring G c)
    (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (hR0 : ∀ x ∈ R, fG G c x = false)
    (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hadj : ∀ i, G.Adj (u i) (v i)) (col : Fin 3) (hcol : ∀ i, c s(u i, v i) = col)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z : Fin n → Bool) (i : Fin k) (hfree : IsFree G s(u i, v i) z) :
    ∃ w ∈ s(u i, v i), ∀ x ∈ indepSets G, x ∈ R →
      (∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) → x w = false := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x1, hx1, hx1R, hz1, hu⟩ := hcon (u i) (by simp)
  obtain ⟨x2, hx2, hx2R, hz2, hv⟩ := hcon (v i) (by simp)
  replace hu : x1 (u i) = true := by simpa using hu
  replace hv : x2 (v i) = true := by simpa using hv
  set y : Fin n → Bool := fun a => if a ∈ A then x1 a else x2 a with hy
  have hyR : y ∈ R := mix_mem A R hR x1 x2 hx1R hx2R
  have hf := hR0 y hyR
  have hyu : y (u i) = true := by simp only [hy, if_pos (huA i)]; exact hu
  have hyv : y (v i) = true := by simp only [hy, if_neg (hvA i)]; exact hv
  -- every edge inside y has colour `col`
  have key : ∀ a b, G.Adj a b → y a = true → y b = true → c s(a, b) = col := by
    intro a b hab ha hb
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
    · simp only [hy, if_pos haA] at ha; simp only [hy, if_pos hbA] at hb
      exact (indep G x1 hx1 a b hab ha hb).elim
    · simp only [hy, if_pos haA] at ha; simp only [hy, if_neg hbA] at hb
      obtain ⟨j, rfl, rfl⟩ := cross G A u v huA hvA hdisj z x1 x2 hx1 hx2 hz1 hz2 a b hab haA hbA ha hb
      exact hcol j
    · simp only [hy, if_neg haA] at ha; simp only [hy, if_pos hbA] at hb
      obtain ⟨j, rfl, rfl⟩ :=
        cross G A u v huA hvA hdisj z x1 x2 hx1 hx2 hz1 hz2 b a hab.symm hbA haA hb ha
      rw [Sym2.eq_swap]; exact hcol j
    · simp only [hy, if_neg haA] at ha; simp only [hy, if_neg hbA] at hb
      exact (indep G x2 hx2 a b hab ha hb).elim
  have htrue : fG G c y = true := by
    unfold fG
    rw [decide_eq_true_eq]
    refine ⟨⟨s(u i, v i), by simpa using hadj i, ?_⟩, ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hyu
      · exact hyv
    · have hsub : (Finset.univ.filter fun col' : Fin 3 => HasColor G c y col') ⊆ {col} := by
        intro col' hcol'
        rw [Finset.mem_filter] at hcol'
        obtain ⟨e, he, hall, hce⟩ := hcol'.2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa using he
          rw [Finset.mem_singleton, ← hce]
          exact key a b hab (hall a (by simp)) (hall b (by simp))
      exact (Finset.card_le_card hsub).trans (by simp)
  rw [hf] at htrue
  exact Bool.false_ne_true htrue

namespace CCDD
open DDNNFNeg

theorem count_bound {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 3) (hc : IsProperEdgeColoring G c)
    (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (hR0 : ∀ x ∈ R, fG G c x = false)
    (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hadj : ∀ i, G.Adj (u i) (v i)) (col : Fin 3) (hcol : ∀ i, c s(u i, v i) = col)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z : Fin n → Bool) (F : Finset (Fin k)) (hF : ∀ i ∈ F, IsFree G s(u i, v i) z)
    (Rz Iz : Finset (Fin n → Bool))
    (hRz : ∀ x, x ∈ Rz ↔ x ∈ indepSets G ∧ x ∈ R ∧ ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t)
    (hIz : ∀ x, x ∈ Iz ↔ x ∈ indepSets G ∧ ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) :
    3 ^ F.card * Rz.card ≤ 2 ^ F.card * Iz.card := by
  classical
  have mu : ∀ i, u i ∈ edgeNbhd G s(u i, v i) := fun i =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by simp)⟩
  have mv : ∀ i, v i ∈ edgeNbhd G s(u i, v i) := fun i =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by simp)⟩
  have hne_uv : ∀ i j, u i ≠ v j := fun i j h => hvA j (h ▸ huA i)
  have hu_inj : ∀ i j, u i = u j → i = j := by
    intro i j h
    by_contra hij
    exact Finset.disjoint_left.1 (hdisj i j hij) (mu i) (h ▸ mu j)
  have hv_inj : ∀ i j, v i = v j → i = j := by
    intro i j h
    by_contra hij
    exact Finset.disjoint_left.1 (hdisj i j hij) (mv i) (h ▸ mv j)
  -- a neighbour of an endpoint of `e_i`, outside `e_i`, lies in `Z` and in `N(e_i) \ e_i`
  have outside : ∀ (i : Fin k) (b : Fin n), (G.Adj (u i) b ∨ G.Adj (v i) b) → b ≠ u i → b ≠ v i →
      (∀ j, b ≠ u j ∧ b ≠ v j) ∧ b ∈ edgeNbhd G s(u i, v i) ∧ b ∉ s(u i, v i) := by
    intro i b hb h1 h2
    have hbN : b ∈ edgeNbhd G s(u i, v i) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩
      rcases hb with hb | hb
      · exact ⟨u i, by simp, hb⟩
      · exact ⟨v i, by simp, hb⟩
    refine ⟨fun j => ?_, hbN, by simp [h1, h2]⟩
    by_cases hij : j = i
    · subst hij; exact ⟨h1, h2⟩
    · exact ⟨fun h => Finset.disjoint_left.1 (hdisj i j (Ne.symm hij)) hbN (h ▸ mu j),
        fun h => Finset.disjoint_left.1 (hdisj i j (Ne.symm hij)) hbN (h ▸ mv j)⟩
  -- the endpoint fixed to 0 on R
  have hclaim : ∀ i : ↥F, ∃ w ∈ s(u i, v i), ∀ x ∈ indepSets G, x ∈ R →
      (∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) → x w = false := fun i =>
    claim55 G c hc A R hR hR0 u v huA hvA hadj col hcol hdisj z i (hF i i.2)
  choose W hWmem hW using hclaim
  let O : ↥F → Fin n := fun i => if W i = u i then v i else u i
  let newx : (Fin n → Bool) → (↥F → Fin 3) → Fin n → Bool := fun x τ t =>
    if h : ∃ i : ↥F, t = u i then decide (τ h.choose = 1)
    else if h : ∃ i : ↥F, t = v i then decide (τ h.choose = 2) else x t
  have nu : ∀ x τ (i : ↥F), newx x τ (u i) = decide (τ i = 1) := by
    intro x τ i
    have h : ∃ j : ↥F, u i = u j := ⟨i, rfl⟩
    have : h.choose = i := Subtype.ext (hu_inj _ _ h.choose_spec.symm)
    simp only [newx, dif_pos h, this]
  have nv : ∀ x τ (i : ↥F), newx x τ (v i) = decide (τ i = 2) := by
    intro x τ i
    have h0 : ¬ ∃ j : ↥F, v i = u j := fun ⟨j, hj⟩ => hne_uv j i hj.symm
    have h : ∃ j : ↥F, v i = v j := ⟨i, rfl⟩
    have : h.choose = i := Subtype.ext (hv_inj _ _ h.choose_spec.symm)
    simp only [newx, dif_neg h0, dif_pos h, this]
  have nelse : ∀ x τ t, (∀ i : ↥F, t ≠ u i ∧ t ≠ v i) → newx x τ t = x t := by
    intro x τ t ht
    have h0 : ¬ ∃ j : ↥F, t = u j := fun ⟨j, hj⟩ => (ht j).1 hj
    have h1 : ¬ ∃ j : ↥F, t = v j := fun ⟨j, hj⟩ => (ht j).2 hj
    simp only [newx, dif_neg h0, dif_neg h1]
  -- independence of the modified assignment
  have Hedge : ∀ x τ, (∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) → ∀ a b, G.Adj a b →
      (∃ i : ↥F, a = u i ∨ a = v i) → newx x τ a = true → newx x τ b = true → False := by
    intro x τ hcons a b hab ⟨i, hi⟩ ha hb
    have hbz : b ≠ u i → b ≠ v i → False := by
      intro h1 h2
      obtain ⟨hZ, hN, hne⟩ := outside i b (by rcases hi with rfl | rfl <;> [exact Or.inl hab; exact Or.inr hab]) h1 h2
      have : newx x τ b = x b := nelse x τ b fun j => hZ j
      rw [this, hcons b hZ, hF i i.2 b hN hne] at hb
      exact Bool.false_ne_true hb
    rcases hi with rfl | rfl
    · rw [nu] at ha
      have hτ : τ i = 1 := of_decide_eq_true ha
      by_cases h1 : b = u i
      · exact G.ne_of_adj hab h1.symm
      by_cases h2 : b = v i
      · rw [h2, nv, hτ] at hb; exact absurd hb (by decide)
      exact hbz h1 h2
    · rw [nv] at ha
      have hτ : τ i = 2 := of_decide_eq_true ha
      by_cases h2 : b = v i
      · exact G.ne_of_adj hab h2.symm
      by_cases h1 : b = u i
      · rw [h1, nu, hτ] at hb; exact absurd hb (by decide)
      exact hbz h1 h2
  have Hindep : ∀ x τ, x ∈ indepSets G → (∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) →
      newx x τ ∈ indepSets G := by
    intro x τ hx hcons
    unfold indepSets
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b hab ⟨ha, hb⟩ => ?_⟩
    by_cases h1 : ∃ i : ↥F, a = u i ∨ a = v i
    · exact Hedge x τ hcons a b hab h1 ha hb
    by_cases h2 : ∃ i : ↥F, b = u i ∨ b = v i
    · exact Hedge x τ hcons b a hab.symm h2 hb ha
    push_neg at h1 h2
    rw [nelse x τ a h1] at ha
    rw [nelse x τ b h2] at hb
    exact indep G x hx a b hab ha hb
  -- the injection
  have hcard : (Rz ×ˢ (Finset.univ : Finset (↥F → Fin 3))).card ≤
      (Iz ×ˢ (Finset.univ : Finset (↥F → Bool))).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (newx p.1 p.2, fun i : ↥F => p.1 (O i))) ?_ ?_
    · intro p hp
      have hp1 := (hRz p.1).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hIz _).2 ⟨Hindep _ _ hp1.1 hp1.2.2, ?_⟩,
        Finset.mem_univ _⟩)
      intro t ht
      show newx p.1 p.2 t = z t
      rw [nelse p.1 p.2 t fun i => ht i]
      exact hp1.2.2 t ht
    · intro p hp p' hp' heq
      have hp1 := (hRz p.1).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1
      have hp1' := (hRz p'.1).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp')).1
      have e1 : newx p.1 p.2 = newx p'.1 p'.2 := congrArg Prod.fst heq
      have e2 : (fun i : ↥F => p.1 (O i)) = fun i : ↥F => p'.1 (O i) := congrArg Prod.snd heq
      have hτ : p.2 = p'.2 := by
        funext i
        have a1 := congrFun e1 (u i)
        have a2 := congrFun e1 (v i)
        rw [nu, nu] at a1
        rw [nv, nv] at a2
        generalize p.2 i = s at a1 a2
        generalize p'.2 i = s' at a1 a2
        revert a1 a2
        fin_cases s <;> fin_cases s' <;> decide
      have hx : p.1 = p'.1 := by
        funext t
        by_cases h1 : ∃ i : ↥F, t = u i ∨ t = v i
        · obtain ⟨i, hi⟩ := h1
          have hW0 := hW i p.1 hp1.1 hp1.2.1 hp1.2.2
          have hW0' := hW i p'.1 hp1'.1 hp1'.2.1 hp1'.2.2
          have hO := congrFun e2 i
          simp only [O] at hO
          have hWm := Sym2.mem_iff.1 (hWmem i)
          by_cases hWu : W i = u i
          · rw [if_pos hWu] at hO
            rcases hi with rfl | rfl
            · rw [← hWu, hW0, hW0']
            · exact hO
          · have hWv : W i = v i := hWm.resolve_left hWu
            rw [if_neg hWu] at hO
            rcases hi with rfl | rfl
            · exact hO
            · rw [← hWv, hW0, hW0']
        · push_neg at h1
          have := congrFun e1 t
          rwa [nelse _ _ t h1, nelse _ _ t h1] at this
      exact Prod.ext hx hτ
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool]
    at hcard
  linarith [hcard, Nat.mul_comm (3 ^ F.card) Rz.card, Nat.mul_comm (2 ^ F.card) Iz.card]

theorem mem_filter' {α : Type*} (s : Finset α) (p : α → Prop) (inst : DecidablePred p) (x : α) :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem frac_le (f a b : ℕ) (h : 3 ^ f * a ≤ 2 ^ f * b) : (a : ℝ) / b ≤ (2 / 3 : ℝ) ^ f := by
  have h' : (3 : ℝ) ^ f * a ≤ 2 ^ f * b := by exact_mod_cast h
  rw [div_pow]
  by_cases h0 : (b : ℝ) = 0
  · rw [h0, div_zero]; positivity
  · have hpos : (0 : ℝ) < b := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [div_le_div_iff₀ hpos (by positivity)]
    linarith

end CCDD

open DDNNFNeg CCDD in
theorem solution {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 3) (hc : IsProperEdgeColoring G c)
    (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (hR0 : ∀ x ∈ R, fG G c x = false)
    (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hadj : ∀ i, G.Adj (u i) (v i)) (col : Fin 3) (hcol : ∀ i, c s(u i, v i) = col)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z : Fin n → Bool) :
    condFrac (indepSets G) (fun x => x ∈ R)
        (fun x => ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) ≤
      (2 / 3 : ℝ) ^ (Finset.univ.filter (fun i => IsFree G s(u i, v i) z)).card := by
  classical
  unfold condFrac
  refine frac_le _ _ _ (count_bound G c hc A R hR hR0 u v huA hvA hadj col hcol hdisj z _
    (fun i hi => (Finset.mem_filter.1 hi).2) _ _
    (fun x => mem_filter' _ _ _ x) (fun x => mem_filter' _ _ _ x))
