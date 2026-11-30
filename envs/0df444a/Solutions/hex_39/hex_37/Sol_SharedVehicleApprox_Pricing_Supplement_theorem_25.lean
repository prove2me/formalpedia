-- Prove2me | solution 1 for SharedVehicleApprox.Pricing.Supplement.theorem_25
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:10.88949+00:00
-- url     : https://prove2.me/submissions/e4aa18ef-fdd4-41e1-8a50-3eb9e2610aaf

import Mathlib
import Definitions.hex_ad.hex_e2.Def_QueueingFundamentals_Networks_ClosedJackson
import Definitions.hex_89.hex_c8.Def_SharedVehicleApprox_Pricing_Model

open Finset QueueingFundamentals.Networks

open SharedVehicleApprox
open SharedVehicleApprox.Pricing

/-- Theorem 25, Appendix A, p. 34: any nonnegative conserved flow bounded by demand
can be approximated in throughput by a balanced quantile policy with connected support.
This includes every infinite-unit flow in the source, independently of the allocation of
units among its components (Propositions 7 and 8). The output has positive infinite-unit
flow on precisely its demand support, and its throughput is computed by `objInf`. -/
theorem solution {n : ℕ} [NeZero n]
    (φ : Fin n → Fin n → ℝ) (hφ : ∀ i j, 0 ≤ φ i j)
    (hconn : SupportConnected φ (fun _ _ => 1))
    (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ φ i j)
    (hbal : ∀ i, ∑ j, f i j = ∑ k, f k i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q' : Fin n → Fin n → ℝ,
      IsRelaxFeasible φ q' ∧ SupportConnected φ q' ∧
      (1 - ε) * (∑ i, ∑ j, f i j) ≤ objInf φ (fun _ _ _ => 1) q' (fun _ => 1) ∧
      ∀ (ρ : Fin n → ℝ), (∀ i, 0 < ρ i) → IsTraffic φ q' ρ →
        (1 - ε) * (∑ i, ∑ j, f i j) ≤ objInf φ (fun _ _ _ => 1) q' ρ := by
          classical
          have hpath : ∀ u v, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < φ a b * 1) u v →
              ∃ h : Fin n → Fin n → ℝ, (∀ a b, 0 ≤ h a b) ∧ (∀ a b, 0 < h a b → 0 < φ a b) ∧
                ∀ x, ∑ j, h x j - ∑ k, h k x
                  = (if x = u then (1:ℝ) else 0) - (if x = v then 1 else 0) := by
            intro u v huv
            induction huv with
            | refl => exact ⟨fun _ _ => 0, fun _ _ => le_refl _, fun _ _ h => absurd h (lt_irrefl _),
                fun x => by simp⟩
            | @tail b c _ hbc ih =>
              obtain ⟨h, h0, hpos, hnet⟩ := ih
              refine ⟨fun a d => h a d + (if a = b then 1 else 0) * (if d = c then 1 else 0), ?_, ?_, ?_⟩
              · intro a d
                have := h0 a d
                have : (0:ℝ) ≤ (if a = b then 1 else 0) * (if d = c then 1 else 0) := by
                  split_ifs <;> norm_num
                dsimp only; linarith
              · intro a d had
                by_cases hab : a = b ∧ d = c
                · obtain ⟨rfl, rfl⟩ := hab; simpa using hbc.2
                · have : (if a = b then (1:ℝ) else 0) * (if d = c then 1 else 0) = 0 := by
                    by_cases h1 : a = b <;> by_cases h2 : d = c <;> simp_all
                  simp only [this, add_zero] at had; exact hpos a d had
              · intro x
                have := hnet x
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq',
                  Finset.mem_univ, if_true]
                linarith
          have hcyc : ∀ a b, ∃ C : Fin n → Fin n → ℝ, (∀ x y, 0 ≤ C x y) ∧ (∀ x y, 0 < C x y → 0 < φ x y) ∧
              (∀ x, ∑ j, C x j = ∑ k, C k x) ∧ (a ≠ b ∧ 0 < φ a b * 1 → 0 < C a b) := by
            intro a b
            by_cases hab : a ≠ b ∧ 0 < φ a b * 1
            · obtain ⟨h, h0, hpos, hnet⟩ := hpath b a (hconn b a)
              refine ⟨fun x y => h x y + (if x = a then 1 else 0) * (if y = b then 1 else 0), ?_, ?_, ?_, ?_⟩
              · intro x y
                have := h0 x y
                have : (0:ℝ) ≤ (if x = a then 1 else 0) * (if y = b then 1 else 0) := by
                  split_ifs <;> norm_num
                dsimp only; linarith
              · intro x y hxy
                by_cases hxy' : x = a ∧ y = b
                · obtain ⟨rfl, rfl⟩ := hxy'; simpa using hab.2
                · have : (if x = a then (1:ℝ) else 0) * (if y = b then 1 else 0) = 0 := by
                    by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp_all
                  simp only [this, add_zero] at hxy; exact hpos x y hxy
              · intro x
                have := hnet x
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq',
                  Finset.mem_univ, if_true]
                linarith
              · intro _
                have := h0 a b
                simp
                linarith
            · exact ⟨fun _ _ => 0, fun _ _ => le_refl _, fun _ _ h => absurd h (lt_irrefl _),
                fun x => by simp, fun h => absurd h hab⟩
          choose C hC0 hCpos hCbal hCe using hcyc
          set G : Fin n → Fin n → ℝ := fun x y => ∑ a, ∑ b, C a b x y with hG
          have hG0 : ∀ x y, 0 ≤ G x y := fun x y =>
            Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hC0 a b x y))
          have hGpos : ∀ x y, 0 < G x y → 0 < φ x y := by
            intro x y hxy
            by_contra hneg
            have : G x y = 0 := Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ =>
              le_antisymm (not_lt.mp (fun h => hneg (hCpos a b x y h))) (hC0 a b x y)))
            linarith
          have hGbal : ∀ x, ∑ j, G x j = ∑ k, G k x := by
            intro x
            calc ∑ j, G x j = ∑ a, ∑ b, ∑ j, C a b x j := by
                  simp only [hG]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
              _ = ∑ a, ∑ b, ∑ k, C a b k x := by simp only [hCbal]
              _ = ∑ k, G k x := by
                  symm
                  simp only [hG]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          have hGedge : ∀ a b, a ≠ b ∧ 0 < φ a b * 1 → 0 < G a b := by
            intro a b h
            have h1 : C a b a b ≤ ∑ b', C a b' a b :=
              Finset.single_le_sum (f := fun b' => C a b' a b) (fun b' _ => hC0 a b' a b) (Finset.mem_univ b)
            have h2 : ∑ b', C a b' a b ≤ ∑ a', ∑ b', C a' b' a b :=
              Finset.single_le_sum (f := fun a' => ∑ b', C a' b' a b)
                (fun a' _ => Finset.sum_nonneg fun b' _ => hC0 a' b' a b) (Finset.mem_univ a)
            have := hCe a b h
            show 0 < ∑ a', ∑ b', C a' b' a b
            linarith
          set p : Fin n → Fin n → ℝ := fun x y => if φ x y = 0 then 0 else f x y / φ x y with hp
          set g : Fin n → Fin n → ℝ := fun x y => if φ x y = 0 then 0 else G x y / φ x y with hg
          have hφp : ∀ x y, φ x y * p x y = f x y := by
            intro x y
            simp only [hp]
            split_ifs with h
            · have := hf x y; rw [h] at this; linarith [this.1, this.2]
            · field_simp
          have hφg : ∀ x y, φ x y * g x y = G x y := by
            intro x y
            simp only [hg]
            split_ifs with h
            · rcases (hG0 x y).lt_or_eq with h' | h'
              · have := hGpos x y h'; rw [h] at this; exact absurd this (lt_irrefl _)
              · rw [← h']; ring
            · field_simp
          have hp01 : ∀ x y, 0 ≤ p x y ∧ p x y ≤ 1 := by
            intro x y
            simp only [hp]
            split_ifs with h
            · norm_num
            · have hpos : 0 < φ x y := lt_of_le_of_ne (hφ x y) (Ne.symm h)
              exact ⟨div_nonneg (hf x y).1 hpos.le, (div_le_one hpos).2 (hf x y).2⟩
          have hg0 : ∀ x y, 0 ≤ g x y := by
            intro x y
            simp only [hg]
            split_ifs with h
            · exact le_refl _
            · exact div_nonneg (hG0 x y) (hφ x y)
          set M : ℝ := 1 + ∑ x, ∑ y, g x y with hMdef
          have hgM : ∀ x y, g x y ≤ M := by
            intro x y
            have h1 : g x y ≤ ∑ y', g x y' :=
              Finset.single_le_sum (f := fun y' => g x y') (fun y' _ => hg0 x y') (Finset.mem_univ y)
            have h2 : ∑ y', g x y' ≤ ∑ x', ∑ y', g x' y' :=
              Finset.single_le_sum (f := fun x' => ∑ y', g x' y')
                (fun x' _ => Finset.sum_nonneg fun y' _ => hg0 x' y') (Finset.mem_univ x)
            linarith
          have hM : 0 < M := by
            have : 0 ≤ ∑ x, ∑ y, g x y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hg0 x y
            linarith
          obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
            ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
          set q' : Fin n → Fin n → ℝ := fun x y => (1 - δ) * p x y + δ * (g x y / M) with hq'
          have hφq : ∀ x y, φ x y * q' x y = (1 - δ) * f x y + (δ / M) * G x y := by
            intro x y
            rw [← hφp, ← hφg]; simp only [hq']; field_simp
          have hφq0 : ∀ x y, 0 ≤ φ x y * q' x y := by
            intro x y
            rw [hφq]
            exact add_nonneg (mul_nonneg (by linarith) (hf x y).1) (mul_nonneg (div_pos hδ0 hM).le (hG0 x y))
          have hbalq : IsBalanced φ q' := by
            intro i
            simp only [hφq, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hbal i, hGbal i]
          have hconnq : SupportConnected φ q' := by
            intro i j
            refine Relation.ReflTransGen.mono (p := fun a b => a ≠ b ∧ 0 < φ a b * q' a b)
              (fun a b (hab : a ≠ b ∧ 0 < φ a b * 1) => ⟨hab.1, ?_⟩) i j (hconn i j)
            rw [hφq]
            exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hf a b).1)
              (mul_pos (div_pos hδ0 hM) (hGedge a b hab))
          have hsum : (1 - ε) * (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, φ i j * q' i j := by
            simp only [hφq, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hF : 0 ≤ ∑ i, ∑ j, f i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hf i j).1
            have hGs : 0 ≤ ∑ i, ∑ j, G i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG0 i j
            nlinarith [mul_nonneg (div_pos hδ0 hM).le hGs, mul_le_mul_of_nonneg_right hδε hF]
          have hobj : ∀ ρ : Fin n → ℝ, 0 < rmax ρ → (∀ i, ρ i = rmax ρ) →
              objInf φ (fun _ _ _ => 1) q' ρ = ∑ i, ∑ j, φ i j * q' i j := by
            intro ρ hpos hρ
            unfold objInf availInf rewardCurve
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hρ i, div_self hpos.ne', one_mul]
            simp
          refine ⟨q', ⟨fun x y => ⟨?_, ?_⟩, hbalq⟩, hconnq, ?_, ?_⟩
          · simp only [hq']
            exact add_nonneg (mul_nonneg (by linarith) (hp01 x y).1) (mul_nonneg hδ0.le (div_nonneg (hg0 x y) hM.le))
          · simp only [hq']
            have h1 : (1 - δ) * p x y ≤ 1 - δ := mul_le_of_le_one_right (by linarith) (hp01 x y).2
            have h2 : δ * (g x y / M) ≤ δ := mul_le_of_le_one_right hδ0.le ((div_le_one hM).2 (hgM x y))
            linarith
          · have hr : rmax (fun _ : Fin n => (1:ℝ)) = 1 := by
              unfold rmax; exact Finset.sup'_const _ _
            rw [hobj _ (by rw [hr]; norm_num) (fun i => hr.symm)]
            exact hsum
          · intro ρ hρpos htr
            obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Fin n)) ρ
            have hle : ∀ j, ρ j ≤ ρ i0 := fun j => hi0 ▸ Finset.le_sup' ρ (Finset.mem_univ j)
            have hstep : ∀ a b, (a ≠ b ∧ 0 < φ a b * q' a b) → ρ b = ρ i0 → ρ a = ρ i0 := by
              intro a b hab hb
              have h1 := htr b
              have h2 := hbalq b
              have h3 : ∑ j, (ρ i0 - ρ j) * (φ j b * q' j b) = 0 := by
                have : ∑ j, (ρ i0 - ρ j) * (φ j b * q' j b)
                    = ρ i0 * ∑ j, φ j b * q' j b - ∑ j, ρ j * φ j b * q' j b := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl (fun j _ => by ring)
                rw [this, h1, h2, hb]; ring
              have hnn : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ (ρ i0 - ρ j) * (φ j b * q' j b) :=
                fun j _ => mul_nonneg (by linarith [hle j]) (hφq0 j b)
              have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h3 a (mem_univ a)
              rcases mul_eq_zero.1 this with h | h
              · linarith
              · linarith [hab.2]
            have hall : ∀ j, ρ j = ρ i0 := by
              intro j
              have hp := hconnq j i0
              induction hp using Relation.ReflTransGen.head_induction_on with
              | refl => rfl
              | head hab _ ih => exact hstep _ _ hab ih
            have hrm : rmax ρ = ρ i0 := hi0
            rw [hobj ρ (by rw [hrm]; exact hρpos i0) (fun i => by rw [hrm]; exact hall i)]
            exact hsum
