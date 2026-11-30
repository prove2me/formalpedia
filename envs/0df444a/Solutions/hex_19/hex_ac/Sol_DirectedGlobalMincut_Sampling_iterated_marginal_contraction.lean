-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.iterated_marginal_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:53.196236+00:00
-- url     : https://prove2.me/submissions/84412538-9a2f-4d3a-a030-5b84452cb1a4

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace SR

variable {n m : ℕ}

lemma tree_reach (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩

lemma tree_card_le (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T.card ≤ n - 1 := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have h1 : T.card ≤ (Finset.univ.erase r).card := by
    apply Finset.card_le_card_of_injOn (fun e => G.head e)
    · intro e he
      have := A.root_inDeg e (by rw [hA]; exact he)
      rw [hr] at this
      simp [this]
    · intro e1 h1 e2 h2 heq
      have hv : G.head e1 ≠ r := by
        have := A.root_inDeg e1 (by rw [hA]; exact h1); rwa [hr] at this
      obtain ⟨a, _, hu⟩ := A.inDeg_one (G.head e1) (by rw [hV]; exact Finset.mem_univ _)
        (by rw [hr]; exact hv)
      rw [hA] at hu
      exact (hu e1 ⟨h1, rfl⟩).trans (hu e2 ⟨h2, heq.symm⟩).symm
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  exact h1

noncomputable def E {α : Type} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ := ∑ a, (μ a).toReal * g a

lemma pmf_sum_toReal {α : Type} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  have := μ.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

lemma bind_toReal {α : Type} [Fintype α] (μ : PMF α) (κ : α → PMF α) (b : α) :
    ((μ.bind κ) b).toReal = ∑ a, (μ a).toReal * ((κ a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl; intro a _; rw [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma E_bind {α : Type} [Fintype α] (μ : PMF α) (κ : α → PMF α) (g : α → ℝ) :
    E (μ.bind κ) g = ∑ a, (μ a).toReal * E (κ a) g := by
  unfold E
  simp_rw [bind_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring

lemma E_pure {α : Type} [Fintype α] (a : α) (g : α → ℝ) : E (PMF.pure a) g = g a := by
  unfold E
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

lemma E_mono_support {α : Type} [Fintype α] (μ : PMF α) (g h : α → ℝ)
    (hgh : ∀ a ∈ μ.support, g a ≤ h a) : E μ g ≤ E μ h := by
  unfold E
  apply Finset.sum_le_sum; intro a _
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hgh a ha) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

lemma E_add {α : Type} [Fintype α] (μ : PMF α) (g h : α → ℝ) :
    E μ (fun a => g a + h a) = E μ g + E μ h := by
  unfold E; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring

lemma E_const {α : Type} [Fintype α] (μ : PMF α) (c : ℝ) : E μ (fun _ => c) = c := by
  unfold E; rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]

lemma E_smul {α : Type} [Fintype α] (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    E μ (fun a => c * g a) = c * E μ g := by
  unfold E; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

lemma E_sum {α ι : Type} [Fintype α] (μ : PMF α) (s : Finset ι) (g : ι → α → ℝ) :
    E μ (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, E μ (g i) := by
  unfold E; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

theorem main (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e) ∧
    (∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 → 16 * n ≤ 2 ^ t →
      1 / 2 < ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0)) := by
  set μ : ℕ → PMF (Finset (Fin m)) := fun t => (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hsucc : ∀ t, μ (t + 1) = (μ t).bind κ := by
    intro t; simp only [hμ]; rw [Function.iterate_succ_apply']
  have hzero : μ 0 = PMF.pure T₀ := rfl

  have hsupp : ∀ t, ∀ T ∈ (μ t).support, IsTree G r T := by
    intro t
    induction t with
    | zero => intro T hT; rw [hzero, PMF.support_pure] at hT; rw [hT]; exact hT₀
    | succ t ih =>
      intro T hT
      rw [hsucc, PMF.mem_support_bind_iff] at hT
      obtain ⟨a, ha, hTa⟩ := hT
      exact hκT a (ih a ha) T hTa

  have hmarg : ∀ t e, E (μ t) (fun T => incidence T e) ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e := by
    intro t e
    induction t with
    | zero => rw [hzero, E_pure]; simp
    | succ t ih =>
      rw [hsucc, E_bind]
      have step : ∑ a, ((μ t) a).toReal * E (κ a) (fun T => incidence T e) ≤
          ∑ a, ((μ t) a).toReal * ((incidence a e + q e) / 2) := by
        apply Finset.sum_le_sum; intro a _
        by_cases ha : a ∈ (μ t).support
        · exact mul_le_mul_of_nonneg_left (hκE a (hsupp t a ha) e) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      have h2 : ∑ a, ((μ t) a).toReal * ((incidence a e + q e) / 2) =
          (E (μ t) (fun T => incidence T e) + q e) / 2 := by
        have hs := pmf_sum_toReal (μ t)
        unfold E
        have : ∑ a, ((μ t) a).toReal * ((incidence a e + q e) / 2) =
            (∑ a, ((μ t) a).toReal * incidence a e) / 2 + (q e / 2) * ∑ a, ((μ t) a).toReal := by
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _; ring
        rw [this, hs]; ring
      rw [h2] at step
      calc _ ≤ _ := step
        _ ≤ ((1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e + q e) / 2 := by linarith
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hsupp t, fun e => hmarg t e, ?_⟩
  intro S hS hq ht

  set X : Finset (Fin m) → ℝ := fun T => ∑ e ∈ G.enteringArcs S, incidence T e with hX
  have hXcard : ∀ T, X T = ((T ∩ G.enteringArcs S).card : ℝ) := by
    intro T; simp only [hX]; unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hEX : E (μ t) X ≤ (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e +
      (2 : ℝ)⁻¹ ^ t * X T₀ := by
    simp only [hX]
    rw [E_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e _ => hmarg t e)
  have hc0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ t := by positivity
  have hc1 : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hX0 : X T₀ ≤ (n : ℝ) - 1 := by
    rw [hXcard]
    have h1 := Finset.card_le_card (Finset.inter_subset_left : T₀ ∩ G.enteringArcs S ⊆ T₀)
    have h2 := tree_card_le G r T₀ hT₀
    have hn : 1 ≤ n := by
      obtain ⟨⟨v, _⟩, _⟩ := hS; exact Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact v.elim0)
    have : ((T₀ ∩ G.enteringArcs S).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    rw [Nat.cast_sub hn] at this; simpa using this
  have h2t : (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 1 / 16 := by
    have : (16 * n : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast ht
    rw [inv_pow]
    have hpos : (0 : ℝ) < 2 ^ t := by positivity
    rw [inv_mul_lt_iff₀ hpos]; nlinarith
  have hfirst : (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e < 4 / 3 := by
    by_cases hneg : ∑ e ∈ G.enteringArcs S, q e < 0
    · have : (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
      linarith
    · push Not at hneg
      have : (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e ≤ ∑ e ∈ G.enteringArcs S, q e := by
        nlinarith
      linarith
  have hEX' : E (μ t) X < 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hX0 hc0.le
    linarith

  have hpt : ∀ T ∈ (μ t).support, 2 - (if OneRespects G T S then (1 : ℝ) else 0) ≤ X T := by
    intro T hT
    have h1 := tree_enters G r T (hsupp t T hT) S hS
    rw [hXcard]
    unfold OneRespects
    by_cases h : (T ∩ G.enteringArcs S).card = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]
      have : 2 ≤ (T ∩ G.enteringArcs S).card := by omega
      have : (2 : ℝ) ≤ ((T ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
      linarith
  have hlow := E_mono_support (μ t) _ _ hpt
  have hsplit : E (μ t) (fun T => 2 - (if OneRespects G T S then (1 : ℝ) else 0)) =
      2 - E (μ t) (fun T => if OneRespects G T S then (1 : ℝ) else 0) := by
    have := E_add (μ t) (fun _ => (2 : ℝ)) (fun T => -(if OneRespects G T S then (1 : ℝ) else 0))
    rw [E_const] at this
    have h2 := E_smul (μ t) (-1) (fun T => if OneRespects G T S then (1 : ℝ) else 0)
    simp only [neg_one_mul] at h2
    rw [h2] at this
    rw [show (fun T => 2 - (if OneRespects G T S then (1 : ℝ) else 0)) =
      (fun T => 2 + -(if OneRespects G T S then (1 : ℝ) else 0)) from by funext T; ring]
    rw [this]; ring
  rw [hsplit] at hlow
  have : 1 / 2 < E (μ t) (fun T => if OneRespects G T S then (1 : ℝ) else 0) := by linarith
  exact this

end SR

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e) ∧
    (∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 → 16 * n ≤ 2 ^ t →
      1 / 2 < ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0)) :=
  SR.main G r q κ hκT hκE T₀ hT₀ t
