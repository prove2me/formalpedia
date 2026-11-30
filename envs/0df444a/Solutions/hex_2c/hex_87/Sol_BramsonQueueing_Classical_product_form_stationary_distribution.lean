-- Prove2me | solution 1 for BramsonQueueing.Classical.product_form_stationary_distribution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:19.217935+00:00
-- url     : https://prove2.me/submissions/d6f1c39a-35ae-4635-9f04-e186ad09bdd4

import Theorems.hex_6c.hex_fc.Thm_BramsonQueueing_Classical_PF_stationary_of_subbalance
import Theorems.hex_e3.hex_b6.Thm_BramsonQueueing_Classical_PF_node_valid
import Theorems.hex_a7.hex_4c.Thm_BramsonQueueing_Classical_PF_mass_tsum
import Theorems.hex_d8.hex_24.Thm_BramsonQueueing_Classical_PF_mass_remove_balance
import Theorems.hex_dc.hex_4a.Thm_BramsonQueueing_Classical_PF_mass_partial_balance
import Theorems.hex_ce.hex_9d.Thm_BramsonQueueing_Classical_PF_network_balance
import Theorems.hex_29.hex_03.Thm_BramsonQueueing_Classical_PF_tsum_pi_prod

open scoped NNReal ENNReal
open BramsonQueueing.Classical

instance PFmain_countableState {C : Type*} [Fintype C] (D : Station C) : Countable D.State := by
  unfold Station.State; infer_instance

theorem solution {J C : Type*}
    [Fintype J] [Nonempty J] [Fintype C] [Nonempty C]
    (station : C → J) (D : J → Station C) (R : Routing C)
    (hD : MixedValid station D R) :
    let lam : C → ℝ≥0∞ := fun l =>
      ∑ k, (R.external k : ℝ≥0∞) * ∑' n, R.paths n k l
    let m : J → C → ℝ≥0∞ := fun j k =>
      if (D j).kelly then ((D j).commonMean : ℝ≥0∞)
      else ∑' s : ℕ, (s : ℝ≥0∞) * ((D j).mixture k s : ℝ≥0∞) *
        ((D j).stageMean k s : ℝ≥0∞)
    let ρ : J → ℝ≥0∞ := fun j => ∑ k ∈ (D j).classes, m j k * lam k
    let B : J → ℝ≥0∞ := fun j => ∑' n : ℕ, ρ j ^ n /
      ∏ i ∈ Finset.range n, ((D j).phi (i+1) : ℝ≥0∞)
    let π : (∀ j, (D j).State) → ℝ≥0∞ := fun x => ∏ j, (B j)⁻¹ *
      ∏ i : Fin (x j).val.length,
        let a := (x j).val.get i
        (if (D j).kelly then ((D j).commonMean : ℝ≥0∞) * lam a.1
         else ((D j).mixture a.1 a.2.1 : ℝ≥0∞) *
           ((D j).stageMean a.1 a.2.1 : ℝ≥0∞) * lam a.1) /
          ((D j).phi (i.val+1) : ℝ≥0∞)
    (∀ j, B j ≠ ⊤) →
      (∑' x, π x = 1) ∧ ∀ t, 0 ≤ t → ∀ y,
        ∑' x, π x * transition (network station (fun j => (D j).node) R).rate t x y = π y := by
  classical
  intro lam m ρ B π hB
  obtain ⟨hR, hDv, hcls, hreg, -⟩ := hD
  have hlamT : lam = R.traffic := rfl
  have hlam : ∀ k, lam k ≠ ⊤ := by
    intro k
    simp only [lam]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hR.2 i k)
  have hm : ∀ j k, m j k = (D j).mean k := by
    intro j k
    simp only [m, Station.mean, Station.prob, Station.meanStage]
    cases hk : (D j).kelly
    · simp
    · simp only [if_true]
      rw [tsum_eq_single 1]
      · simp
      · intro s hs; simp [hs]
  have hBj : ∀ j, B j = (D j).normalizer lam := by
    intro j
    simp only [B, ρ, Station.normalizer, Station.load, hm]
  have hπ : π = fun x => ∏ j, (D j).mass lam (x j) := by
    funext x
    simp only [π, Station.mass, hBj]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hv : (D j).jobValid ((x j).val.get i) := (x j).property _ (List.get_mem _ _)
    simp only [Station.prob, Station.meanStage]
    cases hk : (D j).kelly
    · simp
    · have h1 : ((x j).val[(i : ℕ)]).2.1 = 1 := by
        have := hv.2.1
        simp only [Station.prob, hk, if_true] at this
        by_contra hne
        simp only [List.get_eq_getElem] at this
        simp [hne] at this
      simp [h1]
  have hmass1 : ∀ j, ∑' a, (D j).mass lam a = 1 := fun j =>
    PF.mass_tsum (D j) (hDv j) lam hlam (by rw [← hBj]; exact hB j)
  have hnorm : ∑' x, π x = 1 := by
    rw [hπ, PF.tsum_pi_prod (fun j a => (D j).mass lam a)]
    simp [hmass1]
  refine ⟨hnorm, ?_⟩
  have hst := PF.stationary_of_subbalance (network station (fun j => (D j).node) R).rate π hreg hnorm
    (by
      intro y
      rw [hπ]
      refine le_of_eq ?_
      exact PF.network_balance station (fun j => (D j).node) R hR (fun j => PF.node_valid (D j) (hDv j))
        (fun j k => hcls j k) (fun j a => (D j).mass lam a)
        (fun j a => ne_top_of_le_ne_top (by simp) ((hmass1 j) ▸ ENNReal.le_tsum a))
        (fun j k hk a => by
          rw [← hlamT]; exact PF.mass_remove_balance (D j) (hDv j) lam hlam k hk a)
        (fun j a => by
          rw [← hlamT]; exact PF.mass_partial_balance (D j) (hDv j) lam hlam a) y)
  exact hst.2
