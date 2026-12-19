-- Prove2me | solution 1 for ChoresWMMS.threshold_nat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:47.276114+00:00
-- url     : https://prove2.me/submissions/3afb41e9-7ffb-4239-8839-16249de69164

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace TN

open Finset

variable {n m : ℕ}

theorem sum_nat (s : Finset ℕ) (f : ℕ → ℝ) :
    (∀ j ∈ s, ∃ k : ℕ, f j = k) → ∃ K : ℕ, ∑ j ∈ s, f j = K := by
  refine Finset.induction_on s ?_ ?_
  · intro _; exact ⟨0, by simp⟩
  · intro a s ha ih h
    obtain ⟨K, hK⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨k, hk⟩ := h a (mem_insert_self a s)
    exact ⟨k + K, by rw [sum_insert ha, hk, hK]; push_cast; ring⟩

theorem gw_mem (I : Instance (Fin n) (Fin m)) (r : ℕ) (h1 : 1 ≤ r) (hk : r ≤ numGroups I) :
    ∃ a, groupWeight I r = I.w a := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  simp only [weightValues, mem_image] at hm
  obtain ⟨a, _, ha⟩ := hm
  exact ⟨a, ha.symm⟩

theorem gw_strict (I : Instance (Fin n) (Fin m)) (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q)
    (hq : q ≤ numGroups I) : groupWeight I q < groupWeight I p := by
  unfold groupWeight
  rw [dif_pos (⟨by omega, hq⟩ : 1 ≤ q ∧ q ≤ numGroups I),
    dif_pos (⟨hp, by omega⟩ : 1 ≤ p ∧ p ≤ numGroups I)]
  apply ((weightValues I).orderEmbOfFin rfl).strictMono
  show numGroups I - q < numGroups I - p
  omega

end TN
end ChoresWMMS

open ChoresWMMS ChoresWMMS.TN Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) :
    ∃ L : ℕ, threshold I r = L := by
  have hw0 : 0 < I.w 0 := hI.1.1 0
  obtain ⟨b, hb⟩ := gw_mem I r hr1 hrk
  obtain ⟨pr, hpr⟩ := hI.2.2.2.1 b
  unfold threshold
  rw [sum_div]
  apply sum_nat
  intro j hj
  rw [mem_Ico] at hj
  obtain ⟨a, ha⟩ := gw_mem I j hj.1 (by omega)
  obtain ⟨pj, hpj⟩ := hI.2.2.2.1 a
  have hlt := gw_strict I j r hj.1 hj.2 hrk
  rw [ha, hpj, hb, hpr] at hlt
  have hpjr : pj < pr := by
    by_contra hc
    push Not at hc
    have : (2:ℝ) ^ pr ≤ 2 ^ pj := pow_le_pow_right₀ (by norm_num) hc
    have : I.w 0 / 2 ^ pj ≤ I.w 0 / 2 ^ pr :=
      div_le_div_of_nonneg_left hw0.le (by positivity) this
    linarith
  refine ⟨groupSize I j * 2 ^ (pr - pj), ?_⟩
  unfold groupTotal
  rw [ha, hpj, hb, hpr]
  have e : (2:ℝ) ^ pr = 2 ^ pj * 2 ^ (pr - pj) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [e]
  field_simp
