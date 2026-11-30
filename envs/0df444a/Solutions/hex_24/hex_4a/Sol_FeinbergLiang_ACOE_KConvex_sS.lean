-- Prove2me | solution 1 for FeinbergLiang.ACOE.KConvex_sS
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:01.634468+00:00
-- url     : https://prove2.me/submissions/7add1f43-64b5-4026-96af-121f761cce13

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_BAS1

theorem kc_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → ℝ} (hG : KConvex K G) {a z b : ℝ}
    (ha : a ≤ z) (hb : z ≤ b) (hab : a < b) (l : ℝ) (hl : z - a ≤ l * (b - a))
    (hbr : 0 ≤ G b - G a + K) : G z ≤ G a + l * (G b - G a + K) := by
  have hba : 0 < b - a := by linarith
  set μ := (z - a) / (b - a) with hμ
  have hμl : μ ≤ l := by rw [hμ, div_le_iff₀ hba]; linarith
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hba.le
  have key : G z ≤ G a + μ * (G b - G a + K) := by
    rcases eq_or_lt_of_le ha with h1 | h1
    · subst h1; simp [hμ]
    rcases eq_or_lt_of_le hb with h2 | h2
    · subst h2
      have : μ = 1 := by rw [hμ]; field_simp
      rw [this]; linarith
    have hμ1 : μ < 1 := by rw [hμ, div_lt_one hba]; linarith
    have hμpos : 0 < μ := div_pos (by linarith) hba
    have hz : (1 - μ) * a + μ * b = z := by
      rw [hμ]; field_simp; ring
    have := hG a b hab.le μ hμpos hμ1
    rw [hz] at this
    linarith
  calc G z ≤ G a + μ * (G b - G a + K) := key
    _ ≤ G a + l * (G b - G a + K) := by nlinarith

end FLA_BAS1

open FLA_BAS1 in
theorem solution (K : ℝ) (hK : 0 ≤ K) (G : ℝ → ℝ) (hG : KConvex K G) (hGc : Continuous G)
    (hcoer : Tendsto G (cocompact ℝ) atTop) (S : ℝ) (hS : ∀ x, G S ≤ G x) :
    BddBelow {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ∧
    sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ≤ S ∧
    G (sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S}) = K + G S ∧
    (∀ x, x < sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} → K + G S < G x) ∧
    (∀ x, sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ≤ x → ∀ y, x ≤ y → G x ≤ K + G y) := by
  set A := {x : ℝ | x ≤ S ∧ G x ≤ K + G S} with hA
  have hbot : Tendsto G atBot atTop := hcoer.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hbot.eventually (eventually_gt_atTop (K + G S)))
  have hbdd : BddBelow A := ⟨M, fun x hx => by
    by_contra h; push Not at h
    have := hM x h.le; linarith [hx.2]⟩
  have hSA : S ∈ A := ⟨le_rfl, by linarith⟩
  have hne : A.Nonempty := ⟨S, hSA⟩
  have hcl : IsClosed A := (isClosed_le continuous_id continuous_const).inter
    (isClosed_le hGc continuous_const)
  set s := sInf A with hs
  have hsA : s ∈ A := hcl.csInf_mem hne hbdd
  have hsS : s ≤ S := csInf_le hbdd hSA
  have hlt : ∀ x, x < s → K + G S < G x := by
    intro x hx
    by_contra h; push Not at h
    have : s ≤ x := csInf_le hbdd ⟨by linarith, h⟩
    linarith
  have hGs : G s = K + G S := by
    refine le_antisymm hsA.2 ?_
    have ht : Tendsto G (𝓝[<] s) (𝓝 (G s)) := (hGc.tendsto s).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hlt x hx).le
  refine ⟨hbdd, hsS, hGs, hlt, ?_⟩
  intro x hx y hy
  rcases le_or_gt x S with hxS | hxS
  · rcases eq_or_lt_of_le hx with h | h
    · rw [← h, hGs]; linarith [hS y]
    · have hk := kc_le hK hG (a := s) (b := S) h.le hxS (by linarith) 1 (by linarith)
        (by rw [hGs]; linarith)
      rw [hGs] at hk; linarith [hS y]
  · have hk := kc_le hK hG (a := S) (b := y) hxS.le hy (by linarith) 1 (by linarith)
      (by linarith [hS y])
    linarith
