-- Prove2me | solution 1 for LatentRobust.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:22:49.347989+00:00
-- url     : https://prove2.me/submissions/fd2620b7-1231-407c-b814-da63226fad20

import Mathlib
import Definitions.hex_9a.hex_6a.Def_LatentRobust_sgn
import Definitions.hex_38.hex_4f.Def_LatentRobust_boundaryRisk

open MeasureTheory

namespace LatentRobustProp22

theorem risk_eq {d : ℕ} (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (hlabel : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    (η : (Fin d → ℝ) → ℝ) (hη_meas : Measurable η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hη : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      P (A ×ˢ {(1 : ℝ)}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂(P.map Prod.fst))
    (h : (Fin d → ℝ) → ℝ) (hh_meas : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    P {xy | h xy.1 * xy.2 ≤ 0} =
      ∫⁻ x, ENNReal.ofReal (if h x = 1 then 1 - η x else η x) ∂(P.map Prod.fst) := by
  set L : Set ((Fin d → ℝ) × ℝ) := {xy | xy.2 = 1 ∨ xy.2 = -1} with hL
  have hLc : P Lᶜ = 0 := by
    rw [ae_iff] at hlabel; simpa [hL, Set.compl_ofPred] using hlabel
  have hb : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      P (A ×ˢ {(-1 : ℝ)}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂(P.map Prod.fst) := by
    intro A hA
    have hsum : P (A ×ˢ {(-1 : ℝ)}) + P (A ×ˢ {(1 : ℝ)}) = (P.map Prod.fst) A := by
      rw [Measure.map_apply measurable_fst hA, ← measure_inter_conull (s := Prod.fst ⁻¹' A) hLc]
      have : Prod.fst ⁻¹' A ∩ L = A ×ˢ {(-1 : ℝ)} ∪ A ×ˢ {(1 : ℝ)} := by
        ext ⟨x, y⟩; simp [hL]; tauto
      rw [this, measure_union]
      · rw [Set.disjoint_prod]; right; norm_num
      · exact hA.prod (measurableSet_singleton _)
    have hint : ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂(P.map Prod.fst) +
        ∫⁻ x in A, ENNReal.ofReal (η x) ∂(P.map Prod.fst) = (P.map Prod.fst) A := by
      rw [← lintegral_add_right _ (hη_meas.ennreal_ofReal)]
      have : ∀ x, ENNReal.ofReal (1 - η x) + ENNReal.ofReal (η x) = 1 := by
        intro x; rw [← ENNReal.ofReal_add (by linarith [hη1 x]) (hη0 x)]; simp
      simp only [this, setLIntegral_one]
    rw [← hη A hA] at hint
    rw [← hint] at hsum
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 hsum
  set H : Set (Fin d → ℝ) := {x | h x = 1} with hH
  have hHm : MeasurableSet H := hh_meas (measurableSet_singleton 1)
  rw [← measure_inter_conull hLc]
  have hS : {xy : (Fin d → ℝ) × ℝ | h xy.1 * xy.2 ≤ 0} ∩ L =
      H ×ˢ {(-1 : ℝ)} ∪ Hᶜ ×ˢ {(1 : ℝ)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hL, hH, Set.mem_union, Set.mem_prod,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases hh x with hx | hx <;> rw [hx] <;> constructor
    · rintro ⟨h1, h2 | h2⟩ <;> subst h2 <;> norm_num at h1 <;> norm_num
    · rintro (⟨-, h2⟩ | ⟨h2, -⟩) <;> norm_num at * <;> (try subst h2) <;> try norm_num
    · rintro ⟨h1, h2 | h2⟩ <;> subst h2 <;> norm_num at h1 <;> norm_num
    · rintro (⟨h2, -⟩ | ⟨-, h2⟩) <;> norm_num at * <;> (try subst h2) <;> try norm_num
  rw [hS, measure_union, hb H hHm, hη Hᶜ hHm.compl,
    ← lintegral_add_compl (μ := P.map Prod.fst)
      (fun x => ENNReal.ofReal (if h x = 1 then 1 - η x else η x)) hHm]
  · congr 1
    · exact setLIntegral_congr_fun hHm (fun x hx => by simp [hH] at hx; simp [hx])
    · exact setLIntegral_congr_fun hHm.compl (fun x hx => by simp [hH] at hx; simp [hx])
  · rw [Set.disjoint_prod]; left; exact disjoint_compl_right
  · exact hHm.compl.prod (measurableSet_singleton _)

end LatentRobustProp22

open LatentRobustProp22 in
theorem solution {d : ℕ} (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (hlabel : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    (η : (Fin d → ℝ) → ℝ) (hη_meas : Measurable η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hη : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      P (A ×ˢ {(1 : ℝ)}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂(P.map Prod.fst))
    (h : (Fin d → ℝ) → ℝ) (hh_meas : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    LatentRobust.standardRisk P (fun x => LatentRobust.sgn (η x - 1 / 2)) ≤
      LatentRobust.standardRisk P h := by
  have hs_meas : Measurable (fun x => LatentRobust.sgn (η x - 1 / 2)) := by
    unfold LatentRobust.sgn
    exact Measurable.ite (measurableSet_lt measurable_const (hη_meas.sub measurable_const))
      measurable_const measurable_const
  have hs : ∀ x, LatentRobust.sgn (η x - 1 / 2) = 1 ∨ LatentRobust.sgn (η x - 1 / 2) = -1 := by
    intro x; unfold LatentRobust.sgn; split_ifs <;> simp
  unfold LatentRobust.standardRisk
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [risk_eq P hlabel η hη_meas hη0 hη1 hη _ hs_meas hs,
    risk_eq P hlabel η hη_meas hη0 hη1 hη h hh_meas hh]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  unfold LatentRobust.sgn
  rcases hh x with hx | hx <;> simp only [hx] <;> split_ifs <;> norm_num at * <;> linarith
