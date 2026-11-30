-- Prove2me | solution 1 for DataDrivenRO.Guarantee.Supplement.theorem_13_c_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:07.547029+00:00
-- url     : https://prove2.me/submissions/61087446-d652-4e86-ba02-6c6c6490d1eb

import Mathlib
import Definitions.hex_1d.hex_ec.Def_DataDrivenRO_Discrete_Setting

open DataDrivenRO

/-- Positive-radius counterexamples to the function-convexity reading of Theorem 13(c).
Each confidence region has largest second probability 3/4. Both support functions are
min(1,3/(4ε)), which violates the convexity inequality at 5/8, 3/4, 7/8. -/
theorem solution :
    let a : Fin 2 → (Fin 1 → ℝ) := fun j _ => if j = 0 then 0 else 1
    let phat : Fin 2 → ℝ := fun _ => 1 / 2
    let rhoG : ℝ := Real.log (4 / 3) / 2
    let Uchi : ℝ → Set (Fin 1 → ℝ) := DataDrivenRO.Discrete.Uchi2 a phat (1 / 6)
    let Ug : ℝ → Set (Fin 1 → ℝ) := DataDrivenRO.Discrete.UG a phat rhoG
    phat ∈ stdSimplex ℝ (Fin 2) ∧ 0 < rhoG ∧
    (∀ U : ℝ → Set (Fin 1 → ℝ), U = Uchi ∨ U = Ug →
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (U ε).Nonempty ∧ IsCompact (U ε) ∧ Convex ℝ (U ε) ∧
        RobustMDP.Shared.supportFunction (U ε) (fun _ => 1) = min 1 (3 / (4 * ε))) ∧
      RobustMDP.Shared.supportFunction (U (3 / 4)) (fun _ => 1) >
        (1 / 2 : ℝ) * RobustMDP.Shared.supportFunction (U (5 / 8)) (fun _ => 1) +
        (1 / 2 : ℝ) * RobustMDP.Shared.supportFunction (U (7 / 8)) (fun _ => 1) ∧
      ¬ ConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
        (fun ε => RobustMDP.Shared.supportFunction (U ε) (fun _ => 1))) := by
          intro a phat rhoG Uchi Ug
          have hsum : ∀ q : Fin 2 → ℝ, (∑ j, q j • a j) = fun _ => q 1 := by
            intro q; funext k; simp [Fin.sum_univ_two, a]
          have hbounds : ∀ x : ℝ, 4 * x ^ 2 - 4 * x + 3 / 4 ≤ 0 ↔ (1/4 ≤ x ∧ x ≤ 3/4) := by
            intro x
            constructor
            · intro h
              constructor
              · by_contra hc
                replace hc := lt_of_not_ge hc
                nlinarith [mul_pos (by linarith : (0:ℝ) < 1/4 - x) (by linarith : (0:ℝ) < 3/4 - x)]
              · by_contra hc
                replace hc := lt_of_not_ge hc
                nlinarith [mul_pos (by linarith : (0:ℝ) < x - 1/4) (by linarith : (0:ℝ) < x - 3/4)]
            · rintro ⟨h1, h2⟩
              nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1/4) (by linarith : (0:ℝ) ≤ 3/4 - x)]
          have hchi : ∀ p : Fin 2 → ℝ, p ∈ DataDrivenRO.Discrete.chi2Region phat (1/6) ↔
              (p 0 + p 1 = 1 ∧ 1/4 ≤ p 1 ∧ p 1 ≤ 3/4) := by
            intro p
            simp only [DataDrivenRO.Discrete.chi2Region, Set.mem_ofPred_eq, stdSimplex, Fin.sum_univ_two,
              Fin.forall_fin_two, phat]
            constructor
            · rintro ⟨⟨⟨h0, h1⟩, hs⟩, ⟨hz0, hz1⟩, hρ⟩
              have p0 : 0 < p 0 := lt_of_le_of_ne h0 (fun h => by norm_num at hz0; exact hz0 h.symm)
              have p1 : 0 < p 1 := lt_of_le_of_ne h1 (fun h => by norm_num at hz1; exact hz1 h.symm)
              have hp0 : p 0 = 1 - p 1 := by linarith
              rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)] at hρ
              rw [hp0] at hρ p0
              refine ⟨hs, ?_⟩
              have hpoly : 4 * p 1 ^ 2 - 4 * p 1 + 3 / 4 ≤ 0 := by nlinarith
              exact (hbounds (p 1)).1 hpoly
            · rintro ⟨hs, hl, hu⟩
              have hp0 : p 0 = 1 - p 1 := by linarith
              refine ⟨⟨⟨by linarith, by linarith⟩, hs⟩, ⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
              have hpoly := (hbounds (p 1)).2 ⟨hl, hu⟩
              rw [div_add_div _ _ (by nlinarith) (by nlinarith), div_le_iff₀ (by nlinarith), hp0]
              nlinarith
          have hlog : ∀ p0 p1 : ℝ, 0 < p0 → 0 < p1 →
              (1/2 * Real.log ((1/2)/p0) + 1/2 * Real.log ((1/2)/p1) ≤ Real.log (4/3) / 2 ↔
                3 ≤ 16 * p0 * p1) := by
            intro p0 p1 h0 h1
            rw [show 1/2 * Real.log ((1/2)/p0) + 1/2 * Real.log ((1/2)/p1)
                = 1/2 * Real.log ((1/2)/p0 * ((1/2)/p1)) by
              rw [Real.log_mul (by positivity) (by positivity)]; ring]
            rw [show (1/2:ℝ)/p0 * ((1/2)/p1) = 1 / (4 * (p0 * p1)) by field_simp; ring]
            have hpos : 0 < 4 * (p0 * p1) := by positivity
            constructor
            · intro h
              have h' : Real.log (1 / (4 * (p0 * p1))) ≤ Real.log (4/3) := by linarith
              rw [Real.log_le_log_iff (by positivity) (by norm_num), div_le_iff₀ hpos] at h'
              nlinarith
            · intro h
              have h' : Real.log (1 / (4 * (p0 * p1))) ≤ Real.log (4/3) := by
                rw [Real.log_le_log_iff (by positivity) (by norm_num), div_le_iff₀ hpos]
                nlinarith
              linarith
          have hG : ∀ p : Fin 2 → ℝ, p ∈ DataDrivenRO.Discrete.gRegion phat rhoG ↔
              (p 0 + p 1 = 1 ∧ 1/4 ≤ p 1 ∧ p 1 ≤ 3/4) := by
            intro p
            simp only [DataDrivenRO.Discrete.gRegion, RobustMDP.EntropyInner.klDiv, Set.mem_ofPred_eq,
              stdSimplex, Fin.sum_univ_two, Fin.forall_fin_two, phat, rhoG]
            constructor
            · rintro ⟨⟨⟨h0, h1⟩, hs⟩, ⟨hz0, hz1⟩, hρ⟩
              have p0 : 0 < p 0 := hz0 (by norm_num)
              have p1 : 0 < p 1 := hz1 (by norm_num)
              have hp0 : p 0 = 1 - p 1 := by linarith
              have h3 := (hlog (p 0) (p 1) p0 p1).1 hρ
              rw [hp0] at h3
              refine ⟨hs, (hbounds (p 1)).1 (by nlinarith)⟩
            · rintro ⟨hs, hl, hu⟩
              have hp0 : p 0 = 1 - p 1 := by linarith
              have p0 : 0 < p 0 := by linarith
              have p1 : 0 < p 1 := by linarith
              refine ⟨⟨⟨by linarith, by linarith⟩, hs⟩, ⟨fun _ => p0, fun _ => p1⟩, ?_⟩
              have hpoly := (hbounds (p 1)).2 ⟨hl, hu⟩
              rw [hlog (p 0) (p 1) p0 p1, hp0]
              nlinarith
          let e : ℝ → (Fin 1 → ℝ) := fun s _ => s
          have key : ∀ R : Set (Fin 2 → ℝ), (∀ p, p ∈ R ↔ (p 0 + p 1 = 1 ∧ 1/4 ≤ p 1 ∧ p 1 ≤ 3/4)) →
              ∀ ε ∈ Set.Ioo (0:ℝ) 1,
              {u : Fin 1 → ℝ | ∃ q ∈ stdSimplex ℝ (Fin 2), ∃ p ∈ R,
                (∀ j, q j ≤ p j / ε) ∧ u = ∑ j, q j • a j} =
                e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε))) := by
            intro R hR ε ⟨hε0, hε1⟩
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, hsum, stdSimplex,
              Fin.sum_univ_two, Fin.forall_fin_two, max_le_iff, le_min_iff]
            have h4 : 0 < 4 * ε := by linarith
            constructor
            · rintro ⟨q, ⟨⟨hq0, hq1⟩, hqs⟩, p, hp, ⟨hl0, hl1⟩, rfl⟩
              obtain ⟨hs, hpl, hpu⟩ := (hR p).1 hp
              rw [le_div_iff₀ hε0] at hl0 hl1
              refine ⟨q 1, ⟨⟨hq1, ?_⟩, by linarith, ?_⟩, rfl⟩
              · rw [sub_le_comm, le_div_iff₀ h4]; nlinarith
              · rw [le_div_iff₀ h4]; nlinarith
            · rintro ⟨s, ⟨⟨hs0, hslo⟩, hs1, hshi⟩, rfl⟩
              rw [sub_le_comm, le_div_iff₀ h4] at hslo
              rw [le_div_iff₀ h4] at hshi
              set t := max (1/4 : ℝ) (min s (3/4)) with ht
              have htl : 1/4 ≤ t := le_max_left _ _
              have htu : t ≤ 3/4 := max_le (by norm_num) (min_le_right _ _)
              have hcase : t = s ∨ (t = 1/4 ∧ s ≤ 1/4) ∨ (t = 3/4 ∧ 3/4 ≤ s) := by
                rcases le_total s (1/4) with h | h
                · right; left; refine ⟨?_, h⟩
                  rw [ht, min_eq_left (by linarith), max_eq_left h]
                · rcases le_total s (3/4) with h' | h'
                  · left; rw [ht, min_eq_left h', max_eq_right h]
                  · right; right; refine ⟨?_, h'⟩
                    rw [ht, min_eq_right h', max_eq_right (by norm_num)]
              refine ⟨![1 - s, s], ⟨⟨by simp; linarith, by simpa using hs0⟩, by simp⟩, ![1 - t, t],
                (hR _).2 ⟨by simp, by simpa using htl, by simpa using htu⟩, ⟨?_, ?_⟩, ?_⟩
              · simp only [Matrix.cons_val_zero]
                rw [le_div_iff₀ hε0]
                rcases hcase with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
              · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
                rw [le_div_iff₀ hε0]
                rcases hcase with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
              · simp [e]
          have hU : ∀ U : ℝ → Set (Fin 1 → ℝ), U = Uchi ∨ U = Ug → ∀ ε ∈ Set.Ioo (0:ℝ) 1,
              U ε = e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε))) := by
            rintro U (rfl | rfl) ε hε
            · exact key _ hchi ε hε
            · exact key _ hG ε hε
          have hprops : ∀ ε ∈ Set.Ioo (0:ℝ) 1,
              (e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε)))).Nonempty ∧
              IsCompact (e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε)))) ∧
              Convex ℝ (e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε)))) ∧
              RobustMDP.Shared.supportFunction
                (e '' Set.Icc (max 0 (1 - 3 / (4 * ε))) (min 1 (3 / (4 * ε)))) (fun _ => 1)
                = min 1 (3 / (4 * ε)) := by
            intro ε ⟨h0, h1⟩
            have h34 : 3/4 < 3/(4*ε) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
            have hle : max 0 (1 - 3/(4*ε)) ≤ min 1 (3/(4*ε)) :=
              max_le (le_min (by norm_num) (by positivity)) (le_min (by linarith) (by linarith))
            refine ⟨(Set.nonempty_Icc.mpr hle).image e,
              isCompact_Icc.image (continuous_pi fun _ => continuous_id),
              (convex_Icc _ _).is_linear_image ⟨fun x y => rfl, fun c x => rfl⟩, ?_⟩
            unfold RobustMDP.Shared.supportFunction
            rw [Set.image_image]
            simp only [Fin.sum_univ_one, mul_one, e]
            rw [Set.image_id']
            exact csSup_Icc hle
          refine ⟨?_, ?_, ?_⟩
          · simp only [stdSimplex, Set.mem_ofPred_eq, Fin.sum_univ_two, phat]
            norm_num
          · have := Real.log_pos (show (1:ℝ) < 4/3 by norm_num)
            exact div_pos this two_pos
          · intro U hU'
            have hA : ∀ ε ∈ Set.Ioo (0:ℝ) 1,
                (U ε).Nonempty ∧ IsCompact (U ε) ∧ Convex ℝ (U ε) ∧
                RobustMDP.Shared.supportFunction (U ε) (fun _ => 1) = min 1 (3 / (4 * ε)) := by
              intro ε hε
              rw [hU U hU' ε hε]
              exact hprops ε hε
            have h34 : RobustMDP.Shared.supportFunction (U (3/4)) (fun _ => 1) = 1 := by
              rw [(hA (3/4) ⟨by norm_num, by norm_num⟩).2.2.2]; norm_num
            have h58 : RobustMDP.Shared.supportFunction (U (5/8)) (fun _ => 1) = 1 := by
              rw [(hA (5/8) ⟨by norm_num, by norm_num⟩).2.2.2]; norm_num
            have h78 : RobustMDP.Shared.supportFunction (U (7/8)) (fun _ => 1) = 6/7 := by
              rw [(hA (7/8) ⟨by norm_num, by norm_num⟩).2.2.2]; norm_num
            refine ⟨hA, ?_, ?_⟩
            · rw [h34, h58, h78]; norm_num
            · intro hc
              have := hc.2 (show (5/8:ℝ) ∈ Set.Ioo 0 1 by norm_num)
                (show (7/8:ℝ) ∈ Set.Ioo 0 1 by norm_num)
                (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
              simp only [smul_eq_mul] at this
              rw [show (1/2:ℝ) * (5/8) + 1/2 * (7/8) = 3/4 by norm_num, h34, h58, h78] at this
              norm_num at this
