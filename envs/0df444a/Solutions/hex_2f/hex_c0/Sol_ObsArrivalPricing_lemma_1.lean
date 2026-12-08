-- Prove2me | solution 1 for ObsArrivalPricing.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:05:30.394229+00:00
-- url     : https://prove2.me/submissions/e02876fa-c45b-409f-9cba-07f312ba1b9a

import Mathlib
import Definitions.hex_4f.hex_59.Def_ObsArrivalPricing_Model
import Theorems.hex_19.hex_59.Thm_ObsArrivalPricing_buyer_problem_solvable

open MeasureTheory Set Filter Topology
open scoped ENNReal

open ObsArrivalPricing

private lemma twice_diff_comp_add {f : ℝ → ℝ} {t c : ℝ}
    (hf : ∃ N ∈ 𝓝 (t + c), DifferentiableOn ℝ f N ∧ DifferentiableAt ℝ (deriv f) (t + c)) :
    ∃ N ∈ 𝓝 t, DifferentiableOn ℝ (fun x => f (x + c)) N ∧
      DifferentiableAt ℝ (deriv (fun x => f (x + c))) t := by
  obtain ⟨N₁, hN₁, hf_diff, hf_d2⟩ := hf
  have hpre : (fun x => x + c) ⁻¹' N₁ ∈ 𝓝 t :=
    (continuous_add_const c).continuousAt.preimage_mem_nhds hN₁
  obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hpre
  refine ⟨U, hU_open.mem_nhds htU, ?_, ?_⟩
  · intro x hx
    exact (hf_diff (x + c) (mem_preimage.mp (hU_sub hx))).comp x
      (differentiableWithinAt_id.add_const c) (fun y hy => mem_preimage.mp (hU_sub hy))
  · have hderiv : deriv (fun x => f (x + c)) = fun x => deriv f (x + c) := by
      ext x
      exact deriv_comp_add_const f c x
    rw [hderiv]
    exact hf_d2.comp t (differentiableAt_id.add_const c)

private lemma isAdmissible_shift {vbar T : ℝ} (hT : 0 ≤ T) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) : IsAdmissible vbar (fun t => p (t + T)) := by
  refine ⟨?_, fun t ht => hp.2.1 (t + T) (by linarith), ?_⟩
  · intro t ht y hy
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hlsc := hp.1 (t + T) (mem_Ici.mpr (by linarith)) y hy
    have htend : Tendsto (fun s : ℝ => s + T) (𝓝[Ici 0] t) (𝓝[Ici 0] (t + T)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_add_const T).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s hs => by
            simp only [mem_Ici] at hs ⊢; linarith⟩
    exact htend.eventually hlsc
  · let P : ℝ → Prop := fun x =>
      ∃ N ∈ 𝓝 x, DifferentiableOn ℝ p N ∧ DifferentiableAt ℝ (deriv p) x
    let E : Set ℝ := {x ∈ Ioi (0 : ℝ) | ¬ P x}
    have hE_null : volume E = 0 := by
      have h := hp.2.2
      rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at h
      refine measure_mono_null ?_ h
      intro x hx hPx
      exact hx.2 (hPx hx.1)
    have hpre_null : volume ((fun t : ℝ => t + T) ⁻¹' E) = 0 := by
      rw [measure_preimage_add_right]
      exact hE_null
    rw [ae_restrict_iff' measurableSet_Ioi]
    have hae : ∀ᵐ t ∂volume, t ∉ (fun t : ℝ => t + T) ⁻¹' E := by
      rw [ae_iff]
      simpa only [not_not, setOf_mem_eq] using hpre_null
    filter_upwards [hae] with t ht ht_pos
    have hP : P (t + T) := by
      by_contra hnot
      exact ht ⟨by simp only [mem_Ioi] at ht_pos ⊢; linarith, hnot⟩
    exact twice_diff_comp_add hP

private lemma measurableSet_of_upper {S : Set ℝ}
    (hup : ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S) : MeasurableSet S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · set a := sInf S
      have hsub1 : Ioi a ⊆ S := by
        intro y hy
        obtain ⟨x, hxS, hxy⟩ := exists_lt_of_csInf_lt hne hy
        exact hup x hxS y hxy.le
      have hsub2 : S ⊆ Ici a := fun x hx => csInf_le hbdd hx
      by_cases ha : a ∈ S
      · have hEq : S = Ici a := subset_antisymm hsub2 (fun y hy => by
          rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
          · exact ha
          · exact hsub1 hlt)
        rw [hEq]
        exact measurableSet_Ici
      · have hEq : S = Ioi a := subset_antisymm
          (fun y hy => mem_Ioi.mpr (lt_of_le_of_ne (mem_Ici.mp (hsub2 hy)) (fun h => ha (h ▸ hy)))) hsub1
        rw [hEq]
        exact measurableSet_Ioi
    · have hEq : S = univ := by
        ext y
        simp only [mem_univ, iff_true]
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨x, hxS, hxy⟩ := hbdd y
        exact hup x hxS y hxy.le
      rw [hEq]
      exact MeasurableSet.univ
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact MeasurableSet.empty

theorem solution (I : ProblemInstance) (hδ : 0 < I.δ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {p : ℝ → ℝ} (hp : IsAdmissible I.vbar p) :
    Rev0 I.F I.δ I.μ p ≤
      RevUpTo I.F I.δ I.μ p (Real.log (1 / c) / I.δ) +
        ENNReal.ofReal c * R0 I.vbar I.F I.δ I.μ := by
  have hμ : 0 < I.μ := lt_of_lt_of_le hδ I.δ_lt_μ.le
  set T : ℝ := Real.log (1 / c) / I.δ
  have hlog_pos : 0 < Real.log (1 / c) := Real.log_pos (one_lt_one_div hc.1 hc.2)
  have hT_pos : 0 < T := div_pos hlog_pos hδ
  have hexp_T : Real.exp (-I.δ * T) = c := by
    have hmul : -I.δ * T = Real.log c := by
      have h1 : I.δ * T = Real.log (1 / c) := mul_div_cancel₀ _ hδ.ne'
      have h2 : Real.log (1 / c) = -Real.log c := by rw [one_div, Real.log_inv]
      linarith
    rw [hmul, Real.exp_log hc.1]
  let q : ℝ → ℝ := fun t => p (t + T)
  have hq : IsAdmissible I.vbar q := isAdmissible_shift hT_pos.le hp
  set S : Set ℝ := {v : ℝ | ∃ t ≤ T, IsPurchase I.μ p 0 v t}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_of_upper ?_
    rintro v₁ ⟨t₁, ht₁T, ht₁⟩ v₂ hvle
    rcases eq_or_lt_of_le hvle with rfl | hvlt
    · exact ⟨t₁, ht₁T, ht₁⟩
    · have hU_pos : 0 ≤ U I.μ p v₂ t₁ := by
        have hdiff : U I.μ p v₂ t₁ - U I.μ p v₁ t₁ = Real.exp (-I.μ * t₁) * (v₂ - v₁) := by
          simp only [U]; ring
        have hpos : 0 < Real.exp (-I.μ * t₁) * (v₂ - v₁) :=
          mul_pos (Real.exp_pos _) (sub_pos.mpr hvlt)
        linarith [ht₁.2.1]
      obtain ⟨t₂, ht₂⟩ :=
        (buyer_problem_solvable hμ hp (le_refl 0) v₂).1.mpr ⟨t₁, ht₁.1, hU_pos⟩
      have ht₂_le : t₂ ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have h1 : U I.μ p v₂ t₁ < U I.μ p v₂ t₂ := ht₂.2.2.2 t₁ ht₁.1 hlt
        have h2 : U I.μ p v₁ t₂ ≤ U I.μ p v₁ t₁ := ht₁.2.2.1 t₂ ht₂.1
        have h3 : U I.μ p v₂ t₁ - U I.μ p v₁ t₁ < U I.μ p v₂ t₂ - U I.μ p v₁ t₂ := by linarith
        have h4 : Real.exp (-I.μ * t₁) * (v₂ - v₁) < Real.exp (-I.μ * t₂) * (v₂ - v₁) := by
          have e1 : U I.μ p v₂ t₁ - U I.μ p v₁ t₁ = Real.exp (-I.μ * t₁) * (v₂ - v₁) := by
            simp only [U]; ring
          have e2 : U I.μ p v₂ t₂ - U I.μ p v₁ t₂ = Real.exp (-I.μ * t₂) * (v₂ - v₁) := by
            simp only [U]; ring
          linarith
        have h5 : Real.exp (-I.μ * t₁) < Real.exp (-I.μ * t₂) :=
          lt_of_mul_lt_mul_right h4 (sub_pos.mpr hvlt).le
        have h6 : -I.μ * t₁ < -I.μ * t₂ := Real.exp_lt_exp.mp h5
        nlinarith
      exact ⟨t₂, le_trans ht₂_le ht₁T, ht₂⟩
  have hsplit : Rev0 I.F I.δ I.μ p =
      (∫⁻ v in S, ENNReal.ofReal (rev I.δ I.μ p 0 v) ∂I.F) +
        ∫⁻ v in Sᶜ, ENNReal.ofReal (rev I.δ I.μ p 0 v) ∂I.F := by
    unfold Rev0
    rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl hS_meas]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∫⁻ v in S, ENNReal.ofReal (rev I.δ I.μ p 0 v) ∂I.F
        = ∫⁻ v in S, ENNReal.ofReal (revUpTo I.δ I.μ p T v) ∂I.F := by
          refine setLIntegral_congr_fun hS_meas ?_
          rintro v ⟨t, htT, ht⟩
          have hpt : purchaseTime I.μ p 0 v = some t :=
            (buyer_problem_solvable hμ hp (le_refl 0) v).2 t |>.mpr ht
          simp [rev, revUpTo, hpt, htT]
      _ ≤ ∫⁻ v, ENNReal.ofReal (revUpTo I.δ I.μ p T v) ∂I.F :=
          setLIntegral_le_lintegral S _
      _ = RevUpTo I.F I.δ I.μ p T := rfl
  · have hbound_Sc : ∀ v ∈ Sᶜ,
        ENNReal.ofReal (rev I.δ I.μ p 0 v) ≤
          ENNReal.ofReal c * ENNReal.ofReal (rev I.δ I.μ q 0 v) := by
      intro v hv
      cases hpt : purchaseTime I.μ p 0 v with
      | none =>
        simp [rev, hpt]
      | some t =>
        have ht : IsPurchase I.μ p 0 v t :=
          (buyer_problem_solvable hμ hp (le_refl 0) v).2 t |>.mp hpt
        have hTt : T < t := by
          by_contra hle
          push Not at hle
          exact hv ⟨t, hle, ht⟩
        have hU_q : ∀ s, U I.μ q v s = Real.exp (I.μ * T) * U I.μ p v (s + T) := by
          intro s
          simp only [U, q]
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        have ht_q : IsPurchase I.μ q 0 v (t - T) := by
          refine ⟨by linarith, ?_, ?_, ?_⟩
          · rw [hU_q, sub_add_cancel]
            exact mul_nonneg (Real.exp_pos _).le ht.2.1
          · intro s hs
            rw [hU_q, hU_q, sub_add_cancel]
            exact mul_le_mul_of_nonneg_left (ht.2.2.1 (s + T) (by linarith)) (Real.exp_pos _).le
          · intro s hs hlt
            rw [hU_q, hU_q, sub_add_cancel]
            exact mul_lt_mul_of_pos_left (ht.2.2.2 (s + T) (by linarith) (by linarith))
              (Real.exp_pos _)
        have hpt_q : purchaseTime I.μ q 0 v = some (t - T) :=
          (buyer_problem_solvable hμ hq (le_refl 0) v).2 (t - T) |>.mpr ht_q
        have hrev_eq : rev I.δ I.μ p 0 v = c * rev I.δ I.μ q 0 v := by
          simp only [rev, hpt, hpt_q, q, sub_add_cancel]
          rw [← hexp_T, ← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [hrev_eq, ENNReal.ofReal_mul hc.1.le]
    calc ∫⁻ v in Sᶜ, ENNReal.ofReal (rev I.δ I.μ p 0 v) ∂I.F
        ≤ ∫⁻ v in Sᶜ, ENNReal.ofReal c * ENNReal.ofReal (rev I.δ I.μ q 0 v) ∂I.F :=
          setLIntegral_mono' hS_meas.compl hbound_Sc
      _ ≤ ∫⁻ v, ENNReal.ofReal c * ENNReal.ofReal (rev I.δ I.μ q 0 v) ∂I.F :=
          setLIntegral_le_lintegral Sᶜ _
      _ = ENNReal.ofReal c * Rev0 I.F I.δ I.μ q :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * R0 I.vbar I.F I.δ I.μ := by
          gcongr
          exact le_iSup₂ (f := fun (r : ℝ → ℝ) (_ : IsAdmissible I.vbar r) => Rev0 I.F I.δ I.μ r)
            q hq
