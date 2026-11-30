-- Prove2me | solution 1 for HLambdaG.Main.Supplement.theorem_1_d_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:41.236221+00:00
-- url     : https://prove2.me/submissions/fcce1ecc-6178-4661-84a2-9dc200796f35

import Mathlib
import Definitions.hex_57.hex_24.Def_HLambdaG_Main_Setting

open scoped NNReal

open HLambdaG
open HLambdaG.Main

open Filter Topology

/-- Theorem 1(d), p. 639, corrected: under the conditions of the (corrected) part (b),
i.e. `s⁻¹T₂(s) → λ⁻¹` and (15), if `H(t)` or `G(s)` has a finite limit then
`lim inf H(t) ≥ lim sup λG(s)`. -/
theorem solution
    (C : CumulativeInput) (τ₂ : TimeChange) (lam : ℝ) (hlam : 0 < lam)
    (hT₂ : Tendsto (fun s : ℝ≥0 => (τ₂.T s : ℝ) / (s : ℝ)) atTop (𝓝 lam⁻¹))
    (h15 : Cond15 C τ₂)
    (hlim : (∃ h : ℝ, Tendsto (H C) atTop (𝓝 h)) ∨ (∃ g : ℝ, Tendsto (G C) atTop (𝓝 g))) :
    limsupE (fun s => lam * G C s) ≤ liminfE (H C) := by
      set ε : ℝ≥0 → ℝ := fun s => ((s : ℝ))⁻¹ * (FsInf C s - C.F s (τ₂.T s)) with hε
      have hε0 : Tendsto ε atTop (𝓝 0) := h15
      have hA : ∀ s t, C.F s t ≤ FInfT C t := fun s t => le_ciSup (C.bdd_s t) s
      have hB : ∀ s, G C s = ε s + ((s:ℝ))⁻¹ * C.F s (τ₂.T s) := by
        intro s; simp only [hε, G]; ring
      rcases hlim with ⟨h, hH⟩ | ⟨g, hG⟩
      · set u : ℝ≥0 → ℝ := fun s => lam * ε s + lam * ((τ₂.T s : ℝ) / (s:ℝ)) * H C (τ₂.T s) with hu
        have hu_t : Tendsto u atTop (𝓝 h) := by
          have h1 := (hε0.const_mul lam).add ((hT₂.const_mul lam).mul (hH.comp τ₂.tendsto))
          have h2 : lam * 0 + lam * lam⁻¹ * h = h := by rw [mul_inv_cancel₀ hlam.ne']; ring
          rw [h2] at h1
          exact h1
        have hev : ∀ᶠ s in atTop, ((lam * G C s : ℝ) : EReal) ≤ ((u s : ℝ) : EReal) := by
          have hT1 : ∀ᶠ s in atTop, (1:ℝ≥0) ≤ τ₂.T s := τ₂.tendsto.eventually_ge_atTop 1
          filter_upwards [hT1] with s hs
          rw [EReal.coe_le_coe_iff]
          have hTpos : (0:ℝ) < τ₂.T s := by
            have : (1:ℝ) ≤ τ₂.T s := by exact_mod_cast hs
            linarith
          rw [hB s]
          simp only [hu, H]
          have e : (τ₂.T s : ℝ) / (s:ℝ) * (((τ₂.T s : ℝ))⁻¹ * FInfT C (τ₂.T s))
              = ((s:ℝ))⁻¹ * FInfT C (τ₂.T s) := by
            field_simp
          have hsinv : 0 ≤ ((s:ℝ))⁻¹ := inv_nonneg.mpr s.2
          have h3 := mul_le_mul_of_nonneg_left (hA s (τ₂.T s)) hsinv
          have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
          rw [mul_assoc lam ((τ₂.T s : ℝ) / (s:ℝ)), e]
          linarith
        have hL : limsupE (fun s => lam * G C s) ≤ ((h:ℝ):EReal) := by
          unfold limsupE
          calc limsup (fun x => ((lam * G C x : ℝ) : EReal)) atTop
              ≤ limsup (fun x => ((u x:ℝ):EReal)) atTop := limsup_le_limsup hev
            _ = h := ((continuous_coe_real_ereal.tendsto h).comp hu_t).limsup_eq
        have hR : liminfE (H C) = ((h:ℝ):EReal) :=
          ((continuous_coe_real_ereal.tendsto h).comp hH).liminf_eq
        rw [hR]; exact hL
      · have hLG : limsupE (fun s => lam * G C s) = ((lam * g : ℝ) : EReal) :=
          ((continuous_coe_real_ereal.tendsto _).comp (hG.const_mul lam)).limsup_eq
        rw [hLG]
        have key : ∀ δ : ℝ, 0 < δ → δ < 1 → ((lam * (1 - δ) * g : ℝ) : EReal) ≤ liminfE (H C) := by
          intro δ hδ0 hδ1
          set c : ℝ := lam * (1 - δ) with hc
          have hcpos : 0 < c := mul_pos hlam (by linarith)
          have hclt : c < lam := by nlinarith
          set σ : ℝ≥0 → ℝ≥0 := fun t => c.toNNReal * t with hσ
          have hσc : ∀ t, ((σ t : ℝ≥0) : ℝ) = c * t := by
            intro t; simp [hσ, Real.coe_toNNReal _ hcpos.le]
          have hσt : Tendsto σ atTop atTop := by
            apply Filter.Tendsto.const_mul_atTop (by simpa using hcpos) tendsto_id
          set v : ℝ≥0 → ℝ := fun t => c * (G C (σ t) - ε (σ t)) with hv
          have hv_t : Tendsto v atTop (𝓝 (c * g)) := by
            have := ((hG.comp hσt).sub (hε0.comp hσt)).const_mul c
            simpa using this
          have hev : ∀ᶠ t in atTop, ((v t : ℝ) : EReal) ≤ ((H C t : ℝ) : EReal) := by
            have hr := hT₂.comp hσt
            have hlt : lam⁻¹ < c⁻¹ := inv_strictAnti₀ hcpos hclt
            have h1 := hr.eventually (gt_mem_nhds hlt)
            have h2 : ∀ᶠ t in atTop, (1:ℝ≥0) ≤ t := eventually_ge_atTop 1
            filter_upwards [h1, h2] with t ht1 ht2
            rw [EReal.coe_le_coe_iff]
            have htpos : (0:ℝ) < t := by
              have : (1:ℝ) ≤ t := by exact_mod_cast ht2
              linarith
            simp only [Function.comp] at ht1
            rw [hσc t] at ht1
            have hct : 0 < c * (t:ℝ) := mul_pos hcpos htpos
            have hTle : (τ₂.T (σ t) : ℝ) ≤ t := by
              rw [div_lt_iff₀ hct] at ht1
              have : c⁻¹ * (c * t) = (t:ℝ) := by field_simp
              linarith
            have hTle' : τ₂.T (σ t) ≤ t := by exact_mod_cast hTle
            have hF1 : C.F (σ t) (τ₂.T (σ t)) ≤ C.F (σ t) t := C.mono_t _ hTle'
            have hF2 := hA (σ t) t
            have hBs := hB (σ t)
            rw [hσc t] at hBs
            simp only [hv, H]
            have hGe : G C (σ t) - ε (σ t) = (c * t)⁻¹ * C.F (σ t) (τ₂.T (σ t)) := by linarith
            rw [hGe]
            have : c * ((c * (t:ℝ))⁻¹ * C.F (σ t) (τ₂.T (σ t))) = (t:ℝ)⁻¹ * C.F (σ t) (τ₂.T (σ t)) := by
              field_simp
            rw [this]
            have hti : 0 ≤ (t:ℝ)⁻¹ := inv_nonneg.mpr t.2
            exact mul_le_mul_of_nonneg_left (hF1.trans hF2) hti
          have := liminf_le_liminf hev
          unfold liminfE
          calc ((lam * (1 - δ) * g : ℝ) : EReal) = liminf (fun t => ((v t : ℝ) : EReal)) atTop :=
                (((continuous_coe_real_ereal.tendsto _).comp hv_t).liminf_eq).symm
            _ ≤ _ := this
        have hf : Tendsto (fun δ : ℝ => ((lam * (1 - δ) * g : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((lam * g : ℝ) : EReal)) := by
          have hc : Continuous (fun δ : ℝ => lam * (1 - δ) * g) := by fun_prop
          have := ((continuous_coe_real_ereal.tendsto _).comp (hc.tendsto 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simp only [sub_zero, mul_one] at this
          exact this
        apply le_of_tendsto hf
        have : Set.Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
        filter_upwards [this] with δ hδ
        exact key δ hδ.1 hδ.2
