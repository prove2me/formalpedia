-- Prove2me | solution 1 for TelehealthParity.Access.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T14:14:33.884462+00:00
-- url     : https://prove2.me/submissions/7389052f-b46b-4852-bede-93c674e4c0cb

import Mathlib
import Definitions.hex_0e.hex_89.Def_TelehealthParity_Access_Setting
import Definitions.hex_43.hex_c6.Def_TelehealthParity_Access_Equilibrium

open TelehealthParity.Access

theorem solution (p : Params) (hp : p.Standing) (q : ℝ) (hq : Admissible p q)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBOT p q θ ↔ θ ∈ Set.Ioo (thetaT p q) (thetaO p q) := by
  obtain ⟨hV, hcT, hcO, hτ, hh, hμ, hlam, hR, h2, h3⟩ := hp
  obtain ⟨hq0, hq1, hk0, hk1, hB, hcap, hLM⟩ := hq
  have ha : 0 < p.h / p.μ := div_pos hh hμ
  have hC : 0 < p.V - p.cO - p.τ := by linarith
  have hCne : p.V - p.cO - p.τ ≠ 0 := ne_of_gt hC
  have hBne : (1 - q) * p.V - p.cT ≠ 0 := ne_of_gt hB
  have hlamne : p.lam ≠ 0 := ne_of_gt hlam
  have hμne : p.μ ≠ 0 := ne_of_gt hμ
  have hhne : p.h ≠ 0 := ne_of_gt hh
  have hq1' : (1 + q) ≠ 0 := by linarith
  have hθT : thetaT p q = (p.h / ((1 - q) * p.V - p.cT)) / p.μ := by
    unfold thetaT; field_simp
  have hθO : thetaO p q = (p.μ - p.h / (p.V - p.cO - p.τ) + q * (p.h / ((1 - q) * p.V - p.cT)))
      / ((1 + q) * p.μ) := by
    unfold thetaO; field_simp; ring
  have hinv : ∀ L K : ℝ, 0 < L → 0 < K → p.h / L = K → L = p.h / K := by
    intro L K hL hK e
    rw [div_eq_iff hL.ne'] at e
    field_simp
    linarith
  have hdiv : ∀ K : ℝ, 0 < K → 0 < p.h / K := fun K hK => div_pos hh hK
  have hVsplit : p.V - p.cT - q * (p.cO + p.τ + (p.V - p.cO - p.τ)) = (1 - q) * p.V - p.cT := by ring
  constructor
  · rintro ⟨πB, πO, πT, hπB, hπO, hπT, _, _, _, hsum, hBb, hOo, hTt⟩
    obtain ⟨hAvO, huO0, hOT⟩ := hOo hπO
    obtain ⟨hAvT, huT0, hTO⟩ := hTt hπT
    have huO1 : utilO p q θ πO πT ≤ 0 := (hBb hπB).1 hAvO
    have huT1 : utilT p q θ πO πT ≤ 0 := (hBb hπB).2 hAvT
    have huO : utilO p q θ πO πT = 0 := le_antisymm huO1 huO0
    have huT : utilT p q θ πO πT = 0 := le_antisymm huT1 huT0
    have hLO : 0 < loadO p q θ πO πT := hAvO
    have hLT : 0 < loadT p θ πT := hAvT.1
    have hLOe : loadO p q θ πO πT = p.h / (p.V - p.cO - p.τ) := by
      apply hinv _ _ hLO hC
      unfold utilO at huO; linarith
    have hLTe : loadT p θ πT = p.h / ((1 - q) * p.V - p.cT) := by
      apply hinv _ _ hLT hB
      unfold utilT at huT
      have e1 : p.h / loadO p q θ πO πT = p.V - p.cO - p.τ := by
        rw [hLOe]; field_simp
      rw [e1] at huT
      linarith
    unfold loadT at hLTe
    unfold loadO at hLOe
    constructor
    · rw [hθT, div_lt_iff₀ hμ]
      have : 0 < πT * p.lam := mul_pos hπT hlam
      linarith
    · rw [hθO, lt_div_iff₀ (mul_pos (by linarith) hμ)]
      have h5 : 0 < πO * p.lam := mul_pos hπO hlam
      nlinarith [mul_pos hπT hlam]
  · rintro ⟨h1, h2'⟩
    rw [hθT, div_lt_iff₀ hμ] at h1
    rw [hθO, lt_div_iff₀ (mul_pos (by linarith) hμ)] at h2'
    obtain ⟨πT, hπTd⟩ : ∃ x : ℝ, x = (θ * p.μ - p.h / ((1 - q) * p.V - p.cT)) / p.lam := ⟨_, rfl⟩
    obtain ⟨πO, hπOd⟩ : ∃ x : ℝ, x = ((1 - θ) * p.μ - p.h / (p.V - p.cO - p.τ)
        - q * (θ * p.μ - p.h / ((1 - q) * p.V - p.cT))) / p.lam := ⟨_, rfl⟩
    have hπTl : πT * p.lam = θ * p.μ - p.h / ((1 - q) * p.V - p.cT) := by
      rw [hπTd]; field_simp
    have hπOl : πO * p.lam = (1 - θ) * p.μ - p.h / (p.V - p.cO - p.τ)
        - q * (θ * p.μ - p.h / ((1 - q) * p.V - p.cT)) := by
      rw [hπOd]; field_simp
    have hπTpos : 0 < πT := by
      have : 0 < πT * p.lam := by rw [hπTl]; linarith
      exact (mul_pos_iff_of_pos_right hlam).1 this
    have hπOpos : 0 < πO := by
      have e : (1 - θ) * p.μ - p.h / (p.V - p.cO - p.τ)
          - q * (θ * p.μ - p.h / ((1 - q) * p.V - p.cT)) =
          (p.μ - p.h / (p.V - p.cO - p.τ) + q * (p.h / ((1 - q) * p.V - p.cT)))
            - θ * ((1 + q) * p.μ) := by ring
      have : 0 < πO * p.lam := by rw [hπOl, e]; linarith
      exact (mul_pos_iff_of_pos_right hlam).1 this
    have hθT' : ¬ θ ≤ thetaT p q := by
      rw [hθT, not_le, div_lt_iff₀ hμ]; exact h1
    have hθO' : θ < thetaO p q := by
      rw [hθO, lt_div_iff₀ (mul_pos (by linarith) hμ)]; exact h2'
    have heq : eqProp p q θ = (πO, πT) := by
      unfold eqProp
      simp only [hθT', hθO', ↓reduceIte]
      rw [hπOd, hπTd]
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        ring
      · simp only
        field_simp
    have hacc : access p q θ = (πO + πT) * p.lam := by
      simp [access, heq]
    have hLM' := hLM θ hθ
    rw [hacc] at hLM'
    have hπBpos : 0 < 1 - (πO + πT) := by
      by_contra hc
      have hc' : 1 ≤ πO + πT := by linarith
      have := mul_le_mul_of_nonneg_right hc' hlam.le
      linarith
    have hLO : loadO p q θ πO πT = p.h / (p.V - p.cO - p.τ) := by
      unfold loadO
      have e : (πO + q * πT) * p.lam = πO * p.lam + q * (πT * p.lam) := by ring
      rw [e, hπOl, hπTl]; ring
    have hLT : loadT p θ πT = p.h / ((1 - q) * p.V - p.cT) := by
      unfold loadT; linarith
    have hAvO : AvailO p q θ πO πT := by unfold AvailO; rw [hLO]; exact hdiv _ hC
    have hAvT : AvailT p q θ πO πT := by
      refine ⟨?_, hAvO⟩
      rw [hLT]; exact hdiv _ hB
    have huO : utilO p q θ πO πT = 0 := by
      unfold utilO; rw [hLO]; field_simp; ring
    have huT : utilT p q θ πO πT = 0 := by
      unfold utilT
      rw [hLT, hLO]
      have e1 : p.h / (p.h / (p.V - p.cO - p.τ)) = p.V - p.cO - p.τ := by field_simp
      have e2 : p.h / (p.h / ((1 - q) * p.V - p.cT)) = (1 - q) * p.V - p.cT := by field_simp
      rw [e1, e2]; ring
    refine ⟨1 - (πO + πT), πO, πT, hπBpos, hπOpos, hπTpos, ?_⟩
    refine ⟨by linarith, hπOpos.le, hπTpos.le, by ring, ?_, ?_, ?_⟩
    · intro _
      exact ⟨fun _ => huO.le, fun _ => huT.le⟩
    · intro _
      exact ⟨hAvO, huO.ge, fun _ => by rw [huO, huT]⟩
    · intro _
      exact ⟨hAvT, huT.ge, fun _ => by rw [huO, huT]⟩
