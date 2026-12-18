-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_unif_abs_cont
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:36.019799+00:00
-- url     : https://prove2.me/submissions/0e4aab2b-1bd9-43ba-a6a1-db49bf8c4944

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_26.hex_74.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont_y

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace UACAux
open NatInvMeasMWU

noncomputable def σ (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)

theorem σ_pos (a y : ℝ) : 0 < σ a y := by unfold σ; positivity

theorem σ_lt_one (a y : ℝ) : σ a y < 1 := by
  unfold σ
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem σ_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (σ a) := by
  intro y y' h
  unfold σ
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-a * y') < Real.exp (-a * y) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem hasDerivAt_σ (a y : ℝ) : HasDerivAt (σ a) (a * σ a y * (1 - σ a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [σ]
  · simp only [σ]
    field_simp
    ring

theorem σ_cont (a : ℝ) : Continuous (σ a) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_σ a y).continuousAt

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) := by
  unfold Fconj
  have : Continuous fun y : ℝ => Real.exp (-a * y) + 1 := by fun_prop
  exact (continuous_id.add continuous_const).sub
    (continuous_const.div this fun y => by positivity)

theorem conj (a b y : ℝ) : fMW a b (σ a y) = σ a (Fconj a b y) := by
  unfold fMW
  set E := Real.exp (-a * y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hx : σ a y = 1 / (E + 1) := rfl
  have key : Real.exp (-a * Fconj a b y) = E * Real.exp (a * (σ a y - b)) := by
    rw [hE, ← Real.exp_add]
    congr 1
    simp only [Fconj, σ]
    ring
  rw [show σ a (Fconj a b y) = 1 / (Real.exp (-a * Fconj a b y) + 1) from rfl, key, hx]
  set G := Real.exp (a * (1 / (E + 1) - b))
  have hG : 0 < G := Real.exp_pos _
  have h1 : (1 + E * G) ≠ 0 := by positivity
  field_simp
  rw [show (1 + (E + 1 - 1) * G) = E * G + 1 by ring, div_self (by positivity)]

theorem coe_iter (a b : ℝ) (x : unitInterval) (k : ℕ) :
    (((fMWI a b)^[k] x : unitInterval) : ℝ) = (fMW a b)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem iter_conj (a b : ℝ) (n : ℕ) (y : ℝ) :
    (fMW a b)^[n] (σ a y) = σ a ((Fconj a b)^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conj]

theorem vol_image (a : ℝ) (ha : 0 < a) (A : Set ℝ) (hA : MeasurableSet A) :
    volume (σ a '' A) = ∫⁻ x in A, ENNReal.ofReal (|a * σ a x * (1 - σ a x)|) := by
  have := lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun x _ => (hasDerivAt_σ a x).hasDerivWithinAt) (σ_strictMono ha).injective.injOn
    (fun _ => (1 : ℝ≥0∞))
  simpa using this

end UACAux

open UACAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ X : Set unitInterval, volume X ≠ 0 ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set unitInterval, MeasurableSet S →
        volume S < η → ∀ n : ℕ, volume (X ∩ (fMWI a b)^[n] ⁻¹' S) ≤ ε := by
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  set p0 := Fconj a b (yr a) with hp0
  set p5 := Fconj a b (yl a) with hp5
  set K := Icc p0 p5 with hKdef
  have hp05 : p0 < p5 := by linarith
  have ha0 : 0 < a := by linarith
  have hKm : MeasurableSet K := measurableSet_Icc
  -- derivative bounds for σ
  set m : ℝ := a * σ a p0 * (1 - σ a p5) with hmdef
  have hm : 0 < m := mul_pos (mul_pos ha0 (σ_pos a p0)) (by linarith [σ_lt_one a p5])
  have hlo : ∀ y ∈ K, m ≤ |a * σ a y * (1 - σ a y)| := by
    intro y hy
    have h1 : σ a p0 ≤ σ a y := (σ_strictMono ha0).monotone hy.1
    have h2 : σ a y ≤ σ a p5 := (σ_strictMono ha0).monotone hy.2
    have h3 := σ_lt_one a p5
    have h4 := σ_pos a p0
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha0.le (σ_pos a y).le)
      (by linarith [σ_lt_one a y]))]
    rw [hmdef, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha0.le
    exact mul_le_mul h1 (by linarith) (by linarith) (σ_pos a y).le
  have hhi : ∀ y, |a * σ a y * (1 - σ a y)| ≤ a / 4 := by
    intro y
    have h0 := σ_pos a y
    have h1 := σ_lt_one a y
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha0.le h0.le) (by linarith))]
    nlinarith [sq_nonneg (σ a y - 1 / 2)]
  have hmeasd : Measurable fun x => ENNReal.ofReal (|a * σ a x * (1 - σ a x)|) :=
    (ENNReal.continuous_ofReal.comp (by have := σ_cont a; fun_prop)).measurable
  have upper : ∀ A : Set ℝ, MeasurableSet A →
      volume (σ a '' A) ≤ ENNReal.ofReal (a / 4) * volume A := by
    intro A hA
    rw [vol_image a ha0 A hA]
    calc ∫⁻ x in A, ENNReal.ofReal (|a * σ a x * (1 - σ a x)|)
        ≤ ∫⁻ _ in A, ENNReal.ofReal (a / 4) :=
          setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (hhi x)
      _ = ENNReal.ofReal (a / 4) * volume A := setLIntegral_const _ _
  have lower : ∀ A : Set ℝ, MeasurableSet A → A ⊆ K →
      ENNReal.ofReal m * volume A ≤ volume (σ a '' A) := by
    intro A hA hAK
    rw [vol_image a ha0 A hA, ← setLIntegral_const]
    exact setLIntegral_mono hmeasd fun x hx => ENNReal.ofReal_le_ofReal (hlo x (hAK hx))
  have hσI : ∀ y, σ a y ∈ unitInterval := fun y => ⟨(σ_pos a y).le, (σ_lt_one a y).le⟩
  -- the set X
  set X : Set unitInterval := Subtype.val ⁻¹' (σ a '' K) with hXdef
  have hXimg : Subtype.val '' X = σ a '' K := by
    rw [hXdef, Subtype.image_preimage_coe]
    apply inter_eq_right.2
    rintro _ ⟨y, -, rfl⟩
    exact hσI y
  have hmm0 : ENNReal.ofReal m ≠ 0 := by simp [hm]
  have hmmt : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨X, ?_, ?_⟩
  · rw [← volume_image_subtype_coe measurableSet_Icc X, hXimg]
    intro h0
    have := lower K hKm le_rfl
    rw [h0, Real.volume_Icc] at this
    have hpos : ENNReal.ofReal m * ENNReal.ofReal (p5 - p0) ≠ 0 := by
      simp [hm, hp05]
    exact hpos (le_antisymm this bot_le)
  intro ε hε
  set c : ℝ≥0∞ := ENNReal.ofReal (a / 4) with hc
  have hc0 : c ≠ 0 := by simp [hc, ha0]
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨η', hη', hη'S⟩ := claim_5_3_2_unif_abs_cont_y a b ha₁ ha₂ hb₁ hb₂ h₂ h₃ (ε / c)
    (ENNReal.div_pos hε.ne' hct)
  refine ⟨η' * ENNReal.ofReal m, ENNReal.mul_pos hη'.ne' hmm0, fun S hS hSv n => ?_⟩
  set S' : Set ℝ := Subtype.val '' S with hS'def
  have hS' : MeasurableSet S' := measurableSet_Icc.subtype_image hS
  have hvS : volume S' = volume S := volume_image_subtype_coe measurableSet_Icc S
  set T : Set ℝ := σ a ⁻¹' S' ∩ K with hTdef
  have hT : MeasurableSet T := ((σ_cont a).measurable hS').inter hKm
  have hTv : volume T < η' := by
    have h1 := lower T hT inter_subset_right
    have h2 : σ a '' T ⊆ S' := fun _ ⟨y, hy, hyx⟩ => hyx ▸ hy.1
    have : ENNReal.ofReal m * volume T < ENNReal.ofReal m * η' :=
      calc ENNReal.ofReal m * volume T ≤ volume (σ a '' T) := h1
        _ ≤ volume S' := measure_mono h2
        _ = volume S := hvS
        _ < η' * ENNReal.ofReal m := hSv
        _ = ENNReal.ofReal m * η' := mul_comm _ _
    exact lt_of_mul_lt_mul_left' this
  have hA := hη'S T hT hTv n
  have hAm : MeasurableSet (K ∩ (Fconj a b)^[n] ⁻¹' T) :=
    hKm.inter (((F_cont a b).iterate n).measurable hT)
  have hsub : Subtype.val '' (X ∩ (fMWI a b)^[n] ⁻¹' S) ⊆ σ a '' (K ∩ (Fconj a b)^[n] ⁻¹' T) := by
    rintro _ ⟨x, ⟨hxX, hxS⟩, rfl⟩
    obtain ⟨y, hyK, hyx⟩ := hxX
    refine ⟨y, ⟨hyK, ?_, hK.iterate n hyK⟩, hyx⟩
    show σ a ((Fconj a b)^[n] y) ∈ S'
    refine ⟨(fMWI a b)^[n] x, hxS, ?_⟩
    rw [coe_iter, ← hyx, iter_conj]
  calc volume (X ∩ (fMWI a b)^[n] ⁻¹' S)
      = volume (Subtype.val '' (X ∩ (fMWI a b)^[n] ⁻¹' S)) :=
        (volume_image_subtype_coe measurableSet_Icc _).symm
    _ ≤ volume (σ a '' (K ∩ (Fconj a b)^[n] ⁻¹' T)) := measure_mono hsub
    _ ≤ c * volume (K ∩ (Fconj a b)^[n] ⁻¹' T) := upper _ hAm
    _ ≤ c * (ε / c) := by gcongr
    _ = ε := ENNReal.mul_div_cancel hc0 hct
