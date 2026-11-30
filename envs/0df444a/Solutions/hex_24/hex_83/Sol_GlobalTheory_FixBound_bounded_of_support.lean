-- Prove2me | solution 1 for GlobalTheory.FixBound.bounded_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:46.242251+00:00
-- url     : https://prove2.me/submissions/06c94bc4-d7d6-411c-bd98-1b69934b0d03

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_58.hex_48.Thm_GlobalTheory_FixBound_enorm_nonneg
import Theorems.hex_40.hex_d0.Thm_GlobalTheory_FixBound_norm_le_enorm
import Theorems.hex_e9.hex_0a.Thm_GlobalTheory_FixBound_enorm_le_of
import Theorems.hex_b3.hex_df.Thm_GlobalTheory_FixBound_enorm_mul_le
import Theorems.hex_b2.hex_4d.Thm_GlobalTheory_FixBound_E_nonneg
import Theorems.hex_b8.hex_67.Thm_GlobalTheory_FixBound_E_mul_le
import Theorems.hex_a2.hex_9d.Thm_GlobalTheory_FixBound_E_int
import Theorems.hex_62.hex_49.Thm_GlobalTheory_FixBound_Rw_mul
import Theorems.hex_7e.hex_51.Thm_GlobalTheory_FixBound_formGroupToPadicPointsDegreeOne_snd_map_eq_rho
import Theorems.hex_90.hex_00.Thm_GlobalTheory_FixBound_formGroupToPadicPointsDegreeOne_fst_entry_eq_factor
import Theorems.hex_1f.hex_03.Thm_GlobalTheory_FixBound_norm_algebraMap_rat
import Theorems.hex_2d.hex_2a.Thm_GlobalTheory_FixBound_not_dvd_den_of_padicNorm_le_one
import Theorems.hex_58.hex_3c.Thm_GlobalTheory_FixBound_sh_eq
import Theorems.hex_d6.hex_81.Thm_GlobalTheory_FixBound_enorm_le_E_w
import Theorems.hex_af.hex_25.Thm_GlobalTheory_FixBound_enorm_le_E_one
import Theorems.hex_c3.hex_3b.Thm_GlobalTheory_FixBound_norm_Rw_alg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ),
    IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' → ∀ (β : G.Cˣ) (h₂ : Gr G 1), ∃ (B : ℝ) (e : ℕ),
    ∀ y : grp G β, f' (h₂⁻¹ * toP1 G β y * h₂) ≠ 0 →
      (∀ (w : Fin G.m) (a b : Fin G.n),
        ‖((G.rho w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b : G.Fw w) : PadicAlgCl p)‖ ≤ B ∧
        ‖((G.rho w (sh G (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) a b : G.Fw w) : PadicAlgCl p)‖ ≤ B) ∧
      ∃ (k : ℤ) (m : ℕ), ¬ p ∣ m ∧ (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹ * (p : ℚ) ^ e = k / m := by
  intro p _ G K' f' hf β h₂
  obtain ⟨-, -, -, S, hS⟩ := hf
  have hp := (Fact.out : p.Prime)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 1 + ∑ _w : Fin G.m, (G.n : ℝ) * G.n * 1 :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hEint : ∀ {k : Gr G 1}, k ∈ KHT p G.m G.n 1 G.Fw → E G k ≤ c := fun hk => hc ▸ E_int G hk
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℝ, Ms = ∑ s ∈ S, (E G s + E G s⁻¹) := ⟨_, rfl⟩
  have hMs0 : 0 ≤ Ms := hMs ▸ Finset.sum_nonneg fun _ _ => add_nonneg (E_nonneg _ _) (E_nonneg _ _)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = E G h₂ * c * Ms * c * E G h₂⁻¹ := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := hB₀ ▸ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (E_nonneg G h₂) hc0) hMs0) hc0)
    (E_nonneg G h₂⁻¹)
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ w, (enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C)) + enorm (Rw G w (β : G.C))) :=
    ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := hCb ▸ Finset.sum_nonneg fun _ _ => add_nonneg (enorm_nonneg _) (enorm_nonneg _)
  have hCb1 : ∀ w, enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C)) ≤ Cb := fun w =>
    hCb ▸ (le_add_of_nonneg_right (enorm_nonneg _)).trans (Finset.single_le_sum
      (f := fun w => enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C)) + enorm (Rw G w (β : G.C)))
      (fun _ _ => add_nonneg (enorm_nonneg _) (enorm_nonneg _)) (Finset.mem_univ w))
  have hCb2 : ∀ w, enorm (Rw G w (β : G.C)) ≤ Cb := fun w =>
    hCb ▸ (le_add_of_nonneg_left (enorm_nonneg _)).trans (Finset.single_le_sum
      (f := fun w => enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C)) + enorm (Rw G w (β : G.C)))
      (fun _ _ => add_nonneg (enorm_nonneg _) (enorm_nonneg _)) (Finset.mem_univ w))
  have key : ∀ y : grp G β, f' (h₂⁻¹ * toP1 G β y * h₂) ≠ 0 →
      E G (toP1 G β y) ≤ B₀ ∧ E G (toP1 G β y⁻¹) ≤ B₀ := by
    intro y hy
    obtain ⟨s, hs, k₁, hk₁, k₂, hk₂, he⟩ := hS _ hy
    have hX : toP1 G β y = h₂ * k₁ * s * k₂ * h₂⁻¹ := by
      calc toP1 G β y = h₂ * (h₂⁻¹ * toP1 G β y * h₂) * h₂⁻¹ := by group
        _ = h₂ * (k₁ * s * k₂) * h₂⁻¹ := by rw [he]
        _ = _ := by group
    have hXi : toP1 G β y⁻¹ = h₂ * k₂⁻¹ * s⁻¹ * k₁⁻¹ * h₂⁻¹ := by
      rw [map_inv, hX]; group
    have hsum : ∀ t ∈ S, 0 ≤ E G t + E G t⁻¹ := fun _ _ => add_nonneg (E_nonneg _ _) (E_nonneg _ _)
    have hsM : E G s ≤ Ms := hMs ▸ (le_add_of_nonneg_right (E_nonneg G s⁻¹)).trans
      (Finset.single_le_sum (f := fun t => E G t + E G t⁻¹) hsum hs)
    have hsM' : E G s⁻¹ ≤ Ms := hMs ▸ (le_add_of_nonneg_left (E_nonneg G s)).trans
      (Finset.single_le_sum (f := fun t => E G t + E G t⁻¹) hsum hs)
    have hk₁' := (KHT p G.m G.n 1 G.Fw).inv_mem hk₁
    have hk₂' := (KHT p G.m G.n 1 G.Fw).inv_mem hk₂
    refine ⟨?_, ?_⟩
    · rw [hX, hB₀]
      exact E_mul_le G (E_mul_le G (E_mul_le G (E_mul_le G le_rfl (hEint hk₁)) hsM) (hEint hk₂)) le_rfl
    · rw [hXi, hB₀]
      exact E_mul_le G (E_mul_le G (E_mul_le G (E_mul_le G le_rfl (hEint hk₂')) hsM') (hEint hk₁')) le_rfl
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
  refine ⟨B₀ + (G.n * G.n * B₀) * ((Cb * B₀) * Cb), e, fun y hy => ?_⟩
  obtain ⟨hE, hEi⟩ := key y hy
  have hextra : 0 ≤ (G.n * G.n * B₀) * ((Cb * B₀) * Cb) :=
    mul_nonneg (mul_nonneg (by positivity) hB₀0) (mul_nonneg (mul_nonneg hCb0 hB₀0) hCb0)

  have hs1 : ‖algebraMap ℚ (PadicAlgCl p) (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)‖ ≤ B₀ := by
    rw [← formGroupToPadicPointsDegreeOne_fst_entry_eq_factor]
    exact ((norm_le_enorm _ 0 0).trans (enorm_le_E_one G _)).trans hE
  have hs2 : ‖algebraMap ℚ (PadicAlgCl p) ((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹)‖ ≤ B₀ := by
    have h := formGroupToPadicPointsDegreeOne_fst_entry_eq_factor G β y⁻¹
    have e1 : ((((y⁻¹ : grp G β) : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) = (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹ :=
      Units.val_inv_eq_inv_val _
    rw [e1] at h
    rw [← h]
    exact ((norm_le_enorm _ 0 0).trans (enorm_le_E_one G _)).trans hEi
  refine ⟨fun w a b => ⟨?_, ?_⟩, ?_⟩
  · have h1 : ‖((G.rho w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b : G.Fw w) : PadicAlgCl p)‖ =
        ‖Rw G w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b‖ := rfl
    rw [h1, ← formGroupToPadicPointsDegreeOne_snd_map_eq_rho]
    exact (((norm_le_enorm _ a b).trans (enorm_le_E_w G _ w)).trans hE).trans (le_add_of_nonneg_right hextra)
  · have h1 : ‖((G.rho w (sh G (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) a b : G.Fw w) : PadicAlgCl p)‖ =
        ‖Rw G w (sh G (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) a b‖ := rfl
    rw [h1]
    refine (norm_le_enorm _ a b).trans ?_
    rw [sh_eq, Rw_mul, Rw_mul, Rw_mul]
    have hA : enorm (Rw G w (algebraMap ℚ G.C (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ))) ≤ G.n * G.n * B₀ :=
      enorm_le_of _ _ fun i j => (norm_Rw_alg G w _ i j).trans hs1
    have hY : enorm (Rw G w (((y : G.Cˣ × ℚˣ).1⁻¹ : G.Cˣ) : G.C)) ≤ B₀ := by
      have h := formGroupToPadicPointsDegreeOne_snd_map_eq_rho G β y⁻¹ w
      have e1 : ((((y⁻¹ : grp G β) : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) = (((y : G.Cˣ × ℚˣ).1⁻¹ : G.Cˣ) : G.C) := rfl
      rw [e1] at h
      rw [← h]
      exact (enorm_le_E_w G _ w).trans hEi
    have hYb : enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C) * Rw G w (((y : G.Cˣ × ℚˣ).1⁻¹ : G.Cˣ) : G.C)) ≤ Cb * B₀ :=
      (enorm_mul_le _ _).trans (mul_le_mul (hCb1 w) hY (enorm_nonneg _) hCb0)
    have hYbb : enorm (Rw G w ((β⁻¹ : G.Cˣ) : G.C) * Rw G w (((y : G.Cˣ × ℚˣ).1⁻¹ : G.Cˣ) : G.C) *
        Rw G w (β : G.C)) ≤ Cb * B₀ * Cb :=
      (enorm_mul_le _ _).trans (mul_le_mul hYb (hCb2 w) (enorm_nonneg _) (mul_nonneg hCb0 hB₀0))
    refine ((enorm_mul_le _ _).trans (mul_le_mul hA hYbb (enorm_nonneg _) (mul_nonneg (by positivity) hB₀0))).trans ?_
    exact le_add_of_nonneg_left hB₀0
  · obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹ * (p : ℚ) ^ e := ⟨_, rfl⟩
    refine ⟨q.num, q.den, ?_, hq ▸ (Rat.num_div_den q).symm⟩
    refine not_dvd_den_of_padicNorm_le_one q ?_
    have h2 : ‖(((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹ : ℚ) : ℚ_[p])‖ ≤ B₀ := by
      rw [← norm_algebraMap_rat]; exact hs2
    have h3 : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [hq, Rat.cast_mul, norm_mul, Rat.cast_pow, Rat.cast_natCast, Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast]
      have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
      rw [← div_eq_mul_inv, div_le_one hpe]
      exact h2.trans he.le
    rw [Padic.eq_padicNorm] at h3
    exact_mod_cast h3
end GlobalTheory.FixBound
