-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:16:13.528678+00:00
-- url     : https://prove2.me/submissions/4bdb10ad-55e5-434c-9a83-d35ccf56c55d

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {m : ℕ} (e : K → ℕ)
    (L : Fin m → MRing ι) (hL : ∀ j, IsMultiHomog (L j) e)
    (h0 : ∀ z ∈ mcPts P, ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ mcPts P,
      δ * ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k ≤ ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ := by
  let φ : ((Σ k, ι k) → ℂ) → ℝ := fun z => ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖
  have hφc : Continuous φ := (continuous_pi fun j => MvPolynomial.continuous_eval _).norm
  let T : Set ((Σ k, ι k) → ℂ) :=
    {z | ∀ k, ‖(fun i => z ⟨k, i⟩)‖ = 1} ∩ ⋂ f ∈ (P : Set (MRing ι)), {z | eval z (map (Int.castRingHom ℂ) f) = 0}
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter ?_ (isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval _)
        continuous_const)
      have hS : {z : (Σ k, ι k) → ℂ | ∀ k, ‖(fun i => z ⟨k, i⟩)‖ = 1} =
          ⋂ k, (fun z : (Σ k, ι k) → ℂ => ‖(fun i => z ⟨k, i⟩)‖) ⁻¹' {1} := by
        ext z; simp
      rw [hS]
      exact isClosed_iInter fun k => isClosed_singleton.preimage
        (continuous_pi fun i => continuous_apply _).norm
    · refine (Metric.isBounded_closedBall (x := (0 : (Σ k, ι k) → ℂ)) (r := 1)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro p
      calc ‖z p‖ = ‖(fun i => z ⟨p.1, i⟩) p.2‖ := rfl
        _ ≤ ‖(fun i => z ⟨p.1, i⟩)‖ := norm_le_pi_norm (fun i => z ⟨p.1, i⟩) p.2
        _ = 1 := hz.1 p.1
  have hTP : T ⊆ mcPts P := by
    intro z hz
    refine ⟨fun k => ?_, fun f hf => ?_⟩
    · by_contra h
      simp only [not_exists, not_not] at h
      have h1 : ‖(fun i => z ⟨k, i⟩)‖ = 1 := hz.1 k
      rw [show (fun i => z ⟨k, i⟩) = 0 from funext h, norm_zero] at h1
      exact zero_ne_one h1
    · exact Set.mem_iInter₂.mp hz.2 f hf
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ T, δ ≤ φ w := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, fun w hw => by rw [hT] at hw; exact hw.elim⟩
    obtain ⟨w0, hw0, hmin⟩ := hTc.exists_isMinOn hT hφc.continuousOn
    obtain ⟨j, hj⟩ := h0 w0 (hTP hw0)
    exact ⟨φ w0, (norm_pos_iff.mpr hj).trans_le (norm_le_pi_norm (fun j =>
      eval w0 (map (Int.castRingHom ℂ) (L j))) j), fun w hw => hmin hw⟩
  obtain ⟨δ, hδ0, hδT⟩ := hδ
  refine ⟨δ, hδ0, fun z hz => ?_⟩
  have hn : ∀ k, 0 < ‖(fun i => z ⟨k, i⟩)‖ := fun k => by
    obtain ⟨i, hi⟩ := hz.1 k
    exact norm_pos_iff.mpr fun h => hi (congrFun h i)
  let c : K → ℂ := fun k => ((‖(fun i => z ⟨k, i⟩)‖⁻¹ : ℝ) : ℂ)
  have hc0 : ∀ k, c k ≠ 0 := fun k => by
    simp only [c, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (hn k).ne'
  have hcn : ∀ k, ‖c k‖ = ‖(fun i => z ⟨k, i⟩)‖⁻¹ := fun k => by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (inv_pos.mpr (hn k))
  have hwT : (fun p : Σ k, ι k => c p.1 * z p) ∈ T := by
    refine ⟨fun k => ?_, Set.mem_iInter₂.mpr fun f hf => (mcPts_smul hP c hc0 hz).2 f hf⟩
    have h1 : (fun i => (fun p : Σ k, ι k => c p.1 * z p) ⟨k, i⟩) = c k • (fun i => z ⟨k, i⟩) := rfl
    show ‖(fun i => (fun p : Σ k, ι k => c p.1 * z p) ⟨k, i⟩)‖ = 1
    rw [h1, norm_smul, hcn, inv_mul_cancel₀ (hn k).ne']
  have hφw : φ (fun p : Σ k, ι k => c p.1 * z p) = (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k)⁻¹ * φ z := by
    have h1 : (fun j => eval (fun p : Σ k, ι k => c p.1 * z p) (map (Int.castRingHom ℂ) (L j))) =
        (∏ k, c k ^ e k) • fun j => eval z (map (Int.castRingHom ℂ) (L j)) := by
      funext j
      rw [eval_smul_homog (L j) e (hL j) c z]
      rfl
    show ‖(fun j => eval (fun p : Σ k, ι k => c p.1 * z p) (map (Int.castRingHom ℂ) (L j)))‖ = _
    rw [h1, norm_smul, norm_prod]
    simp only [norm_pow, hcn, inv_pow, Finset.prod_inv_distrib]
    rfl
  have hprod : 0 < ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k := Finset.prod_pos fun k _ => pow_pos (hn k) _
  have h2 := hδT _ hwT
  rw [hφw] at h2
  have h3 := (le_inv_mul_iff₀ hprod).mp h2
  calc δ * ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k = (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k) * δ := mul_comm _ _
    _ ≤ φ z := h3
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
