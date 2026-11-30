-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_proof_06a9bea4a2d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:28:58.769863+00:00
-- url     : https://prove2.me/submissions/2c5bd8d0-a2b7-41fa-b7be-22e684d3b2ab

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Theorems.hex_b2.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_nonneg_cb2fb0f445d3
import Theorems.hex_28.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_eq_sqN_99ed3f932e94
import Theorems.hex_02.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_fs_rho_eq_d99a804b71c9
import Theorems.hex_95.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_pos_f9fa6d6f6c61
import Theorems.hex_63.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_form_le_pnorm_3117bce4796a
import Theorems.hex_b3.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pts_nonempty_6ca619b9b021
import Theorems.hex_19.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_trace_le_80c0cccd1762
import Theorems.hex_12.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_rank_bound_33ec70995055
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
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_6b.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsProjFrame_isRatProjFrame
import Theorems.hex_51.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_coord_ne_zero_of_free
import Theorems.hex_f0.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eq_zero_of_secTrace_mul_eq_zero
import Theorems.hex_09.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_indep_sections
import Theorems.hex_1a.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_proj_ne_zero
import Theorems.hex_11.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secTrace_mem
import Theorems.hex_3a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_mul_sec
import Theorems.hex_72.hex_a4.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_succ_sub_nonneg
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open ProjectionBounds
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ProjectionBounds
theorem _root_.solution (hR : ResChiBounds.Statement) : ProjectionBounds.Statement := by
  classical
  intro D Ω _ _ κ _ d e hfr hFS
  have hrat := hfr.isRatProjFrame
  obtain ⟨kχ, Cχ, hχ⟩ := hR D Ω κ d e hfr hFS
  obtain ⟨k₀, ε, hε, hli⟩ := exists_indep_sections d.x e hrat
  have hεH : ∀ l, ∃ Hl : MvPolynomial (Ix κ) ℤ, Hl.IsHomogeneous k₀ ∧ aeval d.x Hl = ε l := fun l => by
    obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.mp (hε l)
    exact ⟨p, (mem_homogeneousSubmodule _ _).mp hp, hpe⟩
  choose H hHh hHe using hεH

  let E : Fin (projDeg d.x e) → MvPolynomial (Ix κ) ℤ := fun l => X (e 0) ^ kχ * H l
  have hEh : ∀ l, (E l).IsHomogeneous (kχ + k₀) := fun l => (isHomogeneous_X_pow (e 0) kχ).mul (hHh l)
  have hEv : ∀ l, aeval d.x (E l) = d.x (e 0) ^ kχ * ε l := fun l => by
    simp only [E, map_mul, map_pow, aeval_X, hHe]
  have hx0 : d.x (e 0) ≠ 0 := coord_ne_zero_of_free (d.x ∘ e) hfr.free 0
  have hEmem : ∀ l, aeval d.x (E l) ∈ sec ℤ d.x (kχ + k₀) := fun l =>
    Submodule.mem_map.mpr ⟨E l, (mem_homogeneousSubmodule _ _).mpr (hEh l), rfl⟩
  have hli' : LinearIndependent (fnField (d.x ∘ e)) (fun l => aeval d.x (E l)) := by
    have := hli.map' (LinearMap.mulLeft (fnField (d.x ∘ e)) (d.x (e 0) ^ kχ))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ hx0)))
    have hfun : (fun l => aeval d.x (E l)) =
        ⇑(LinearMap.mulLeft (fnField (d.x ∘ e)) (d.x (e 0) ^ kχ)) ∘ ε := by
      funext l
      simp [hEv]
    rw [hfun]
    exact this

  have hCl : ∀ l, ∃ S : ℝ, 0 ≤ S ∧ ∀ z ∈ pts (coordIdeal ℤ d.x),
      ‖eval z (map (Int.castRingHom ℂ) (E l))‖ ≤ S * pnorm e z ^ (kχ + k₀) :=
    fun l => form_le_pnorm hfr (kχ + k₀) _ ((hEh l).map _)
  choose Sl hSl0 hSl using hCl
  have hCE0 : 0 ≤ ∑ l, Sl l := Finset.sum_nonneg fun l _ => hSl0 l
  have hCE : ∀ l, ∀ z ∈ pts (coordIdeal ℤ d.x),
      ‖eval z (map (Int.castRingHom ℂ) (E l))‖ ≤ (∑ l, Sl l) * pnorm e z ^ (kχ + k₀) := fun l z hz =>
    (hSl l z hz).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Sl) (fun i _ => hSl0 i) (Finset.mem_univ l))
      (pow_nonneg (pnorm_nonneg e z) _))
  obtain ⟨Cr, hCr0, hCr⟩ := rank_bound hfr d.one_le
  have hδ0 : (0 : ℝ) ≤ projDeg d.x e := Nat.cast_nonneg _
  have hA0 : 0 ≤ (projDeg d.x e : ℝ) * ∑ l, Sl l := mul_nonneg hδ0 hCE0
  refine ⟨kχ + k₀, E, (projDeg d.x e : ℝ) * (∑ l, Sl l) + (∑ l, Sl l) + Cr + |Cχ|, hEh, hli',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro n s l hs
    have hm : s * aeval d.x (E l) ∈ sec ℤ d.x (n + (kχ + k₀)) := by
      rw [← sec_mul_sec]
      exact Submodule.mul_mem_mul hs (hEmem l)
    exact secTrace_mem d.x e hfr _ hm
  ·
    intro n s hs h0
    exact eq_zero_of_secTrace_mul_eq_zero d.x e hrat (fun l => aeval d.x (E l)) hEmem hli' n hs h0
  ·
    intro n
    refine (hCr n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [abs_nonneg Cχ]
  ·
    intro n f g l c hf hg htr hc t ht
    obtain ⟨z₀, hz₀⟩ := pts_nonempty hfr
    have hc0 : 0 ≤ c :=
      le_trans (div_nonneg (norm_nonneg _) (pow_nonneg (d.m.pos z₀ hz₀.1).le n)) (hc z₀ hz₀)
    have htr' : aeval (d.x ∘ e) g = secTrace d.x e (n + (kχ + k₀)) (aeval d.x (f * E l)) := by
      rw [map_mul]; exact htr
    have hS : ∀ z ∈ pts (coordIdeal ℤ d.x), ‖eval z (map (Int.castRingHom ℂ) (f * E l))‖ ≤
        (c * ∑ l, Sl l) * pnorm e z ^ (n + (kχ + k₀)) := by
      intro z hz
      have hρ : 0 < pnorm e z := pnorm_pos hfr hz
      have hmz : d.m.ρ z = pnorm e z := hFS z hz
      have h1 : ‖eval z (map (Int.castRingHom ℂ) f)‖ ≤ c * pnorm e z ^ n := by
        have := hc z hz
        rw [ptNorm, hmz] at this
        exact (div_le_iff₀ (pow_pos hρ n)).mp this
      rw [map_mul, eval_mul, norm_mul, pow_add]
      calc _ ≤ (c * pnorm e z ^ n) * ((∑ l, Sl l) * pnorm e z ^ (kχ + k₀)) :=
            mul_le_mul h1 (hCE l z hz) (norm_nonneg _) (le_trans (norm_nonneg _) h1)
        _ = (c * ∑ l, Sl l) * (pnorm e z ^ n * pnorm e z ^ (kχ + k₀)) := by ring
    have hb := trace_le hfr (f * E l) g (hf.mul (hEh l)) hg htr' hS t
    have hρt : 0 < (fsMetric (Fin (D + 1))).ρ t := (fsMetric _).pos t ht
    rw [ptNorm, div_le_iff₀ (pow_pos hρt _), fs_rho_eq]
    rw [fs_rho_eq] at hρt
    calc _ ≤ (projDeg d.x e : ℝ) * (c * ∑ l, Sl l) * Real.sqrt (sqN t) ^ (n + (kχ + k₀)) := hb
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρt.le _)
          nlinarith [mul_nonneg hA0 hc0, mul_nonneg hCE0 hc0, mul_nonneg hCr0 hc0,
            mul_nonneg (abs_nonneg Cχ) hc0]
  ·
    intro n Q c hkn hQ hc z hz
    have hρ : 0 < pnorm e z := pnorm_pos hfr hz
    have hmz : d.m.ρ z = pnorm e z := hFS z hz
    have hze : z ∘ e ≠ 0 := by
      obtain ⟨j, hj⟩ := exists_proj_ne_zero hfr hz
      exact fun h0 => hj (congrFun h0 j)
    have hfsz : (fsMetric (Fin (D + 1))).ρ (z ∘ e) = pnorm e z := by rw [fs_rho_eq, pnorm_eq_sqN]
    have hc0 : ∀ l, 0 ≤ c l := fun l => le_trans
      (div_nonneg (norm_nonneg _) (pow_nonneg ((fsMetric _).pos _ hze).le _)) (hc l (z ∘ e) hze)
    have hQb : ∀ l, ‖eval (z ∘ e) (map (Int.castRingHom ℂ) (Q l))‖ ≤
        c l * pnorm e z ^ (n - (kχ + k₀)) := fun l => by
      have := hc l (z ∘ e) hze
      rw [ptNorm, hfsz] at this
      exact (div_le_iff₀ (pow_pos hρ _)).mp this
    have hexp : eval z (map (Int.castRingHom ℂ) (∑ l, rename e (Q l) * E l)) =
        ∑ l, eval (z ∘ e) (map (Int.castRingHom ℂ) (Q l)) * eval z (map (Int.castRingHom ℂ) (E l)) := by
      simp only [map_sum, map_mul, map_rename, eval_rename]
    have hs0 : 0 ≤ ∑ l, c l := Finset.sum_nonneg fun l _ => hc0 l
    rw [ptNorm, hmz, div_le_iff₀ (pow_pos hρ n), hexp]
    calc _ ≤ ∑ l, ‖eval (z ∘ e) (map (Int.castRingHom ℂ) (Q l)) *
            eval z (map (Int.castRingHom ℂ) (E l))‖ := norm_sum_le _ _
      _ ≤ ∑ l, (c l * pnorm e z ^ (n - (kχ + k₀))) * ((∑ l, Sl l) * pnorm e z ^ (kχ + k₀)) :=
          Finset.sum_le_sum fun l _ => by
            rw [norm_mul]
            exact mul_le_mul (hQb l) (hCE l z hz) (norm_nonneg _) (le_trans (norm_nonneg _) (hQb l))
      _ = (∑ l, Sl l) * (∑ l, c l) * pnorm e z ^ n := by
          rw [show (∑ l, (c l * pnorm e z ^ (n - (kχ + k₀))) * ((∑ l, Sl l) * pnorm e z ^ (kχ + k₀))) =
              ∑ l, c l * ((∑ l, Sl l) * pnorm e z ^ n) from Finset.sum_congr rfl fun l _ => by
                rw [← pow_sub_mul_pow (pnorm e z) hkn]; ring, ← Finset.sum_mul]
          ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le _)
          nlinarith [mul_nonneg hA0 hs0, mul_nonneg hCr0 hs0, mul_nonneg (abs_nonneg Cχ) hs0]
  ·
    intro n hn
    have hmono : Monotone (chiP D) := monotone_nat_of_le_succ fun m => by
      have := chiP_succ_sub_nonneg D m; linarith
    obtain ⟨hlo, hhi⟩ := hχ n (by omega)
    have hP1 : chiP D (n - (kχ + k₀)) ≤ chiP D (n - kχ) := hmono (by omega)
    have hP2 : chiP D (n + kχ) ≤ chiP D (n + (kχ + k₀)) := hmono (by omega)
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hL : 0 ≤ (n : ℝ) ^ D * Real.log (n + 1) :=
      mul_nonneg (pow_nonneg hn0 _) (Real.log_nonneg (by linarith))
    have hCC : Cχ ≤ (projDeg d.x e : ℝ) * (∑ l, Sl l) + (∑ l, Sl l) + Cr + |Cχ| := by
      linarith [le_abs_self Cχ]
    have h3 : Cχ * (n : ℝ) ^ D * Real.log (n + 1) ≤
        ((projDeg d.x e : ℝ) * (∑ l, Sl l) + (∑ l, Sl l) + Cr + |Cχ|) * (n : ℝ) ^ D * Real.log (n + 1) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hCC hL
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hP1 hδ0]
    · nlinarith [mul_le_mul_of_nonneg_left hP2 hδ0]
end ProjectionBounds
end GroundTheory.Heights₂.Heights.HilbertSamuel
