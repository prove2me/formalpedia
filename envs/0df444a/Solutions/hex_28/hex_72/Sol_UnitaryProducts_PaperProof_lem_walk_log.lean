-- Prove2me | solution 1 for UnitaryProducts.PaperProof.lem_walk_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:31.20064+00:00
-- url     : https://prove2.me/submissions/b033ac5c-6c36-45da-8f0f-46dcb77ae6cb

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_4c.hex_1c.Thm_UnitaryProducts_PaperProof_walk_log_pointwise
public import Theorems.hex_03.hex_eb.Thm_UnitaryProducts_PaperProof_walk_log_integral
public import Theorems.hex_19.hex_e6.Thm_UnitaryProducts_PaperProof_walk_log_interior_bounds
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_e0.hex_7d.Thm_UnitaryProducts_Prose_eventually_window_in_principal_turn
public import Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one
public import Theorems.hex_18.hex_8f.Thm_UnitaryProducts_Prose_exists_local_walkLogIntegral_contDiffOn
public import Theorems.hex_dd.hex_4d.Thm_UnitaryProducts_Prose_exists_uniform_walkLog_distance_and_bound
public import Theorems.hex_7a.hex_e1.Thm_UnitaryProducts_Prose_norm_center_lt_pi_of_open_turn
public import Theorems.hex_53.hex_f9.Thm_UnitaryProducts_eq_of_evol_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_97.hex_72.Thm_UnitaryProducts_walkLogSlope_eq_sinBound
public import Theorems.hex_c1.hex_8e.Thm_UnitaryProducts_walkLogSlope_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem bounds_on_Icc
    {H W : ℝ → 𝕄}
   {w : ℝ}
   (hw : w < 2 * π)
   (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsHermitian)
    (hc : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
   (hW : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (hcenter : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, ‖H s - (c : ℂ) • 1‖ ≤ w / 2)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, evol (H x) 1 = W x) :
    ∀ s ∈ Icc (0:ℝ) 1,
      ‖derivWithin H (Icc (0:ℝ) 1) s‖ ≤
        walkLogSlope w * ‖derivWithin W (Icc (0:ℝ) 1) s‖ ∧
      ‖derivWithin (derivWithin H (Icc (0:ℝ) 1))
   (Icc 0 1) s‖ ≤
        walkLogSlope w*‖derivWithin (derivWithin W (Icc (0:ℝ) 1))
   (Icc 0 1) s‖+
        (Real.cos (w/4))⁻¹^2*‖derivWithin W (Icc (0:ℝ) 1) s‖^2 := by
  let Hd := derivWithin H (Icc (0:ℝ) 1)
  let Hdd := derivWithin Hd (Icc (0:ℝ) 1)
  let Wd := derivWithin W (Icc (0:ℝ) 1)
  let Wdd := derivWithin Wd (Icc (0:ℝ) 1)
  have hcd : ContDiffOn ℝ 1 Hd (Icc (0:ℝ) 1) :=
    hc.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) (by norm_num)
  have hcdd : ContDiffOn ℝ 0 Hdd (Icc (0:ℝ) 1) :=
    hcd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) (by norm_num)
  have hWcd : ContDiffOn ℝ 1 Wd (Icc (0:ℝ) 1) :=
    hW.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) (by norm_num)
  have hWcdd : ContDiffOn ℝ 0 Wdd (Icc (0:ℝ) 1) :=
    hWcd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) (by norm_num)
  have hder {F : ℝ → 𝕄} {n : WithTop ℕ∞} (hF : ContDiffOn ℝ n F (Icc (0:ℝ) 1)) (hn : n ≠ 0) :
      ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (derivWithin F (Icc (0:ℝ) 1) x) x := fun x hx ↦
    ((hF.differentiableOn hn x ⟨hx.1.le,hx.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hb : ∀ s ∈ Ioo (0:ℝ) 1, ‖Hd s‖ ≤ walkLogSlope w * ‖Wd s‖ ∧
      ‖Hdd s‖≤
      walkLogSlope w*‖Wdd s‖+(Real.cos (w/4))⁻¹^2*‖Wd s‖^2 := by
    intro s hs
    obtain ⟨c,hc0⟩ := hcenter s ⟨hs.1.le,hs.2.le⟩
    exact walk_log_interior_bounds hw hs hH hc.continuousOn hc0 he (hder hc (by norm_num))
      (hder hcd one_ne_zero s hs) hW.continuousOn hWcd.continuousOn hWcdd.continuousOn
      (hder hW (by norm_num)) (hder hWcd one_ne_zero)
  have hcl : closure (Ioo (0:ℝ) 1)=Icc (0:ℝ) 1 := closure_Ioo (by norm_num)
  intro s hs
  constructor
  · exact le_on_closure (fun x hx ↦ (hb x hx).1)
      (by rw [hcl]; exact hcd.continuousOn.norm)
      (by rw [hcl]; exact continuousOn_const.mul hWcd.continuousOn.norm) (by rwa [hcl])
  · exact le_on_closure (fun x hx ↦ (hb x hx).2) (by rw [hcl]; exact hcdd.continuousOn.norm)
      (by
        rw [hcl]
        exact (continuousOn_const.mul hWcdd.continuousOn.norm).add
          (continuousOn_const.mul (hWcd.continuousOn.norm.pow 2))) (by rwa [hcl])
end UnitaryProducts.PaperProof
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (a : ℝ → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (W : ℝ → 𝕄)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1)) :
    let S : ℝ → ℝ := fun x ↦ if x=0 then 1 else (x/2)/Real.sin (x/2)
    ∃ H : ℝ → 𝕄, ∃ hH : IsTimeDepHamiltonian H,
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1),
        (∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s+w)) ∧ evol (H s) 1=W s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : 𝕄) (hB : B.IsHermitian),
        (∀ i, hB.eigenvalues i ∈ Icc (a s) (a s+w)) → evol B 1=W s → B=H s) ∧
      ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ S w*‖derivWithin W (Icc (0 : ℝ) 1) s‖ ∧
        ‖derivWithin (derivWithin H (Icc (0 : ℝ) 1)) (Icc 0 1) s‖ ≤
          S w*‖derivWithin (derivWithin W (Icc (0 : ℝ) 1)) (Icc 0 1) s‖+
            ‖derivWithin W (Icc (0 : ℝ) 1) s‖^2/Real.cos (w/4)^2 := by
  classical
  intro S
  have hex : ∀ s : ℝ, ∃ H : 𝕄, ∃ hH : H.IsHermitian,
      s ∈ Icc (0 : ℝ) 1 →
        (∀ i, hH.eigenvalues i ∈ Icc (a s) (a s + w)) ∧ evol H 1 = W s := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨H, hH, hwin, he⟩ := walk_log_pointwise (a s) w (W s)
        (hunit s hs) (harc s hs)
      exact ⟨H, hH, fun _ ↦ ⟨hwin, he⟩⟩
    · exact ⟨0, Matrix.isHermitian_zero, fun h ↦ (hs h).elim⟩
  choose H hH he using hex
  have hherm : IsTimeDepHamiltonian H := fun s _ ↦ hH s
  have hevol := fun s hs ↦ (he s hs).2
  have hwindow := fun s hs ↦ (he s hs).1
  have hcenter := fun s hs ↦ norm_sub_smul_one_le_of_eigenvalues (hH s) hw0 (hwindow s hs)
  have hunique : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : 𝕄) (hB : B.IsHermitian),
      (∀ i, hB.eigenvalues i ∈ Icc (a s) (a s + w)) → evol B 1 = W s → B = H s := by
    intro s hs B hB hwin hBexp
    apply eq_of_evol_eq (α := -(a s + w / 2)) (r := w / 2) (by linarith) hB
      (by simpa only [neg_neg] using norm_sub_smul_one_le_of_eigenvalues hB hw0 hwin)
      (hH s) (by simpa only [neg_neg] using hcenter s hs)
    exact hBexp.trans (hevol s hs).symm
  -- The local representatives differentiate the principal logarithm integral twice.
  have hcd : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1) := by
    intro s hs
    obtain ⟨δ, _, hmem, hsK, hF, _, _⟩ :=
      exists_local_walkLogIntegral_contDiffOn hw ha hc hherm hevol hwindow hs
    obtain ⟨ρ, hρ, ε, _, C, hsep⟩ :=
      exists_uniform_walkLog_distance_and_bound a w W hw ha hc.continuousOn hunit harc hs
    let μ := a s + w / 2
    let F := fun t ↦ (μ : ℂ) • (1 : 𝕄) +
      I • walkLogIntegral (Complex.exp (I * (μ : ℂ)) • W t)
    have hF' : ContDiffWithinAt ℝ 2 F (Icc (0 : ℝ) 1) s :=
      (hF s hsK).mono_of_mem_nhdsWithin hmem
    have hnear := eventually_window_in_principal_turn (ha s hs)
      (show 0 < 2 * π - w by linarith)
    simp only [sub_sub_cancel] at hnear
    have heq : H =ᶠ[𝓝[Icc (0 : ℝ) 1] s] F := by
      filter_upwards [hnear, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds s hρ)] with t ht htI htρ
      have hnorm : ‖H t - (μ : ℂ) • 1‖ < π := by
        have hn := norm_center_lt_pi_of_open_turn (hH t) (α := μ - π) (by
          intro i
          have hh := ht.2 _ (hwindow t htI i)
          dsimp [μ]
          constructor <;> linarith [hh.1, hh.2])
        simpa only [sub_add_cancel] using hn
      have hG : (H t - (μ : ℂ) • 1).IsHermitian := by
        apply (hH t).sub
        change star ((μ : ℂ) • (1 : 𝕄)) = (μ : ℂ) • 1
        simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
      have hev : evol (H t - (μ : ℂ) • 1) 1 =
          Complex.exp (I * (μ : ℂ)) • W t := by
        rw [evol_sub_scalar_one, hevol t htI]
      have hcut : spectrum ℂ (evol (H t - (μ : ℂ) • 1) 1) ⊆ Complex.slitPlane := by
        rw [hev]
        exact (hsep t htI (by simpa only [Metric.mem_closedBall, Real.dist_eq] using htρ)).2.1
      exact walk_log_integral μ hG hnorm (hevol t htI) hcut
    exact hF'.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hs)
  have hb := bounds_on_Icc hw hherm hcd hc
    (fun s hs ↦ ⟨a s + w / 2, hcenter s hs⟩) hevol
  have hS : S w = walkLogSlope w := by
    rcases eq_or_lt_of_le hw0 with h | h
    · subst w; simp only [S, if_pos rfl, walkLogSlope_zero]
    · simp only [S, if_neg h.ne']
      rw [walkLogSlope_eq_sinBound h hw, sinBound]
  refine ⟨H, hherm, he, hunique, hcd, fun s hs ↦ ?_⟩
  simpa only [hS, inv_pow, inv_mul_eq_div] using hb s hs
end UnitaryProducts.PaperProof
