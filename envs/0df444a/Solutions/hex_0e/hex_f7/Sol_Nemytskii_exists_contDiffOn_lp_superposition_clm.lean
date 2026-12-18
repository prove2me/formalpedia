-- Prove2me | solution 1 for Nemytskii.exists_contDiffOn_lp_superposition_clm
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-17T22:16:28.056519+00:00
-- url     : https://prove2.me/submissions/0a1f6660-246a-4208-bc76-8441caad92d2

import Mathlib
import Theorems.hex_b0.hex_1a.Thm_Nemytskii_contDiffOn_one_of_norm_sub_sub_le_sq
import Theorems.hex_07.hex_14.Thm_Nemytskii_norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le
import Theorems.hex_19.hex_e2.Thm_Nemytskii_aestronglyMeasurable_fderiv_apply

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open scoped ENNReal

/-!
# SUP f36a28cd: `Lᵖ` plumbing (domination, CLMs from a.e.-linear families)
-/


noncomputable section

namespace Nemytskii

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

lemma ae_mem_of_measure_compl {Ω : Set α} (hμ : μ Ωᶜ = 0) : ∀ᵐ z ∂μ, z ∈ Ω := by
  rw [ae_iff]; exact hμ

lemma aestronglyMeasurable_of_continuousOn' [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {Ω : Set α} (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {f : α → β} (hf : ContinuousOn f Ω) : AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl hμ)]
  exact hf.aestronglyMeasurable hΩ.measurableSet

lemma eLpNorm_const_mul_norm {G : Type*} [NormedAddCommGroup G] (g : α → G) {c : ℝ}
    (hc : 0 ≤ c) : eLpNorm (fun z => c * ‖g z‖) p μ = ENNReal.ofReal c * eLpNorm g p μ := by
  have : (fun z => c * ‖g z‖) = c • (fun z => ‖g z‖) := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hc]

lemma eLpNorm_le_of_ae_le_three [Fact (1 ≤ p)] {F G₁ G₂ G₃ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] [NormedAddCommGroup G₃] {f : α → F}
    {g₁ : α → G₁} {g₂ : α → G₂} {g₃ : α → G₃} (h₁ : AEStronglyMeasurable g₁ μ)
    (h₂ : AEStronglyMeasurable g₂ μ) (h₃ : AEStronglyMeasurable g₃ μ) {c₁ c₂ c₃ B₁ B₂ B₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hg₁ : eLpNorm g₁ p μ ≤ ENNReal.ofReal B₁) (hg₂ : eLpNorm g₂ p μ ≤ ENNReal.ofReal B₂)
    (hg₃ : eLpNorm g₃ p μ ≤ ENNReal.ofReal B₃)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
  have hp : 1 ≤ p := Fact.out
  have m₁ : AEStronglyMeasurable (fun z => c₁ * ‖g₁ z‖) μ := h₁.norm.const_mul c₁
  have m₂ : AEStronglyMeasurable (fun z => c₂ * ‖g₂ z‖) μ := h₂.norm.const_mul c₂
  have m₃ : AEStronglyMeasurable (fun z => c₃ * ‖g₃ z‖) μ := h₃.norm.const_mul c₃
  calc eLpNorm f p μ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_mono_ae_real h
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖) p μ + eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_add_le (m₁.add m₂) m₃ hp
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖) p μ + eLpNorm (fun z => c₂ * ‖g₂ z‖) p μ +
          eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ := by
        gcongr; exact eLpNorm_add_le m₁ m₂ hp
    _ = ENNReal.ofReal c₁ * eLpNorm g₁ p μ + ENNReal.ofReal c₂ * eLpNorm g₂ p μ +
          ENNReal.ofReal c₃ * eLpNorm g₃ p μ := by
        rw [eLpNorm_const_mul_norm g₁ hc₁, eLpNorm_const_mul_norm g₂ hc₂,
          eLpNorm_const_mul_norm g₃ hc₃]
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal B₁ + ENNReal.ofReal c₂ * ENNReal.ofReal B₂ +
          ENNReal.ofReal c₃ * ENNReal.ofReal B₃ := by gcongr
    _ = ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_mul hc₃,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma Lp_norm_le_of_ae_eq [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ)
    {f : α → F} (hu : u =ᵐ[μ] f) {B : ℝ} (hB : 0 ≤ B) (hf : eLpNorm f p μ ≤ ENNReal.ofReal B) :
    ‖u‖ ≤ B := by
  rw [Lp.norm_def, eLpNorm_congr_ae hu]
  exact ENNReal.toReal_le_of_le_ofReal hB hf

lemma eLpNorm_le_ofReal_norm [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ) :
    eLpNorm u p μ ≤ ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

lemma exists_clm_lp_of_ae_linear [Fact (1 ≤ p)] {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : X → α → F)
    (hm : ∀ h, MemLp (φ h) p μ) (hadd : ∀ h h', φ (h + h') =ᵐ[μ] φ h + φ h')
    (hsmul : ∀ (c : ℝ) h, φ (c • h) =ᵐ[μ] c • φ h) (B : ℝ)
    (hB : ∀ h, eLpNorm (φ h) p μ ≤ ENNReal.ofReal (B * ‖h‖)) :
    ∃ L : X →L[ℝ] Lp F p μ, ∀ h, L h =ᵐ[μ] φ h := by
  let L₀ : X →ₗ[ℝ] Lp F p μ :=
    { toFun := fun h => (hm h).toLp
      map_add' := fun h h' => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (hadd h h')
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (hsmul c h) }
  refine ⟨L₀.mkContinuous (max B 0) fun h => ?_, fun h => (hm h).coeFn_toLp⟩
  refine Lp_norm_le_of_ae_eq _ (hm h).coeFn_toLp (by positivity) ((hB h).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

open Classical in
/-- An `Lᵖ` class of `f` when `f ∈ Lᵖ`, else `0`. -/
def toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (μ : Measure α) (f : α → F) :
    Lp F p μ :=
  if h : MemLp f p μ then h.toLp else 0

lemma coeFn_toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f p μ) : (toLpOrZero (p := p) μ f : α → F) =ᵐ[μ] f := by
  classical
  unfold toLpOrZero; rw [dif_pos hf]; exact hf.coeFn_toLp

lemma eventually_add_inv_smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (h : X) :
    ∀ᶠ n : ℕ in atTop, x + ((n : ℝ) + 1)⁻¹ • h ∈ U := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa [one_div] using this
  have : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • h) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (ht.smul_const h)
  exact this.eventually (hU.mem_nhds hx)

end Nemytskii

/-!
# SUP f36a28cd, child B: `C¹` superposition `(p, y) ↦ G(p, ·, ι y) (κ y)` into `L⁴`
-/


noncomputable section

namespace Nemytskii

lemma aestronglyMeasurable_clm_apply' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : α → E →L[ℝ] F} {g : α → E} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun z => f z (g z)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

set_option maxHeartbeats 1000000 in
theorem exists_contDiffOn_lp_superposition_clm_aux
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖) (κ : Y →L[ℝ] Lp E' 4 μ)
    (G : Λ → α → E → (E' →L[ℝ] F')) (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 2 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) (κ w.2 z) := by
  have hUo : IsOpen (ball p₀ r ×ˢ ball (0 : Y) ε) := isOpen_ball.prod isOpen_ball
  have hO : IsOpen (ball p₀ r ×ˢ ball (0 : E) c) := isOpen_ball.prod isOpen_ball
  have hOc : Convex ℝ (ball p₀ r ×ˢ ball (0 : E) c) := (convex_ball _ _).prod (convex_ball _ _)
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hK' : 0 ≤ max K 0 := le_max_right _ _
  have hιs' : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ max C 0 * ‖y‖ := fun y z hz =>
    (hιs y z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hae : ∀ᵐ z ∂μ, z ∈ Ω := ae_mem_of_measure_compl hμ
  have hιb : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ι y z ∈ ball (0 : E) c := fun y hy z hz => by
    rw [mem_ball_zero_iff]; exact hεc y hy z hz
  have hκm : ∀ y, AEStronglyMeasurable (κ y : α → E') μ := fun y => Lp.aestronglyMeasurable _
  have hκL : ∀ y, eLpNorm (κ y : α → E') 4 μ ≤ ENNReal.ofReal (‖κ‖ * ‖y‖) := fun y =>
    (eLpNorm_le_ofReal_norm _).trans (ENNReal.ofReal_le_ofReal (κ.le_opNorm y))
  let Gz : α → Λ × E → (E' →L[ℝ] F') := fun z w => G w.1 z w.2
  have hb0 : ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c, ‖Gz z w‖ ≤ max K 0 := by
    intro z hz w hw
    have := hbd 0 (by norm_num) z hz w hw
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hb1 : ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c, ‖fderiv ℝ (Gz z) w‖ ≤ max K 0 := by
    intro z hz w hw
    have := hbd 1 (by norm_num) z hz w hw
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_left _ _)
  have hb2 : ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ 2 (Gz z) w‖ ≤ max K 0 := fun z hz w hw =>
    (hbd 2 le_rfl z hz w hw).trans (le_max_left _ _)
  have hdiff : ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c, DifferentiableAt ℝ (Gz z) w :=
    fun z hz w hw => ((hsmooth z hz).differentiableOn (by norm_num) w hw).differentiableAt
      (hO.mem_nhds hw)
  have hcomp : ∀ p ∈ ball p₀ r, ∀ y ∈ ball (0 : Y) ε, ContinuousOn (fun z => G p z (ι y z)) Ω :=
    fun p hp y hy => (hcont p hp).comp (continuousOn_id.prodMk (hιc y))
      (fun z hz => ⟨hz, hιb y hy z hz⟩)
  have hGm : ∀ p ∈ ball p₀ r, ∀ y ∈ ball (0 : Y) ε,
      AEStronglyMeasurable (fun z => G p z (ι y z)) μ := fun p hp y hy =>
    aestronglyMeasurable_of_continuousOn' hΩ hμ (hcomp p hp y hy)
  -- values
  let val : Λ × Y → α → F' := fun x z => G x.1 z (ι x.2 z) (κ x.2 z)
  have hvm : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, AEStronglyMeasurable (val x) μ :=
    fun x hx => aestronglyMeasurable_clm_apply' (hGm x.1 hx.1 x.2 hx.2) (hκm x.2)
  have hvMem : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, MemLp (val x) 4 μ := by
    intro x hx
    refine (Lp.memLp (κ x.2)).of_le_mul (c := max K 0) (hvm x hx) ?_
    filter_upwards [hae] with z hz
    exact ((G x.1 z (ι x.2 z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hb0 z hz (x.1, ι x.2 z) ⟨hx.1, hιb x.2 hx.2 z hz⟩) (norm_nonneg _))
  let T : Λ × Y → Lp F' 4 μ := fun x => toLpOrZero μ (val x)
  have hT : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, (T x : α → F') =ᵐ[μ] val x := fun x hx =>
    coeFn_toLpOrZero (hvMem x hx)
  -- derivative
  let φ : Λ × Y → Λ × Y → α → F' := fun x h z =>
    fderiv ℝ (Gz z) (x.1, ι x.2 z) (h.1, ι h.2 z) (κ x.2 z) + G x.1 z (ι x.2 z) (κ h.2 z)
  have hφm : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, AEStronglyMeasurable (φ x h) μ := by
    intro x hx h
    have hev := eventually_add_inv_smul_mem hUo hx h
    refine AEStronglyMeasurable.add (aestronglyMeasurable_clm_apply' ?_ (hκm x.2))
      (aestronglyMeasurable_clm_apply' (hGm x.1 hx.1 x.2 hx.2) (hκm h.2))
    refine aestronglyMeasurable_fderiv_apply Gz (fun z => (x.1, ι x.2 z))
      (fun z => (h.1, ι h.2 z)) ?_ ?_ ?_
    · filter_upwards [hae] with z hz
      exact hdiff z hz _ ⟨hx.1, hιb x.2 hx.2 z hz⟩
    · filter_upwards [hev] with n hn
      have e : (fun z => Gz z ((x.1, ι x.2 z) + ((n : ℝ) + 1)⁻¹ • (h.1, ι h.2 z))) =
          fun z => G (x + ((n : ℝ) + 1)⁻¹ • h).1 z (ι (x + ((n : ℝ) + 1)⁻¹ • h).2 z) := by
        funext z; simp [Gz, map_add, map_smul]
      rw [e]
      exact hGm _ hn.1 _ hn.2
    · exact hGm x.1 hx.1 x.2 hx.2
  have hφb : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, ∀ z ∈ Ω,
      ‖φ x h z‖ ≤ max K 0 * (‖h.1‖ + max C 0 * ‖h.2‖) * ‖(κ x.2 : α → E') z‖ +
        max K 0 * ‖(κ h.2 : α → E') z‖ + 0 * ‖(κ h.2 : α → E') z‖ := by
    intro x hx h z hz
    have hw : (x.1, ι x.2 z) ∈ ball p₀ r ×ˢ ball (0 : E) c := ⟨hx.1, hιb x.2 hx.2 z hz⟩
    have t1 : ‖fderiv ℝ (Gz z) (x.1, ι x.2 z) (h.1, ι h.2 z)‖ ≤
        max K 0 * (‖h.1‖ + max C 0 * ‖h.2‖) := by
      refine ((fderiv ℝ (Gz z) (x.1, ι x.2 z)).le_opNorm _).trans
        (mul_le_mul (hb1 z hz _ hw) ?_ (norm_nonneg _) hK')
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (norm_nonneg _) |>.trans' (hιs' h.2 z hz))
    simp only [zero_mul, add_zero]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right t1 (norm_nonneg _))
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hb0 z hz _ hw) (norm_nonneg _))
  have hφL : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, eLpNorm (φ x h) 4 μ ≤
      ENNReal.ofReal ((max K 0 * (1 + max C 0) * (‖κ‖ * ‖x.2‖) + max K 0 * ‖κ‖) * ‖h‖) := by
    intro x hx h
    have h3 := eLpNorm_le_of_ae_le_three (f := φ x h) (hκm x.2) (hκm h.2) (hκm h.2)
      (by positivity : 0 ≤ max K 0 * (‖h.1‖ + max C 0 * ‖h.2‖)) hK' le_rfl
      (by positivity : 0 ≤ ‖κ‖ * ‖x.2‖) (by positivity : 0 ≤ ‖κ‖ * ‖h.2‖)
      (by positivity : 0 ≤ ‖κ‖ * ‖h.2‖) (hκL x.2) (hκL h.2) (hκL h.2)
      (by filter_upwards [hae] with z hz; exact hφb x hx h z hz)
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have e2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have s1 : ‖h.1‖ + max C 0 * ‖h.2‖ ≤ (1 + max C 0) * ‖h‖ := by nlinarith
    have : 0 ≤ ‖κ‖ * ‖x.2‖ := by positivity
    calc max K 0 * (‖h.1‖ + max C 0 * ‖h.2‖) * (‖κ‖ * ‖x.2‖) + max K 0 * (‖κ‖ * ‖h.2‖) +
          0 * (‖κ‖ * ‖h.2‖)
        ≤ max K 0 * ((1 + max C 0) * ‖h‖) * (‖κ‖ * ‖x.2‖) + max K 0 * (‖κ‖ * ‖h‖) := by
          rw [zero_mul, add_zero]; gcongr
      _ = _ := by ring
  have hDex : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε,
      ∃ L : (Λ × Y) →L[ℝ] Lp F' 4 μ, ∀ h, L h =ᵐ[μ] φ x h := by
    intro x hx
    refine exists_clm_lp_of_ae_linear (φ x)
      (fun h => ⟨hφm x hx h, (hφL x hx h).trans_lt ENNReal.ofReal_lt_top⟩) ?_ ?_ _ (hφL x hx)
    · intro h h'
      filter_upwards [show (κ (h + h').2 : α → E') =ᵐ[μ] (κ h.2 : α → E') + κ h'.2 by
          rw [Prod.snd_add, map_add]; exact Lp.coeFn_add _ _] with z hz
      simp only [φ, Pi.add_apply]
      rw [hz, Pi.add_apply,
        show ((h + h').1, ι (h + h').2 z) = ((h.1, ι h.2 z) + (h'.1, ι h'.2 z) : Λ × E) by
          simp [map_add], map_add, map_add, ContinuousLinearMap.add_apply]
      abel
    · intro a h
      filter_upwards [show (κ (a • h).2 : α → E') =ᵐ[μ] a • (κ h.2 : α → E') by
          rw [Prod.smul_snd, map_smul]; exact Lp.coeFn_smul _ _] with z hz
      simp only [φ, Pi.smul_apply]
      rw [hz, Pi.smul_apply,
        show ((a • h).1, ι (a • h).2 z) = (a • (h.1, ι h.2 z) : Λ × E) by simp [map_smul],
        map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_add]
  classical
  let D : Λ × Y → (Λ × Y) →L[ℝ] Lp F' 4 μ := fun x =>
    if hx : x ∈ ball p₀ r ×ˢ ball (0 : Y) ε then (hDex x hx).choose else 0
  have hD : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, (D x h : α → F') =ᵐ[μ] φ x h := by
    intro x hx h
    simp only [D, dif_pos hx]
    exact (hDex x hx).choose_spec h
  refine ⟨T, ?_, hT⟩
  refine contDiffOn_one_of_norm_sub_sub_le_sq hUo T D fun x₀ hx₀ => ?_
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  set k := max K 0
  set c' := max C 0
  refine ⟨δ, hδ, k * (1 + c') ^ 2 * (‖κ‖ * ε) + k * (1 + c') * ‖κ‖, ?_⟩
  intro x hx v hxv
  have hxU := hδU hx
  have hxvU := hδU hxv
  have hrem : ∀ z ∈ Ω, (κ (x + v).2 : α → E') z = (κ x.2 : α → E') z + (κ v.2 : α → E') z →
      ‖val (x + v) z - val x z - φ x v z‖ ≤
        k * ((1 + c') * ‖v‖) ^ 2 * ‖(κ x.2 : α → E') z‖ +
          k * ((1 + c') * ‖v‖) * ‖(κ v.2 : α → E') z‖ + 0 * ‖(κ v.2 : α → E') z‖ := by
    intro z hz hκz
    have hw : (x.1, ι x.2 z) ∈ ball p₀ r ×ˢ ball (0 : E) c := ⟨hxU.1, hιb x.2 hxU.2 z hz⟩
    have hw' : (x.1 + v.1, ι x.2 z + ι v.2 z) ∈ ball p₀ r ×ˢ ball (0 : E) c := by
      refine ⟨hxvU.1, ?_⟩
      have := hιb _ hxvU.2 z hz
      simpa [map_add] using this
    have hd : ‖((x.1 + v.1, ι x.2 z + ι v.2 z) : Λ × E) - (x.1, ι x.2 z)‖ ≤ (1 + c') * ‖v‖ := by
      have e : ((x.1 + v.1, ι x.2 z + ι v.2 z) : Λ × E) - (x.1, ι x.2 z) = (v.1, ι v.2 z) := by
        simp
      rw [e, Prod.norm_def]
      have e1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      have e2 : ‖ι v.2 z‖ ≤ c' * ‖v‖ :=
        (hιs' v.2 z hz).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hC')
      exact max_le (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v])
    have TL := norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le hO hOc (hsmooth z hz)
      (hb2 z hz) hw hw'
    have hmvt := hOc.norm_image_sub_le_of_norm_fderiv_le (hdiff z hz) (hb1 z hz) hw hw'
    have hdv : ((x.1 + v.1, ι x.2 z + ι v.2 z) : Λ × E) - (x.1, ι x.2 z) = (v.1, ι v.2 z) := by
      simp
    rw [hdv] at TL hmvt hd
    have e : val (x + v) z - val x z - φ x v z =
        (Gz z (x.1 + v.1, ι x.2 z + ι v.2 z) - Gz z (x.1, ι x.2 z) -
            fderiv ℝ (Gz z) (x.1, ι x.2 z) (v.1, ι v.2 z)) ((κ x.2 : α → E') z) +
          (Gz z (x.1 + v.1, ι x.2 z + ι v.2 z) - Gz z (x.1, ι x.2 z)) ((κ v.2 : α → E') z) := by
      simp only [val, φ, Gz, ContinuousLinearMap.sub_apply]
      rw [show (x + v).1 = x.1 + v.1 from rfl, show ι (x + v).2 z = ι x.2 z + ι v.2 z by
        simp [map_add], hκz, map_add]
      abel
    rw [e]
    simp only [zero_mul, add_zero]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (TL.2.trans ?_) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hK'
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hmvt.trans ?_) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left hd hK'
  have hκadd : (κ (x + v).2 : α → E') =ᵐ[μ] (κ x.2 : α → E') + κ v.2 := by
    rw [Prod.snd_add, map_add]; exact Lp.coeFn_add _ _
  have hL3 := eLpNorm_le_of_ae_le_three (f := fun z => val (x + v) z - val x z - φ x v z)
    (hκm x.2) (hκm v.2) (hκm v.2) (by positivity : 0 ≤ k * ((1 + c') * ‖v‖) ^ 2)
    (by positivity : 0 ≤ k * ((1 + c') * ‖v‖)) le_rfl
    (by positivity : 0 ≤ ‖κ‖ * ‖x.2‖) (by positivity : 0 ≤ ‖κ‖ * ‖v.2‖)
    (by positivity : 0 ≤ ‖κ‖ * ‖v.2‖) (hκL x.2) (hκL v.2) (hκL v.2)
    (by filter_upwards [hae, hκadd] with z hz hκz; exact hrem z hz hκz)
  have hae_eq : (⇑(T (x + v) - T x - D x v) : α → F') =ᵐ[μ]
      fun z => val (x + v) z - val x z - φ x v z := by
    filter_upwards [Lp.coeFn_sub (T (x + v) - T x) (D x v), Lp.coeFn_sub (T (x + v)) (T x),
      hT _ hxvU, hT _ hxU, hD x hxU v] with z h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
  refine Lp_norm_le_of_ae_eq _ hae_eq (by positivity) (hL3.trans (ENNReal.ofReal_le_ofReal ?_))
  have e2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hy : ‖x.2‖ ≤ ε := by
    have := hxU.2; rw [mem_ball_zero_iff] at this; exact this.le
  have hk0 : 0 ≤ k := hK'
  have t1 : k * ((1 + c') * ‖v‖) ^ 2 * (‖κ‖ * ‖x.2‖) ≤ k * (1 + c') ^ 2 * (‖κ‖ * ε) * ‖v‖ ^ 2 := by
    calc k * ((1 + c') * ‖v‖) ^ 2 * (‖κ‖ * ‖x.2‖) =
          (k * (1 + c') ^ 2 * ‖κ‖ * ‖v‖ ^ 2) * ‖x.2‖ := by ring
      _ ≤ (k * (1 + c') ^ 2 * ‖κ‖ * ‖v‖ ^ 2) * ε := by gcongr
      _ = _ := by ring
  have t2 : k * ((1 + c') * ‖v‖) * (‖κ‖ * ‖v.2‖) ≤ k * (1 + c') * ‖κ‖ * ‖v‖ ^ 2 := by
    calc k * ((1 + c') * ‖v‖) * (‖κ‖ * ‖v.2‖) = (k * (1 + c') * ‖κ‖ * ‖v‖) * ‖v.2‖ := by ring
      _ ≤ (k * (1 + c') * ‖κ‖ * ‖v‖) * ‖v‖ := by gcongr
      _ = _ := by ring
  nlinarith [t1, t2]

end Nemytskii

open Nemytskii

theorem solution
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖) (κ : Y →L[ℝ] Lp E' 4 μ)
    (G : Λ → α → E → (E' →L[ℝ] F')) (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 2 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) (κ w.2 z) :=
  Nemytskii.exists_contDiffOn_lp_superposition_clm_aux μ Ω hΩ hμ ι C hιc hιs κ G p₀ r c K ε hε hεc hcont hsmooth hbd
