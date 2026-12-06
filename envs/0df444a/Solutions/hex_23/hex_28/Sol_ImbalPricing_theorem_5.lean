-- Prove2me | solution 1 for ImbalPricing.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:20:54.895774+00:00
-- url     : https://prove2.me/submissions/6573f759-5488-4d75-811c-784f94e43498

import Mathlib
import Definitions.hex_1c.hex_66.Def_ImbalPricing_Market
import Definitions.hex_f1.hex_db.Def_ImbalPricing_OPMechanism
import Definitions.hex_73.hex_1c.Def_ImbalPricing_ExpectedDWL

open MeasureTheory ProbabilityTheory ImbalPricing

theorem closed_form_aux {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : Market Ω N)
    (hM : M.Standing) (d : Fin N → ℝ) (i : Fin N) :
    M.profitOP d i =
      M.α₁ * M.γ i * (1 - M.share - ∑ j, M.γ j * d j)
        - M.α₂ * M.γ i * d i * (∑ j, M.γ j * d j)
        + M.α₁ * M.γ i ^ 2 * (1 + d i) * d i
        + M.α₂ * M.γ i *
            (covariance M.ε (M.ν i) M.μ - ∑ j, M.γ j * covariance (M.ν j) (M.ν i) M.μ) := by
  have := hM.isProb
  have hε : Integrable M.ε M.μ := hM.ε_memLp.integrable one_le_two
  have hν : ∀ j, Integrable (M.ν j) M.μ := fun j => (hM.ν_memLp j).integrable one_le_two
  have hεν : Integrable (fun ω => M.ε ω * M.ν i ω) M.μ :=
    hM.ε_memLp.integrable_mul (hM.ν_memLp i)
  have hνν : ∀ j, Integrable (fun ω => M.ν j ω * M.ν i ω) M.μ :=
    fun j => (hM.ν_memLp j).integrable_mul (hM.ν_memLp i)
  have hcov : ∀ X Y : Ω → ℝ, ∫ ω, X ω ∂M.μ = 0 → ∫ ω, Y ω ∂M.μ = 0 →
      covariance X Y M.μ = ∫ ω, X ω * Y ω ∂M.μ := by
    intro X Y hX hY
    simp [covariance, hX, hY]
  set D := ∑ j, M.γ j * d j with hD
  set K := M.p1 d + M.α₂ * D - M.α₁ * M.L1i d i with hK
  have hL1 : M.L1 d = M.share + D := by
    simp only [Market.L1, Market.L1i, Market.share, hD, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ ω, M.p1 d * M.L1i d i + M.p2op d i ω * M.L2i d i ω =
      (M.p1 d * M.L1i d i - K * M.γ i * d i) + (K * M.γ i) * M.ν i ω
        + (M.α₂ * M.γ i) * (M.ε ω * M.ν i ω)
        - (M.α₂ * M.γ i) * ∑ j, M.γ j * (M.ν j ω * M.ν i ω)
        - (M.α₂ * M.γ i * d i) * M.ε ω
        + (M.α₂ * M.γ i * d i) * ∑ j, M.γ j * M.ν j ω := by
    intro ω
    have hL2 : M.L2 d ω = (∑ j, M.γ j * M.ν j ω) - D := by
      simp only [Market.L2, Market.L2i, hD, ← Finset.sum_sub_distrib, mul_sub]
    have hS : ∑ j, M.γ j * (M.ν j ω * M.ν i ω) = (∑ j, M.γ j * M.ν j ω) * M.ν i ω := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Market.p2op, Market.H2, Market.L2i, hL2, hS, hK]
    ring
  unfold Market.profitOP
  simp_rw [hpt]
  have hsum1 : Integrable (fun ω => ∑ j, M.γ j * (M.ν j ω * M.ν i ω)) M.μ :=
    integrable_finsetSum _ fun j _ => (hνν j).const_mul _
  have hsum2 : Integrable (fun ω => ∑ j, M.γ j * M.ν j ω) M.μ :=
    integrable_finsetSum _ fun j _ => (hν j).const_mul _
  rw [integral_add (by fun_prop) (hsum2.const_mul _), integral_sub (by fun_prop) (hε.const_mul _),
    integral_sub (by fun_prop) (hsum1.const_mul _),
    integral_add (by fun_prop) (hεν.const_mul _),
    integral_add (integrable_const _) ((hν i).const_mul _)]
  simp only [integral_const, integral_const_mul, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun j _ => (hνν j).const_mul _,
    integral_finsetSum _ fun j _ => (hν j).const_mul _]
  simp only [integral_const_mul, hM.ε_mean, hM.ν_mean, mul_zero, Finset.sum_const_zero,
    hcov _ _ hM.ε_mean (hM.ν_mean i), fun j => hcov _ _ (hM.ν_mean j) (hM.ν_mean i)]
  simp only [hK, Market.p1, Market.H1, hL1, Market.L1i]
  ring

theorem lemma1_aux {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : ImbalPricing.Market Ω N)
    (hM : M.Standing) (d : Fin N → ℝ) :
    M.expectedDWL d = (M.α₂ - M.α₁) / 2 * ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ ∧
      ((∑ i, M.γ i * covariance M.ε (M.ν i) M.μ = 0) →
        M.expectedDWL d =
            (M.α₂ - M.α₁) / 2 * (variance M.ε M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ) ∧
          M.expectedDWL d =
            (M.α₂ - M.α₁) / 2 *
              (∑ j, ∑ i, M.γ j * M.γ i * d j * d i + variance M.ε M.μ +
                ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ)) := by
  have hprob := hM.isProb
  -- pointwise closed form of the deadweight loss (Eq. (4))
  have hcost : ∀ a b h₁ h₂ : ℝ, ImbalPricing.hcgCost a b h₁ h₂
      = a * h₁ ^ 2 / 2 + a * h₁ * h₂ + b * h₂ ^ 2 / 2 := by
    intro a b h₁ h₂
    simp only [ImbalPricing.hcgCost]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_add (f := fun _ => a * h₁) (g := fun h => b * (h - h₁))
      intervalIntegrable_const ((continuous_const.mul
        (continuous_id.sub continuous_const)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    simp only [smul_eq_mul]
    ring
  have hDWL : ∀ ω, M.DWL d ω = (M.α₂ - M.α₁) / 2 * (M.ε ω - M.L2 d ω) ^ 2 := by
    intro ω
    simp only [ImbalPricing.Market.DWL, ImbalPricing.dwl, hcost, ImbalPricing.Market.H2]
    ring
  have h1 : M.expectedDWL d = (M.α₂ - M.α₁) / 2 * ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ := by
    simp only [ImbalPricing.Market.expectedDWL, hDWL, integral_const_mul]
  refine ⟨h1, fun hcov => ?_⟩
  -- second-moment bookkeeping
  set Y : Fin N → Ω → ℝ := fun i ω => M.γ i * (M.ν i ω - d i) with hY
  have hYm : ∀ i, MemLp (Y i) 2 M.μ := fun i =>
    ((hM.ν_memLp i).sub (memLp_const (d i))).const_mul (M.γ i)
  have hL2fun : M.L2 d = fun ω => ∑ i, Y i ω := by
    funext ω; rfl
  have hL2m : MemLp (M.L2 d) 2 M.μ := by
    have := memLp_finsetSum' Finset.univ (fun i _ => hYm i)
    rw [hL2fun]; convert this using 1; funext ω; simp
  have hεm := hM.ε_memLp
  have hprod : ∀ X Z : Ω → ℝ, MemLp X 2 M.μ → MemLp Z 2 M.μ →
      ∫ ω, X ω * Z ω ∂M.μ = covariance X Z M.μ + (∫ ω, X ω ∂M.μ) * ∫ ω, Z ω ∂M.μ := by
    intro X Z hX hZ
    rw [covariance_eq_sub hX hZ]; simp [Pi.mul_apply]
  have hintL2 : ∫ ω, M.L2 d ω ∂M.μ = -∑ i, M.γ i * d i := by
    rw [hL2fun, integral_finsetSum _ (fun i _ => (hYm i).integrable one_le_two)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [integral_const_mul, integral_sub ((hM.ν_memLp i).integrable one_le_two)
      (integrable_const _), hM.ν_mean i]
    simp
  have hcovεL2 : covariance M.ε (M.L2 d) M.μ = ∑ i, M.γ i * covariance M.ε (M.ν i) M.μ := by
    rw [hL2fun, covariance_fun_sum_right hYm hεm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [covariance_const_mul_right,
      covariance_sub_const_right ((hM.ν_memLp i).integrable one_le_two)]
  have hcovL2 : covariance (M.L2 d) (M.L2 d) M.μ
      = ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ := by
    rw [hL2fun, covariance_fun_sum_fun_sum hYm hYm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hM.ν_memLp j).integrable one_le_two),
      covariance_sub_const_right ((hM.ν_memLp i).integrable one_le_two)]
    ring
  have hεε : ∫ ω, M.ε ω ^ 2 ∂M.μ = variance M.ε M.μ :=
    (variance_of_integral_eq_zero hεm.aemeasurable hM.ε_mean).symm
  have hεL2 : ∫ ω, M.ε ω * M.L2 d ω ∂M.μ = 0 := by
    rw [hprod _ _ hεm hL2m, hcovεL2, hcov, hM.ε_mean]; ring
  have hL2sq : ∫ ω, M.L2 d ω ^ 2 ∂M.μ
      = ∑ j, ∑ i, M.γ j * M.γ i * d j * d i
        + ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ := by
    simp_rw [sq]
    rw [hprod _ _ hL2m hL2m, hcovL2, hintL2, neg_mul_neg, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (γ := Fin N) (f := fun j i => M.γ j * d j * (M.γ i * d i))]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hexp : ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ
      = ∫ ω, M.ε ω ^ 2 ∂M.μ - 2 * ∫ ω, M.ε ω * M.L2 d ω ∂M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ := by
    have iεε : Integrable (fun ω => M.ε ω ^ 2) M.μ := hεm.integrable_sq
    have iLL : Integrable (fun ω => M.L2 d ω ^ 2) M.μ := hL2m.integrable_sq
    have iεL : Integrable (fun ω => M.ε ω * M.L2 d ω) M.μ := hεm.integrable_mul hL2m
    have : (fun ω => (M.ε ω - M.L2 d ω) ^ 2)
        = fun ω => M.ε ω ^ 2 - 2 * (M.ε ω * M.L2 d ω) + M.L2 d ω ^ 2 := by
      funext ω; ring
    rw [this, integral_add (f := fun ω => M.ε ω ^ 2 - 2 * (M.ε ω * M.L2 d ω)) (iεε.sub (iεL.const_mul 2)) iLL, integral_sub (f := fun ω => M.ε ω ^ 2) iεε (iεL.const_mul 2),
      integral_const_mul]
  have h2 : M.expectedDWL d = (M.α₂ - M.α₁) / 2 * (variance M.ε M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ) := by
    rw [h1, hexp, hεε, hεL2]; ring
  refine ⟨h2, ?_⟩
  rw [h2, hL2sq]; ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : ImbalPricing.Market Ω N) (hM : M.Standing) :
    M.IsNashOP 0 ∧
      (M.α₁ < M.α₂ → ∀ i, ∀ x ∈ M.offerBox, x ≠ 0 →
        M.profitOP (Function.update (0 : Fin N → ℝ) i x) i < M.profitOP 0 i) ∧
      (M.ε =ᵐ[M.μ] 0 → (∀ i, M.ν i =ᵐ[M.μ] 0) → ∀ᵐ ω ∂M.μ, M.DWL 0 ω = 0) ∧
      ((∑ i, M.γ i * covariance M.ε (M.ν i) M.μ = 0) →
        M.expectedDWL 0 =
          (M.α₂ - M.α₁) / 2 *
            (variance M.ε M.μ + ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ)) ∧
      (∀ d : Fin N → ℝ, M.expectedDWL 0 ≤ M.expectedDWL d) := by
  have hprob := hM.isProb
  -- own-offer profit at full commitment of the others: c - A x²
  have hq : ∀ i, ∀ x, M.profitOP (Function.update (0 : Fin N → ℝ) i x) i
      = M.profitOP 0 i - (M.α₂ - M.α₁) * M.γ i ^ 2 * x ^ 2 := by
    intro i x
    rw [closed_form_aux M hM, closed_form_aux M hM]
    have hs : ∑ j, M.γ j * Function.update (0 : Fin N → ℝ) i x j = M.γ i * x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      rw [Finset.sum_eq_zero fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp]
      ring
    rw [hs]
    simp only [Function.update_self, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    ring
  have hA : ∀ i, 0 ≤ (M.α₂ - M.α₁) * M.γ i ^ 2 := fun i =>
    mul_nonneg (sub_nonneg.2 hM.α₁_le_α₂) (sq_nonneg _)
  have hshare : 0 < M.share := by
    have : Nonempty (Fin N) := ⟨⟨0, hM.N_pos⟩⟩
    exact Finset.sum_pos (fun i _ => hM.γ_pos i) Finset.univ_nonempty
  have h0box : (0 : ℝ) ∈ M.offerBox := by
    refine ⟨by norm_num, ?_⟩
    rw [sub_nonneg, le_div_iff₀ hshare, one_mul]
    exact hM.share_le_one
  -- pointwise DWL
  have hcost : ∀ a b h₁ h₂ : ℝ, ImbalPricing.hcgCost a b h₁ h₂
      = a * h₁ ^ 2 / 2 + a * h₁ * h₂ + b * h₂ ^ 2 / 2 := by
    intro a b h₁ h₂
    simp only [ImbalPricing.hcgCost]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_add (f := fun _ => a * h₁) (g := fun h => b * (h - h₁))
      intervalIntegrable_const ((continuous_const.mul
        (continuous_id.sub continuous_const)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    simp only [smul_eq_mul]
    ring
  have hDWL : ∀ d ω, M.DWL d ω = (M.α₂ - M.α₁) / 2 * (M.ε ω - M.L2 d ω) ^ 2 := by
    intro d ω
    simp only [ImbalPricing.Market.DWL, ImbalPricing.dwl, hcost, ImbalPricing.Market.H2]
    ring
  have hL20 : ∀ ω, M.L2 0 ω = ∑ i, M.γ i * M.ν i ω := by
    intro ω; simp [ImbalPricing.Market.L2, ImbalPricing.Market.L2i]
  refine ⟨⟨fun _ => h0box, fun i x _ => ?_⟩, fun hlt i x _ hx => ?_, fun hε hν => ?_,
    fun hcov => ?_, fun d => ?_⟩
  · show M.profitOP (Function.update 0 i x) i ≤ M.profitOP 0 i
    rw [hq i x]
    linarith [mul_nonneg (hA i) (sq_nonneg x)]
  · rw [hq i x]
    have : 0 < (M.α₂ - M.α₁) * M.γ i ^ 2 * x ^ 2 :=
      mul_pos (mul_pos (sub_pos.2 hlt) (pow_pos (hM.γ_pos i) 2))
        (lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx)))
    linarith
  · have hall : ∀ᵐ ω ∂M.μ, ∀ i, M.ν i ω = 0 := ae_all_iff.2 hν
    filter_upwards [hε, hall] with ω h1 h2
    rw [hDWL, hL20]
    simp [h1, h2]
  · rw [((lemma1_aux M hM 0).2 hcov).2]
    simp
  · -- E[(ε − L₂(d))²] = E[(ε − L₂(0))²] + D², D = ∑ γ d
    set D := ∑ j, M.γ j * d j with hD
    set X : Ω → ℝ := fun ω => M.ε ω - M.L2 0 ω with hX
    have hL2d : ∀ ω, M.L2 d ω = M.L2 0 ω - D := by
      intro ω
      simp only [ImbalPricing.Market.L2, ImbalPricing.Market.L2i, hD, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.zero_apply]; ring
    have hνm : ∀ i, MemLp (fun ω => M.γ i * M.ν i ω) 2 M.μ := fun i =>
      (hM.ν_memLp i).const_mul _
    have hL2m : MemLp (M.L2 0) 2 M.μ := by
      have := memLp_finsetSum' Finset.univ (fun i _ => hνm i)
      convert this using 1; funext ω; simp [hL20]
    have hXm : MemLp X 2 M.μ := hM.ε_memLp.sub hL2m
    have hXi : Integrable X M.μ := hXm.integrable one_le_two
    have hXmean : ∫ ω, X ω ∂M.μ = 0 := by
      have hL2i : ∫ ω, M.L2 0 ω ∂M.μ = 0 := by
        simp_rw [hL20]
        rw [integral_finsetSum _ (fun i _ => ((hνm i).integrable one_le_two))]
        simp [integral_const_mul, hM.ν_mean]
      rw [hX, integral_sub (hM.ε_memLp.integrable one_le_two) (hL2m.integrable one_le_two),
        hM.ε_mean, hL2i, sub_zero]
    have hint : ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ = ∫ ω, X ω ^ 2 ∂M.μ + D ^ 2 := by
      have : (fun ω => (M.ε ω - M.L2 d ω) ^ 2)
          = fun ω => X ω ^ 2 + (2 * D) * X ω + D ^ 2 := by
        funext ω; rw [hL2d, hX]; ring
      rw [this, integral_add (f := fun ω => X ω ^ 2 + 2 * D * X ω) (hXm.integrable_sq.add (hXi.const_mul _)) (integrable_const _),
        integral_add (f := fun ω => X ω ^ 2) hXm.integrable_sq (hXi.const_mul _), integral_const_mul, hXmean]
      simp
    have h0 : ∫ ω, (M.ε ω - M.L2 0 ω) ^ 2 ∂M.μ = ∫ ω, X ω ^ 2 ∂M.μ := rfl
    simp only [ImbalPricing.Market.expectedDWL, hDWL, integral_const_mul]
    rw [hint, h0]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg D])
      (div_nonneg (sub_nonneg.2 hM.α₁_le_α₂) zero_le_two)
