-- Prove2me | Definitions.hex_09.hex_ff.Def_ImpulseGames_IG_C2
-- name    : ImpulseGames_IG_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:32:46.663725+00:00
-- url     : https://prove2.me/theorems/09ffeb42-c69f-51b4-b0c1-5bbe3b4efdba
-- title:
--   Impulse games: Itô increment moments between stopping times
-- statement:
--   Itô-calculus infrastructure (part 2) for the verification theorem of nonzero-sum impulse games: moment properties of the stopped martingale increment $\Delta M = \int_\alpha^\beta \sigma(Y_s)\,dW_s$ of a diffusion $dY = b(Y)\,dt + \sigma(Y)\,dW$ between stopping times $\alpha \le \beta \le T$, when $\sigma$ is bounded along the path. For $A \in \mathcal F_\alpha$ and a bounded $\mathcal F_\alpha$-measurable $g$:
--
--   1. every coordinate of $1_A \Delta M$ is in $L^4$;
--   2. $\mathbb E[g\,1_A\,\Delta M_p] = 0$;
--   3. $\mathbb E[g\,1_A\,\Delta M_p \Delta M_{p'}] = \mathbb E\bigl[g\,1_A \int_\alpha^\beta \sum_q \sigma_{pq}\sigma_{p'q}(Y_s)\,ds\bigr]$;
--   4. if $s_0 \le \alpha \le \beta \le s_0+h$, then $\mathbb E[(1_A\Delta M_p)^4] \le 6k^4C^4h^2$.
--
--   These properties are the martingale ingredients of Dynkin's formula between stopping times. They are derived from the dyadic step-sum definition of the Itô integral by convergence in probability together with Vitali and Fatou arguments.
--
--   **Formalization Note** Imports Def_ImpulseGames_IG_C1.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, arXiv:1605.00039v4, proof of Theorem 3.3 (Itô/Dynkin formula); supporting infrastructure

import Definitions.hex_bc.hex_a0.Def_ImpulseGames_IG_C1

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

noncomputable def driftInt (b : State d → State d) (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (s : ℝ≥0) (ω : Ω) (p : Fin d) : ℝ :=
  ∫ u in (0 : ℝ)..(s : ℝ), if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0

noncomputable def mart (b : State d → State d) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (Y : ℝ≥0 → Ω → State d) (s : ℝ≥0) (ω : Ω) (p : Fin d) : ℝ :=
  Y s ω p - ζ ω p - driftInt b τ Y s ω p

end IG

namespace IG.Ito3
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

lemma ennreal_tendsto_zero_of_real {u : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal η) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨0, fun n _ => htop ▸ le_top⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε.toReal (ENNReal.toReal_pos hε.ne' htop))
    exact ⟨N, fun n hn => (hN n hn).trans (ENNReal.ofReal_toReal htop).le⟩

lemma tim_iff_abs {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoInMeasure P f atTop g ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |f n ω - g ω|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  simp only [Real.dist_eq]

lemma tim_add {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} (hf : TendstoInMeasure P f atTop F)
    (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun ω => F ω + G ω) := by
  rw [tim_iff_abs] at *
  intro ε hε
  have h := (hf (ε / 2) (by linarith)).add (hg (ε / 2) (by linarith))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  have h1 := abs_add_le (f n ω - F ω) (g n ω - G ω)
  have h2 : f n ω + g n ω - (F ω + G ω) = (f n ω - F ω) + (g n ω - G ω) := by ring
  rw [h2] at hω
  linarith [hc.1, hc.2]

lemma tim_neg {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (hf : TendstoInMeasure P f atTop F) :
    TendstoInMeasure P (fun n ω => -f n ω) atTop (fun ω => -F ω) := by
  rw [tim_iff_abs] at *
  intro ε hε
  refine (hf ε hε).congr (fun n => ?_)
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  rw [show -f n ω - -F ω = -(f n ω - F ω) by ring, abs_neg]

lemma tim_sub {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} (hf : TendstoInMeasure P f atTop F)
    (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => f n ω - g n ω) atTop (fun ω => F ω - G ω) := by
  have := tim_add hf (tim_neg hg)
  simpa [sub_eq_add_neg] using this

lemma tim_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Ω → ℝ} {F : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (F i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun ω => ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro ε hε; simp [edist_self, not_le.2 hε]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tim_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tim_mono_zero {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop (fun _ => 0))
    (hfg : ∀ n ω, |f n ω| ≤ |g n ω|) : TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tim_iff_abs] at *
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  exact hω.trans (hfg n ω)

lemma tim_zero_of_lenglart {S Q : ℕ → Ω → ℝ}
    (hL : ∀ n ε δ, 0 < ε → 0 < δ →
      P {ω | ε ≤ |S n ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ ≤ Q n ω})
    (hQ : TendstoInMeasure P Q atTop (fun _ => 0)) :
    TendstoInMeasure P S atTop (fun _ => 0) := by
  rw [tim_iff_abs] at *
  intro ε hε
  apply ennreal_tendsto_zero_of_real
  intro η hη
  have hδ : 0 < η / 2 * ε ^ 2 := by positivity
  have hQ' := hQ _ hδ
  have hev : ∀ᶠ n in atTop, P {ω | η / 2 * ε ^ 2 ≤ |Q n ω - 0|} ≤ ENNReal.ofReal (η / 2) :=
    (ENNReal.tendsto_atTop_zero.1 hQ') _ (by simp; linarith) |> fun ⟨N, hN⟩ =>
      eventually_atTop.2 ⟨N, hN⟩
  filter_upwards [hev] with n hn
  simp only [sub_zero]
  calc P {ω | ε ≤ |S n ω|} ≤ ENNReal.ofReal (η / 2 * ε ^ 2 / ε ^ 2) + P {ω | η / 2 * ε ^ 2 ≤ Q n ω} := hL n ε _ hε hδ
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [mul_div_assoc, div_self (by positivity), mul_one]
        · refine (measure_mono ?_).trans hn
          intro ω hω
          simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          exact hω.trans (le_abs_self _)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

lemma abs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
  nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]

lemma integrable_of_sq [IsFiniteMeasure P] {F : Ω → ℝ} (hF : AEStronglyMeasurable F P)
    (h2 : Integrable (fun ω => F ω ^ 2) P) : Integrable F P :=
  Integrable.mono' (h2.add (integrable_const 1)) hF
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_le_sq_add_one (F ω))

lemma vitali_core [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, StronglyMeasurable (F n)) (hG : StronglyMeasurable G)
    (hconv : TendstoInMeasure P F atTop G) (K : ℝ)
    (hF2 : ∀ n, Integrable (fun ω => F n ω ^ 2) P) (hK : ∀ n, ∫ ω, F n ω ^ 2 ∂P ≤ K)
    (hG2 : Integrable (fun ω => G ω ^ 2) P) :
    Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
  have hFi : ∀ n, Integrable (F n) P := fun n => integrable_of_sq (hF n).aestronglyMeasurable (hF2 n)
  have hGi : Integrable G P := integrable_of_sq hG.aestronglyMeasurable hG2
  set K' : ℝ := 2 * max K 0 + 2 * ∫ ω, G ω ^ 2 ∂P + 1 with hK'
  have hG2nn : 0 ≤ ∫ ω, G ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hK'pos : 0 < K' := by have := le_max_right K 0; linarith
  rw [Metric.tendsto_atTop]
  intro e he
  set η : ℝ := e / 4 with hη
  have hηpos : 0 < η := by positivity
  set L : ℝ := K' / η with hL
  have hLpos : 0 < L := by positivity
  have hmeas := (tendstoInMeasure_iff_measureReal_dist.1 hconv) η hηpos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hmeas) (η / L) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hNn
  set S : Set Ω := {x | η ≤ dist (F n x) (G x)} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const ((hF n).measurable.dist hG.measurable)

  have hpt : ∀ ω, |F n ω - G ω| ≤
      η + L * S.indicator (fun _ => (1 : ℝ)) ω + (F n ω - G ω) ^ 2 / L := by
    intro ω
    set x := F n ω - G ω
    by_cases h1 : |x| < η
    · have : 0 ≤ L * S.indicator (fun _ => (1 : ℝ)) ω :=
        mul_nonneg hLpos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      have : 0 ≤ x ^ 2 / L := by positivity
      linarith
    · push Not at h1
      have hmem : ω ∈ S := by simp only [hS, Set.mem_ofPred_eq, Real.dist_eq]; exact h1
      rw [Set.indicator_of_mem hmem, mul_one]
      by_cases h2 : |x| ≤ L
      · have : 0 ≤ x ^ 2 / L := by positivity
        linarith
      · push Not at h2
        have : |x| ≤ x ^ 2 / L := by
          rw [le_div_iff₀ hLpos, ← sq_abs]; nlinarith
        linarith
  have hDi : Integrable (fun ω => F n ω - G ω) P := (hFi n).sub hGi
  have hD2i : Integrable (fun ω => (F n ω - G ω) ^ 2) P := by
    refine Integrable.mono' (((hF2 n).const_mul 2).add (hG2.const_mul 2))
      (show AEStronglyMeasurable (fun ω => (F n ω - G ω) ^ 2) P from
        (((hF n).sub hG).pow 2).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (F n ω + G ω)]
  have hD2 : ∫ ω, (F n ω - G ω) ^ 2 ∂P ≤ K' - 1 := by
    calc ∫ ω, (F n ω - G ω) ^ 2 ∂P ≤ ∫ ω, (2 * F n ω ^ 2 + 2 * G ω ^ 2) ∂P := by
          refine integral_mono hD2i (((hF2 n).const_mul 2).add (hG2.const_mul 2)) fun ω => ?_
          nlinarith [sq_nonneg (F n ω + G ω)]
      _ = 2 * ∫ ω, F n ω ^ 2 ∂P + 2 * ∫ ω, G ω ^ 2 ∂P := by
          rw [integral_add ((hF2 n).const_mul 2) (hG2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ K' - 1 := by have := hK n; have := le_max_left K 0; rw [hK']; linarith
  rw [Real.dist_eq, ← integral_sub (hFi n) hGi]
  have hind : Integrable (S.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hSm
  calc |∫ ω, (F n ω - G ω) ∂P| ≤ ∫ ω, |F n ω - G ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (η + L * S.indicator (fun _ => (1 : ℝ)) ω + (F n ω - G ω) ^ 2 / L) ∂P :=
        integral_mono hDi.abs (((integrable_const η).add (hind.const_mul L)).add
          (hD2i.div_const L)) hpt
    _ = η + L * P.real S + (∫ ω, (F n ω - G ω) ^ 2 ∂P) / L := by
        rw [integral_add (f := fun ω => η + L * S.indicator (fun _ => (1 : ℝ)) ω)
          (g := fun ω => (F n ω - G ω) ^ 2 / L)
          ((integrable_const η).add (hind.const_mul L)) (hD2i.div_const L),
          integral_add (f := fun _ => η) (g := fun ω => L * S.indicator (fun _ => (1 : ℝ)) ω)
          (integrable_const η) (hind.const_mul L), integral_const_mul,
          integral_div, integral_const, integral_indicator_const (1 : ℝ) hSm]
        simp [hη]
        exact integral_div L _
    _ < e := by
        have h1 : L * P.real S < η := by
          calc L * P.real S < L * (η / L) := by gcongr
            _ = η := by field_simp
        have h2 : (∫ ω, (F n ω - G ω) ^ 2 ∂P) / L ≤ η := by
          rw [div_le_iff₀ hLpos, hL, mul_div_cancel₀ _ hηpos.ne']; linarith
        linarith

lemma vitali [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P) (hG : AEStronglyMeasurable G P)
    (hconv : TendstoInMeasure P F atTop G) (K : ℝ)
    (hF2 : ∀ n, Integrable (fun ω => F n ω ^ 2) P) (hK : ∀ n, ∫ ω, F n ω ^ 2 ∂P ≤ K)
    (hG2 : Integrable (fun ω => G ω ^ 2) P) :
    Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
  have eF : ∀ n, F n =ᵐ[P] (hF n).mk := fun n => (hF n).ae_eq_mk
  have eG : G =ᵐ[P] hG.mk := hG.ae_eq_mk
  have eF2 : ∀ n, (fun ω => F n ω ^ 2) =ᵐ[P] (fun ω => AEStronglyMeasurable.mk (F n) (hF n) ω ^ 2) := fun n =>
    (eF n).mono fun ω h => congrArg (· ^ 2) h
  have eG2 : (fun ω => G ω ^ 2) =ᵐ[P] (fun ω => AEStronglyMeasurable.mk G hG ω ^ 2) :=
    eG.mono fun ω h => congrArg (· ^ 2) h
  have h := vitali_core (F := fun n => (hF n).mk) (G := hG.mk)
    (fun n => (hF n).stronglyMeasurable_mk) hG.stronglyMeasurable_mk
    (hconv.congr eF eG) K (fun n => (hF2 n).congr (eF2 n))
    (fun n => by rw [← integral_congr_ae (eF2 n)]; exact hK n) (hG2.congr eG2)
  rw [integral_congr_ae eG]
  exact h.congr fun n => (integral_congr_ae (eF n)).symm

lemma fatou4 [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hconv : TendstoInMeasure P F atTop G) (B : ℕ → ℝ) (B₀ : ℝ) (hB : Tendsto B atTop (𝓝 B₀))
    (hF4 : ∀ n, Integrable (fun ω => F n ω ^ 4) P) (hFB : ∀ n, ∫ ω, F n ω ^ 4 ∂P ≤ B n) :
    MemLp G 4 P ∧ ∫ ω, G ω ^ 4 ∂P ≤ B₀ := by
  have hG : AEStronglyMeasurable G P := hconv.aestronglyMeasurable hF
  obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
  have hB0 : 0 ≤ B₀ := ge_of_tendsto' hB fun n =>
    (integral_nonneg fun ω => by positivity).trans (hFB n)
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal (x ^ 4) :=
    ENNReal.continuous_ofReal.comp (continuous_pow 4)
  have hlin : ∫⁻ ω, ENNReal.ofReal (G ω ^ 4) ∂P ≤ ENNReal.ofReal B₀ := by
    calc ∫⁻ ω, ENNReal.ofReal (G ω ^ 4) ∂P
        = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (F (ns i) ω ^ 4)) atTop ∂P := by
          refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
          exact ((hcont.tendsto _).comp hω).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (F (ns i) ω ^ 4) ∂P) atTop :=
          lintegral_liminf_le' fun i => ((hF _).aemeasurable.pow_const 4).ennreal_ofReal
      _ ≤ liminf (fun i => ENNReal.ofReal (B (ns i))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hF4 _)
            (ae_of_all _ fun ω => by positivity)]
          exact ENNReal.ofReal_le_ofReal (hFB _)
      _ = ENNReal.ofReal B₀ :=
          ((ENNReal.continuous_ofReal.tendsto _).comp (hB.comp hns.tendsto_atTop)).liminf_eq
  have henorm : ∀ ω, ‖G ω‖ₑ ^ (4 : ℝ≥0∞).toReal = ENNReal.ofReal (G ω ^ 4) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  refine ⟨⟨hG, ?_⟩, ?_⟩
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp_rw [henorm]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => G ω ^ 4)
      (ae_of_all _ fun ω => by simp only [Pi.zero_apply]; positivity)
      (show AEStronglyMeasurable (fun ω => G ω ^ 4) P from hG.pow 4)]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hlin

noncomputable def grid (T : ℝ≥0) (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) * T / (2 : ℝ≥0) ^ n

lemma grid_coe (T : ℝ≥0) (n j : ℕ) : ((grid T n j : ℝ≥0) : ℝ) = (j : ℝ) * T / 2 ^ n := by
  simp [grid]

lemma grid_succ_coe (T : ℝ≥0) (n j : ℕ) :
    (((j : ℝ≥0) + 1) * T / (2 : ℝ≥0) ^ n : ℝ≥0) = grid T n (j + 1) := by
  simp [grid]

lemma grid_lt_grid_iff {T : ℝ≥0} (hT : 0 < T) {n K : ℕ} (hnK : K ≤ n) (j i : ℕ) :
    grid T n j < grid T K i ↔ j < i * 2 ^ (n - K) := by
  rw [← NNReal.coe_lt_coe, grid_coe, grid_coe]
  have hT' : (0 : ℝ) < T := hT
  have h2 : (2 : ℝ) ^ n = 2 ^ K * 2 ^ (n - K) := by rw [← pow_add, Nat.add_sub_cancel' hnK]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), h2]
  have e1 : (j : ℝ) * T * 2 ^ K = j * (T * 2 ^ K) := by ring
  have e2 : (i : ℝ) * T * (2 ^ K * 2 ^ (n - K)) = (i * 2 ^ (n - K)) * (T * 2 ^ K) := by ring
  rw [e1, e2, mul_lt_mul_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

lemma exists_cell {T : ℝ≥0} (hT : 0 < T) (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huT : u ≤ T) :
    ∃ j : ℕ, j < 2 ^ n ∧ (j : ℝ) * T / 2 ^ n < u ∧ u ≤ ((j : ℝ) + 1) * T / 2 ^ n := by
  have hT' : (0 : ℝ) < T := hT
  set x : ℝ := u * 2 ^ n / T with hx
  have hx0 : 0 < x := by positivity
  have hxle : x ≤ 2 ^ n := by
    rw [hx, div_le_iff₀ hT']; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n]
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  refine ⟨⌈x⌉₊ - 1, ?_, ?_, ?_⟩
  · have : ⌈x⌉₊ ≤ 2 ^ n := Nat.ceil_le.2 (by exact_mod_cast hxle)
    omega
  · have h1 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
      rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hx0.le]
    rw [div_lt_iff₀ (by positivity)]
    rw [hx, lt_div_iff₀ hT'] at h1; linarith
  · have h1 : x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil x]
    rw [le_div_iff₀ (by positivity)]
    rw [hx, div_le_iff₀ hT'] at h1; linarith

lemma stepSum_add (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (f g : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun j ω => f j ω + g j ω) ω =
      EthierKurtz.itoStepSum W t n f ω + EthierKurtz.itoStepSum W t n g ω := by
  simp only [EthierKurtz.itoStepSum, add_mul, Finset.sum_add_distrib]

lemma stepSum_sub (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (f g : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun j ω => f j ω - g j ω) ω =
      EthierKurtz.itoStepSum W t n f ω - EthierKurtz.itoStepSum W t n g ω := by
  simp only [EthierKurtz.itoStepSum, sub_mul, Finset.sum_sub_distrib]

lemma stepSum_mul_left (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : Ω → ℝ) (f : ℕ → Ω → ℝ)
    (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun j ω => c ω * f j ω) ω =
      c ω * EthierKurtz.itoStepSum W t n f ω := by
  simp only [EthierKurtz.itoStepSum, Finset.mul_sum, mul_assoc]

lemma stepSum_indicator (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (B : Set Ω)
    (f : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun j => B.indicator (f j)) ω =
      B.indicator (EthierKurtz.itoStepSum W t n f) ω := by
  by_cases h : ω ∈ B
  · simp [EthierKurtz.itoStepSum, Set.indicator_of_mem h]
  · simp [EthierKurtz.itoStepSum, Set.indicator_of_notMem h]

lemma stepSum_congr (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (f g : ℕ → Ω → ℝ) (ω : Ω)
    (h : ∀ j, j < 2 ^ n → f j ω = g j ω) :
    EthierKurtz.itoStepSum W t n f ω = EthierKurtz.itoStepSum W t n g ω := by
  unfold EthierKurtz.itoStepSum
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

lemma stepSum_measurable {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (t : ℝ≥0) (n : ℕ)
    {f : ℕ → Ω → ℝ} (hf : ∀ j, j < 2 ^ n → Measurable (f j)) :
    Measurable (EthierKurtz.itoStepSum W t n f) := by
  unfold EthierKurtz.itoStepSum
  refine Finset.measurable_sum _ fun j hj => ?_
  exact (hf j (Finset.mem_range.1 hj)).mul ((hW _).sub (hW _))

variable {𝔽 : Filtration ℝ≥0 m}

lemma coe_set_eq (α : Ω → ℝ≥0) (s : ℝ≥0) :
    {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {ω | α ω ≤ s} :=
  Set.ext fun _ => WithTop.coe_le_coe

lemma measurableSet_stop_le {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0))) (s : ℝ≥0) :
    MeasurableSet[𝔽 s] {ω | α ω ≤ s} := by
  rw [← coe_set_eq]; exact hα s

lemma measurableSet_stop_gt {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0))) (s : ℝ≥0) :
    MeasurableSet[𝔽 s] {ω | s < α ω} := by
  have e : {ω | s < α ω} = {ω | α ω ≤ s}ᶜ := by ext ω; simp
  rw [e]; exact (measurableSet_stop_le hα s).compl

lemma measurableSet_stop_inter {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hα.measurableSpace] A) (s : ℝ≥0) :
    MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}) := by
  rw [← coe_set_eq]; exact hA.2 s

lemma measurable_ite_stop {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    {f : Ω → ℝ} (hf : Measurable[hα.measurableSpace] f) (s : ℝ≥0) :
    Measurable[𝔽 s] (fun ω => if α ω ≤ s then f ω else 0) := by
  intro U hU
  have hset : (fun ω => if α ω ≤ s then f ω else 0) ⁻¹' U =
      (f ⁻¹' U ∩ {ω | α ω ≤ s}) ∪ ({ω | α ω ≤ s}ᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' U) := by
    ext ω
    by_cases h : α ω ≤ s <;> simp [h]
  rw [hset]
  have h1 : MeasurableSet[𝔽 s] (f ⁻¹' U ∩ {ω | α ω ≤ s}) := by
    have := (hf hU).2 s
    rwa [coe_set_eq] at this
  exact h1.union ((measurableSet_stop_le hα s).compl.inter (measurable_const hU))

lemma stop_measurable_le {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0))) :
    Measurable α := by
  refine measurable_of_Iic fun s => ?_
  have := (measurableSet_stop_le hα s)
  exact 𝔽.le s _ this

lemma stop_space_le {α : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0))) :
    hα.measurableSpace ≤ m :=
  hα.measurableSpace_le

noncomputable def cidx (T : ℝ≥0) (K : ℕ) (γ : Ω → ℝ≥0) (ω : Ω) : ℕ :=
  ⌈(γ ω : ℝ) * 2 ^ K / T⌉₊

noncomputable def ceilT (T : ℝ≥0) (K : ℕ) (γ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  grid T K (cidx T K γ ω)

lemma le_ceilT {T : ℝ≥0} (hT : 0 < T) (K : ℕ) (γ : Ω → ℝ≥0) (ω : Ω) :
    γ ω ≤ ceilT T K γ ω := by
  have hT' : (0 : ℝ) < T := hT
  rw [← NNReal.coe_le_coe, ceilT, grid_coe, le_div_iff₀ (by positivity)]
  have h := Nat.le_ceil ((γ ω : ℝ) * 2 ^ K / T)
  rw [div_le_iff₀ hT'] at h
  unfold cidx; linarith

lemma ceilT_lt {T : ℝ≥0} (hT : 0 < T) (K : ℕ) (γ : Ω → ℝ≥0) (ω : Ω) :
    (ceilT T K γ ω : ℝ) < γ ω + T / 2 ^ K := by
  have hT' : (0 : ℝ) < T := hT
  rw [ceilT, grid_coe]
  have h := Nat.ceil_lt_add_one (show 0 ≤ (γ ω : ℝ) * 2 ^ K / T by positivity)
  have e : (γ ω : ℝ) + T / 2 ^ K = ((γ ω : ℝ) * 2 ^ K / T + 1) * T / 2 ^ K := by
    field_simp
  rw [e]
  unfold cidx
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hT') (by positivity)

lemma cidx_le {T : ℝ≥0} (hT : 0 < T) (K : ℕ) (γ : Ω → ℝ≥0) (ω : Ω) (hγ : γ ω ≤ T) :
    cidx T K γ ω ≤ 2 ^ K := by
  have hT' : (0 : ℝ) < T := hT
  unfold cidx
  rw [Nat.ceil_le, div_le_iff₀ hT']
  have : (γ ω : ℝ) ≤ T := hγ
  push_cast
  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) K]

lemma ceilT_isStoppingTime {T : ℝ≥0} (hT : 0 < T) (K : ℕ) {γ : Ω → ℝ≥0}
    (hγ : IsStoppingTime 𝔽 (fun ω => ((γ ω : ℝ≥0) : WithTop ℝ≥0))) :
    IsStoppingTime 𝔽 (fun ω => ((ceilT T K γ ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro s
  have hT' : (0 : ℝ) < T := hT
  show MeasurableSet[𝔽 s] {ω | ((ceilT T K γ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
  rw [coe_set_eq]
  set i := ⌊(s : ℝ) * 2 ^ K / T⌋₊ with hi
  have e : {ω | ceilT T K γ ω ≤ s} = {ω | γ ω ≤ grid T K i} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ceilT, grid_coe, grid_coe,
      div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    have h1 : ((cidx T K γ ω : ℕ) : ℝ) * T ≤ s * 2 ^ K ↔ cidx T K γ ω ≤ i := by
      rw [hi, Nat.le_floor_iff (by positivity), le_div_iff₀ hT']
    rw [h1]
    unfold cidx
    rw [Nat.ceil_le, div_le_iff₀ hT']
  rw [e]
  have hle : grid T K i ≤ s := by
    rw [← NNReal.coe_le_coe, grid_coe, div_le_iff₀ (by positivity)]
    have := Nat.floor_le (show 0 ≤ (s : ℝ) * 2 ^ K / T by positivity)
    rw [← hi, le_div_iff₀ hT'] at this
    linarith
  exact 𝔽.mono hle _ (measurableSet_stop_le hγ _)

lemma measurable_cidx {T : ℝ≥0} (K : ℕ) {γ : Ω → ℝ≥0} (hγ : Measurable γ) :
    Measurable (cidx T K γ) := by
  unfold cidx
  exact (((measurable_coe_nnreal_real.comp hγ).mul_const _).div_const _).nat_ceil

lemma local_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → E)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeas : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (γ : Ω → ℝ≥0) (hγ : Measurable γ) (L : ℝ≥0) :
    ∃ X : Ω → ℝ, Measurable X ∧ ∀ ω, τ ω ≤ γ ω → ∀ u : ℝ≥0, γ ω ≤ u → u ≤ γ ω + L →
      ‖Y u ω‖ ≤ X ω := by
  classical
  let Z : ℚ → Ω → E := fun r ω =>
    if τ ω ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) then Y (r : ℝ).toNNReal ω else 0
  let X' : Ω → ℝ≥0∞ := fun ω => ⨆ r : ℚ,
    if (γ ω : ℝ) ≤ r ∧ (r : ℝ) ≤ γ ω + L + 1 then ‖Z r ω‖ₑ else 0
  have hγr : Measurable fun ω => (γ ω : ℝ) := measurable_coe_nnreal_real.comp hγ
  have hX' : Measurable X' := by
    refine Measurable.iSup fun r => Measurable.ite ?_ (hmeas _).enorm measurable_const
    exact (measurableSet_le hγr measurable_const).inter
      (measurableSet_le measurable_const ((hγr.add_const _).add_const _))
  refine ⟨fun ω => (X' ω).toReal, hX'.ennreal_toReal, ?_⟩
  intro ω hτγ u hγu huL
  have hsub : Set.Icc (γ ω) (γ ω + L + 1) ⊆ {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)} := fun s hs =>
    hτγ.trans (by exact_mod_cast hs.1)
  obtain ⟨R, hR⟩ := (isCompact_Icc).exists_bound_of_continuousOn ((hcont ω).mono hsub)
  have hZ : ∀ r : ℚ, (γ ω : ℝ) ≤ r → (r : ℝ) ≤ γ ω + L + 1 →
      (r : ℝ).toNNReal ∈ Set.Icc (γ ω) (γ ω + L + 1) ∧ Z r ω = Y (r : ℝ).toNNReal ω := by
    intro r h1 h2
    have hr0 : (0 : ℝ) ≤ r := le_trans (NNReal.coe_nonneg _) h1
    have hmem : (r : ℝ).toNNReal ∈ Set.Icc (γ ω) (γ ω + L + 1) := by
      constructor
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact h1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; push_cast; exact h2
    exact ⟨hmem, if_pos (hsub hmem)⟩
  have hfin : X' ω ≤ ENNReal.ofReal R := by
    refine iSup_le fun r => ?_
    split_ifs with hr
    · obtain ⟨hmem, hz⟩ := hZ r hr.1 hr.2
      rw [hz, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hR _ hmem)
    · exact zero_le
  have hex : ∀ N : ℕ, ∃ r : ℚ, (u : ℝ) < r ∧ (r : ℝ) < u + 1 / ((N : ℝ) + 1) := fun N =>
    exists_rat_btwn (by have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
                        linarith)
  choose r hr1 hr2 using hex
  have hlim : Tendsto (fun N => ((r N : ℝ)).toNNReal) atTop (𝓝 u) := by
    have h1 : Tendsto (fun N => (r N : ℝ)) atTop (𝓝 (u : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun N => (hr1 N).le) (fun N => (hr2 N).le)
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (u : ℝ)
    have := (continuous_real_toNNReal.tendsto _).comp h1
    simpa [Function.comp_def] using this
  have hτu : τ ω ≤ (u : ℝ≥0∞) := hτγ.trans (by exact_mod_cast hγu)
  have hin : ∀ N, ((r N : ℝ)).toNNReal ∈ {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)} := by
    intro N
    have : u ≤ ((r N : ℝ)).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg u).trans (hr1 N).le)]
      exact (hr1 N).le
    exact hτu.trans (by exact_mod_cast this)
  have hY : Tendsto (fun N => Y ((r N : ℝ)).toNNReal ω) atTop (𝓝 (Y u ω)) :=
    ((hcont ω) u hτu).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hin⟩)
  have hle : ∀ N, ‖Y ((r N : ℝ)).toNNReal ω‖ₑ ≤ X' ω := by
    intro N
    have h1 : (γ ω : ℝ) ≤ r N := (show (γ ω : ℝ) ≤ u from hγu).trans (hr1 N).le
    have h2 : (r N : ℝ) ≤ γ ω + L + 1 := by
      have : 1 / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      have hu : (u : ℝ) ≤ γ ω + L := by exact_mod_cast huL
      linarith [hr2 N]
    obtain ⟨-, hz⟩ := hZ (r N) h1 h2
    refine le_trans ?_ (le_iSup _ (r N))
    rw [if_pos ⟨h1, h2⟩, hz]
  have hfinal : ‖Y u ω‖ₑ ≤ X' ω :=
    le_of_tendsto' ((continuous_enorm.tendsto _).comp hY) hle
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin) hfinal

lemma ind_eq {E : Type*} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → E) (ω : Ω) (hτ : τ ω ≠ ⊤)
    (f : E → ℝ) :
    (fun u : ℝ => if τ ω < ENNReal.ofReal u then f (Y u.toNNReal ω) else 0) =
      (Set.Ioi (τ ω).toReal).indicator (fun u => f (Y u.toNNReal ω)) := by
  ext u
  simp only [Set.indicator, Set.mem_Ioi, ENNReal.lt_ofReal_iff_toReal_lt hτ]

lemma ind_contOn {E : Type*} [TopologicalSpace E] (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → E) (ω : Ω)
    (hτ : τ ω ≠ ⊤)
    (hc : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : E → ℝ) (hf : Continuous f) :
    ContinuousOn (fun u : ℝ => f (Y u.toNNReal ω)) (Set.Ici (τ ω).toReal) := by
  refine hf.comp_continuousOn (hc.comp continuous_real_toNNReal.continuousOn fun u hu => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← ENNReal.ofReal_toReal hτ]
  exact ENNReal.ofReal_le_ofReal hu

lemma ind_aesm {E : Type*} [TopologicalSpace E] (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → E) (ω : Ω)
    (hc : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : E → ℝ) (hf : Continuous f) (μ : Measure ℝ) :
    AEStronglyMeasurable
      (fun u : ℝ => if τ ω < ENNReal.ofReal u then f (Y u.toNNReal ω) else 0) μ := by
  by_cases hτ : τ ω = ⊤
  · have : (fun u : ℝ => if τ ω < ENNReal.ofReal u then f (Y u.toNNReal ω) else 0) =
        fun _ => 0 := by ext u; simp [hτ]
    rw [this]; exact aestronglyMeasurable_const
  rw [ind_eq τ Y ω hτ f, aestronglyMeasurable_indicator_iff measurableSet_Ioi]
  exact ((ind_contOn τ Y ω hτ hc f hf).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi

lemma ind_intervalIntegrable {E : Type*} [TopologicalSpace E] (τ : Ω → ℝ≥0∞)
    (Y : ℝ≥0 → Ω → E) (ω : Ω)
    (hc : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : E → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => if τ ω < ENNReal.ofReal u then f (Y u.toNNReal ω) else 0) volume a b := by
  by_cases hτ : τ ω = ⊤
  · have : (fun u : ℝ => if τ ω < ENNReal.ofReal u then f (Y u.toNNReal ω) else 0) =
        fun _ => 0 := by ext u; simp [hτ]
    rw [this]; exact intervalIntegrable_const
  rw [ind_eq τ Y ω hτ f]
  refine IntegrableOn.intervalIntegrable ?_
  set r := (τ ω).toReal
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  have hsub : Set.Ioi r ∩ Set.uIcc a b ⊆ Set.Icc r (max a b) := by
    intro u hu
    exact ⟨hu.1.le, hu.2.2⟩
  exact ((ind_contOn τ Y ω hτ hc f hf).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
    hsub

def clip (C x : ℝ) : ℝ := max (-C) (min C x)

lemma abs_clip_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clip C x| ≤ C := by
  unfold clip; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clip_sub_le {C : ℝ} (x h : ℝ) (hh : |h| ≤ C) : |clip C x - h| ≤ |x - h| := by
  unfold clip
  rw [abs_le] at hh
  rcases le_total C x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h1]
    rcases le_total x (-C) with h2 | h2
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right h2]

lemma clip_sub_self_le {C : ℝ} (x h : ℝ) (hh : |h| ≤ C) : |clip C x - x| ≤ |x - h| := by
  unfold clip
  rw [abs_le] at hh
  rcases le_total C x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h1]
    rcases le_total x (-C) with h2 | h2
    · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right h2]; simp

lemma clip_sub_self_le' {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clip C x - x| ≤ |x| :=
  (clip_sub_self_le x 0 (by simpa using hC)).trans (by simp)

lemma continuous_clip (C : ℝ) : Continuous (clip C) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma stepValue_measurable (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    Measurable (fun u => EthierKurtz.itoStepValue T n a u ω) := by
  unfold EthierKurtz.itoStepValue
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)

lemma abs_stepValue_le (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    |EthierKurtz.itoStepValue T n a u ω| ≤ ∑ j ∈ Finset.range (2 ^ n), |a j ω| := by
  unfold EthierKurtz.itoStepValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

lemma sq_diff_integrableOn (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (h : ℝ → ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 (T : ℝ))))
    (hh2 : IntervalIntegrable (fun u => h u ^ 2) volume 0 T) :
    IntegrableOn (fun u => (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2)
      (Set.Ioc 0 (T : ℝ)) := by
  set C := ∑ j ∈ Finset.range (2 ^ n), |a j ω|
  have hh2' : IntegrableOn (fun u => h u ^ 2) (Set.Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).1 hh2
  refine Integrable.mono' ((hh2'.const_mul 2).add (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * C ^ 2)))
    ((((stepValue_measurable T n a ω).aestronglyMeasurable).sub hh).pow 2)
    (ae_of_all _ fun u => ?_)
  have hb := abs_stepValue_le T n a u ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have : (EthierKurtz.itoStepValue T n a u ω) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (EthierKurtz.itoStepValue T n a u ω + h u)]

lemma sumsq_le {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (f a : ℕ → Ω → ℝ) (ω : Ω) (h : ℝ → ℝ)
    (D lo w : ℝ) (hD : 0 ≤ D) (hw : 0 ≤ w)
    (hint : IntegrableOn (fun u => (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2)
      (Set.Ioc 0 (T : ℝ)))
    (hpt : ∀ j : ℕ, j < 2 ^ n → ∀ u : ℝ, (j : ℝ) * T / 2 ^ n < u → u ≤ ((j : ℝ) + 1) * T / 2 ^ n →
      f j ω ^ 2 ≤ 2 * (a j ω - h u) ^ 2 + (Set.Ioc lo (lo + w)).indicator (fun _ => D) u) :
    ∑ j ∈ Finset.range (2 ^ n), f j ω ^ 2 * ((T : ℝ) / 2 ^ n) ≤
      2 * (∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) + D * w := by
  have e : ∑ j ∈ Finset.range (2 ^ n), f j ω ^ 2 * ((T : ℝ) / 2 ^ n) =
      ∫ u in (0 : ℝ)..T, EthierKurtz.itoStepValue T n f u ω *
        EthierKurtz.itoStepValue T n f u ω := by
    rw [stepValue_mul_integral]; simp [sq]
  have hT0 : (0 : ℝ) ≤ T := NNReal.coe_nonneg T
  rw [e, intervalIntegral.integral_of_le hT0, intervalIntegral.integral_of_le hT0]
  have hind : IntegrableOn ((Set.Ioc lo (lo + w)).indicator (fun _ => D)) (Set.Ioc 0 (T : ℝ)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := D)).indicator measurableSet_Ioc
  calc ∫ u in Set.Ioc 0 (T : ℝ), EthierKurtz.itoStepValue T n f u ω *
        EthierKurtz.itoStepValue T n f u ω
      ≤ ∫ u in Set.Ioc 0 (T : ℝ), (2 * (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2 +
          (Set.Ioc lo (lo + w)).indicator (fun _ => D) u) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_self_nonneg _)
          ((hint.const_mul 2).add hind) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
        obtain ⟨j, hj, h1, h2⟩ := exists_cell hT n hu.1 hu.2
        simp only
        rw [stepValue_of_mem T n f ω j hj u h1 h2, stepValue_of_mem T n a ω j hj u h1 h2,
          ← sq]
        exact hpt j hj u h1 h2
    _ = 2 * (∫ u in Set.Ioc 0 (T : ℝ), (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
          ∫ u in Set.Ioc 0 (T : ℝ), (Set.Ioc lo (lo + w)).indicator (fun _ => D) u := by
        rw [integral_add (hint.const_mul 2) hind, integral_const_mul]
    _ ≤ 2 * (∫ u in Set.Ioc 0 (T : ℝ), (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
          D * w := by
        gcongr
        rw [integral_indicator_const D measurableSet_Ioc, smul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hD
        rw [measureReal_restrict_apply measurableSet_Ioc]
        calc volume.real (Set.Ioc lo (lo + w) ∩ Set.Ioc 0 (T : ℝ))
            ≤ volume.real (Set.Ioc lo (lo + w)) :=
              measureReal_mono Set.inter_subset_left (by simp)
          _ = w := by rw [Real.volume_real_Ioc_of_le (by linarith)]; ring

variable {k : ℕ}

noncomputable def pcoef (T : ℝ≥0) (n : ℕ) (γ : Ω → ℝ≥0) (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun j => {ω | grid T n j < γ ω}.indicator (a j)

noncomputable def wcoef (T : ℝ≥0) (n : ℕ) (B : Set Ω) (γ γ' : Ω → ℝ≥0) (a : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ :=
  fun j => (B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < γ' ω}).indicator (a j)

noncomputable def Hof {d : ℕ} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d) (f : State d → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  fun u ω => if τ ω < (u : ℝ≥0∞) then f (Y u ω) else 0

def Approx (𝔽 : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℕ → Ω → ℝ) : Prop :=
  (∀ n, IsStepCoeff 𝔽 T n (a n)) ∧
    TendstoInMeasure P (fun n ω => ∫ u in (0 : ℝ)..T,
      (EthierKurtz.itoStepValue T n (a n) u ω - H u.toNNReal ω) ^ 2) atTop (fun _ => 0)

lemma isStepCoeff_ind {T : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 T n a)
    (E : ℕ → Set Ω) (hE : ∀ j : ℕ, j < 2 ^ n → MeasurableSet[𝔽 (grid T n j)] (E j))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hφb : ∀ x, |φ x| ≤ |x|) :
    IsStepCoeff 𝔽 T n (fun j => (E j).indicator (fun ω => φ (a j ω))) := by
  obtain ⟨hm, C, hC⟩ := ha
  refine ⟨fun j hj => (hφ.measurable.comp (hm j hj)).indicator (hE j hj), max C 0,
    fun j hj ω => ?_⟩
  show |(E j).indicator (fun ω => φ (a j ω)) ω| ≤ max C 0
  by_cases h : ω ∈ E j
  · rw [Set.indicator_of_mem h]
    exact (hφb _).trans ((hC j hj ω).trans (le_max_left _ _))
  · rw [Set.indicator_of_notMem h]; simp

lemma isStepCoeff_ind' {T : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 T n a)
    (E : ℕ → Set Ω) (hE : ∀ j : ℕ, j < 2 ^ n → MeasurableSet[𝔽 (grid T n j)] (E j)) :
    IsStepCoeff 𝔽 T n (fun j => (E j).indicator (a j)) :=
  isStepCoeff_ind ha E hE id continuous_id (fun _ => le_rfl)

lemma Hof_aesm {d : ℕ} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d) (ω : Ω)
    (hc : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : State d → ℝ) (hf : Continuous f) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun u : ℝ => Hof τ Y f u.toNNReal ω) μ :=
  ind_aesm τ Y ω hc f hf μ

lemma Hof_sq_integrableOn {d : ℕ} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d) (ω : Ω)
    (hc : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : State d → ℝ) (hf : Continuous f) (T : ℝ≥0)
    (hH2 : IntervalIntegrable (fun u : ℝ => Hof τ Y f u.toNNReal ω ^ 2) volume 0 T)
    (n : ℕ) (a : ℕ → Ω → ℝ) :
    IntegrableOn (fun u : ℝ => (EthierKurtz.itoStepValue T n a u ω - Hof τ Y f u.toNNReal ω) ^ 2)
      (Set.Ioc 0 (T : ℝ)) :=
  sq_diff_integrableOn T n a ω _ (Hof_aesm τ Y ω hc f hf _) hH2

lemma abs_Hof_le {d : ℕ} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d) (f : State d → ℝ)
    (Kf : ℝ≥0) (hf : LipschitzWith Kf f) (u : ℝ≥0) (ω : Ω) :
    |f (Y u ω)| ≤ |f 0| + Kf * ‖Y u ω‖ := by
  have h := hf.dist_le_mul (Y u ω) 0
  rw [Real.dist_eq, dist_zero_right] at h
  have := abs_sub_abs_le_abs_sub (f (Y u ω)) (f 0)
  linarith

lemma window_prob {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    (q : Fin k) {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (f : ℕ → Ω → ℝ) (hf : IsStepCoeff 𝔽 T n f)
    (a : ℕ → Ω → ℝ) (h : ℝ≥0 → Ω → ℝ) (D lo : Ω → ℝ) (w : ℝ) (hD : ∀ ω, 0 ≤ D ω)
    (hw : 0 ≤ w)
    (hint : ∀ ω, IntegrableOn
      (fun u : ℝ => (EthierKurtz.itoStepValue T n a u ω - h u.toNNReal ω) ^ 2)
      (Set.Ioc 0 (T : ℝ)))
    (hpt : ∀ ω, ∀ j : ℕ, j < 2 ^ n → ∀ u : ℝ, (j : ℝ) * T / 2 ^ n < u →
      u ≤ ((j : ℝ) + 1) * T / 2 ^ n →
      f j ω ^ 2 ≤ 2 * (a j ω - h u.toNNReal ω) ^ 2 +
        (Set.Ioc (lo ω) (lo ω + w)).indicator (fun _ => D ω) u)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) T n f ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) +
        (P {ω | δ / 2 ≤ 2 * ∫ u in (0 : ℝ)..T,
            (EthierKurtz.itoStepValue T n a u ω - h u.toNNReal ω) ^ 2} +
          P {ω | δ / 2 ≤ D ω * w}) := by
  refine (step_lenglart P 𝔽 W hW q T n f hf ε δ hε hδ).trans (add_le_add le_rfl ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  have := sumsq_le hT n f a ω (fun u => h u.toNNReal ω) (D ω) (lo ω) w (hD ω) hw (hint ω)
    (hpt ω)
  by_contra hc
  push Not at hc
  linarith [hc.1, hc.2]

def USmall (P : Measure Ω) (D : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ K0 : ℕ, ∀ K ≥ K0,
    ∀ᶠ n in atTop, P {ω | ε ≤ |D K n ω|} ≤ ENNReal.ofReal η

lemma usmall_add {P : Measure Ω} {D1 D2 : ℕ → ℕ → Ω → ℝ} (h1 : USmall P D1)
    (h2 : USmall P D2) : USmall P (fun K n ω => D1 K n ω + D2 K n ω) := by
  intro ε hε η hη
  obtain ⟨K1, hK1⟩ := h1 (ε / 2) (by linarith) (η / 2) (by linarith)
  obtain ⟨K2, hK2⟩ := h2 (ε / 2) (by linarith) (η / 2) (by linarith)
  refine ⟨max K1 K2, fun K hK => ?_⟩
  filter_upwards [hK1 K (le_of_max_le_left hK), hK2 K (le_of_max_le_right hK)] with n hn1 hn2
  calc P {ω | ε ≤ |D1 K n ω + D2 K n ω|}
      ≤ P {ω | ε / 2 ≤ |D1 K n ω|} + P {ω | ε / 2 ≤ |D2 K n ω|} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        linarith [abs_add_le (D1 K n ω) (D2 K n ω)]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

lemma usmall_sum {P : Measure Ω} {ι : Type*} (s : Finset ι) {D : ι → ℕ → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, USmall P (D i)) : USmall P (fun K n ω => ∑ i ∈ s, D i K n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε η hη
    refine ⟨0, fun K _ => Eventually.of_forall fun n => ?_⟩
    have : {ω : Ω | ε ≤ |∑ i ∈ (∅ : Finset ι), D i K n ω|} = ∅ := by
      ext ω; simp [not_le.2 hε]
    rw [this, measure_empty]; exact zero_le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact usmall_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma usmall_congr {P : Measure Ω} {D D' : ℕ → ℕ → Ω → ℝ} (h : USmall P D)
    (heq : ∀ K, ∀ᶠ n in atTop, ∀ ω, |D' K n ω| = |D K n ω|) : USmall P D' := by
  intro ε hε η hη
  obtain ⟨K0, hK0⟩ := h ε hε η hη
  refine ⟨K0, fun K hK => ?_⟩
  filter_upwards [hK0 K hK, heq K] with n hn he
  simp only [he]; exact hn

lemma tim_of_approx {P : Measure Ω} {X : ℕ → Ω → ℝ} {XK : ℕ → ℕ → Ω → ℝ}
    {L : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (h1 : ∀ K, TendstoInMeasure P (XK K) atTop (L K))
    (h2 : TendstoInMeasure P L atTop Z)
    (h3 : USmall P (fun K n ω => X n ω - XK K n ω)) : TendstoInMeasure P X atTop Z := by
  rw [tim_iff_abs] at h2 ⊢
  intro ε hε
  apply ennreal_tendsto_zero_of_real
  intro η hη
  have hε3 : 0 < ε / 3 := by linarith
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨K0, hK0⟩ := h3 (ε / 3) hε3 (η / 3) hη3
  obtain ⟨K1, hK1⟩ := (ENNReal.tendsto_atTop_zero.1 (h2 (ε / 3) hε3)) (ENNReal.ofReal (η / 3))
    (by simpa using hη3)
  set K := max K0 K1
  have hev := (ENNReal.tendsto_atTop_zero.1 (tim_iff_abs.1 (h1 K) (ε / 3) hε3)) (ENNReal.ofReal (η / 3))
    (by simpa using hη3)
  obtain ⟨N, hN⟩ := hev
  filter_upwards [hK0 K (le_max_left _ _), eventually_ge_atTop N] with n hn hnN
  calc P {ω | ε ≤ |X n ω - Z ω|}
      ≤ P {ω | ε / 3 ≤ |X n ω - XK K n ω|} + P {ω | ε / 3 ≤ |XK K n ω - L K ω|} +
          P {ω | ε / 3 ≤ |L K ω - Z ω|} := by
        refine (measure_mono ?_).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        have := abs_sub_le (X n ω) (XK K n ω) (Z ω)
        have := abs_sub_le (XK K n ω) (L K ω) (Z ω)
        linarith [hc.1.1, hc.1.2, hc.2]
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
        exact add_le_add (add_le_add hn (hN n hnN)) (hK1 K (le_max_right _ _))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

lemma tim_const_mul_zero {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun K ω => X ω * c K) atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_tendsto_ae (fun K => (hX.mul_const _).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  simpa using hc.const_mul (X ω)

lemma sq_le_two_mul (x h c : ℝ) (hc : h ^ 2 ≤ c) : x ^ 2 ≤ 2 * (x - h) ^ 2 + 2 * c := by
  nlinarith [sq_nonneg (x - 2 * h)]

lemma G1 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) (q : Fin k)
    {T : ℝ≥0} (hT : 0 < T) {d : ℕ} (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeasY : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (f : State d → ℝ) (Kf : ℝ≥0) (hf : LipschitzWith Kf f)
    (hH2 : ∀ ω, IntervalIntegrable (fun u : ℝ => Hof τ Y f u.toNNReal ω ^ 2) volume 0 T)
    (a : ℕ → ℕ → Ω → ℝ) (ha : Approx 𝔽 P T (Hof τ Y f) a)
    {γ : Ω → ℝ≥0} (hγ : IsStoppingTime 𝔽 (fun ω => ((γ ω : ℝ≥0) : WithTop ℝ≥0)))
    (B : Set Ω) (hB : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (B ∩ {ω | γ ω ≤ s}))
    (hτB : ∀ ω ∈ B, τ ω ≤ γ ω) :
    USmall P (fun K n ω =>
      EthierKurtz.itoStepSum (coord W q) T n (wcoef T n B γ (ceilT T K γ) (a n)) ω) := by
  obtain ⟨X, hXm, hX⟩ := local_bound τ Y hcont hmeasY γ (stop_measurable_le hγ) T
  set Xf : Ω → ℝ := fun ω => |f 0| + Kf * X ω with hXf_def
  have hXf : ∀ ω, τ ω ≤ γ ω → ∀ u : ℝ≥0, γ ω ≤ u → u ≤ γ ω + T →
      |f (Y u ω)| ≤ Xf ω := fun ω h1 u h2 h3 =>
    (abs_Hof_le τ Y f Kf hf u ω).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX ω h1 u h2 h3) Kf.2))
  have hXfm : Measurable Xf := measurable_const.add (hXm.const_mul _)
  have hT' : (0 : ℝ) < T := hT
  have hlimK : TendstoInMeasure P (fun K ω => 2 * Xf ω ^ 2 * (2 * T / 2 ^ K)) atTop
      (fun _ => 0) := by
    refine tim_const_mul_zero ((hXfm.pow_const 2).const_mul 2) ?_
    have : Tendsto (fun K : ℕ => (2 * (T : ℝ)) * ((1 / 2) ^ K)) atTop (𝓝 ((2 * T) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    simpa [div_eq_mul_inv, inv_pow] using this
  intro ε hε η hη
  have hη3 : 0 < η / 3 := by linarith
  set δ : ℝ := ε ^ 2 * η / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨K1, hK1⟩ := (ENNReal.tendsto_atTop_zero.1 (tim_iff_abs.1 hlimK (δ / 2) (by linarith)))
    (ENNReal.ofReal (η / 3)) (by simpa using hη3)
  refine ⟨max K1 1, fun K hK => ?_⟩
  have hK1' : 1 ≤ K := le_of_max_le_right hK
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 (tim_iff_abs.1 ha.2 (δ / 4) (by linarith)))
    (ENNReal.ofReal (η / 3)) (by simpa using hη3)
  filter_upwards [eventually_ge_atTop (max K N)] with n hn
  have hnK : K ≤ n := le_of_max_le_left hn
  have hnN : N ≤ n := le_of_max_le_right hn
  have hstep : IsStepCoeff 𝔽 T n (wcoef T n B γ (ceilT T K γ) (a n)) :=
    isStepCoeff_ind' (ha.1 n) _ fun j _ =>
      (hB _).inter (measurableSet_stop_gt (ceilT_isStoppingTime hT K hγ) _)
  have hw : (0 : ℝ) ≤ 2 * T / 2 ^ K := by positivity
  have hwT : 2 * (T : ℝ) / 2 ^ K ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ 2 ^ K := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK1'
    nlinarith
  have hpow : (T : ℝ) / 2 ^ n ≤ T / 2 ^ K :=
    div_le_div_of_nonneg_left hT'.le (by positivity) (pow_le_pow_right₀ (by norm_num) hnK)
  have key := window_prob hW q hT n _ hstep (a n) (Hof τ Y f) (fun ω => 2 * Xf ω ^ 2)
    (fun ω => (γ ω : ℝ)) (2 * T / 2 ^ K) (fun ω => by positivity) hw
    (fun ω => Hof_sq_integrableOn τ Y ω (hcont ω) f hf.continuous T (hH2 ω) n (a n))
    (by
      intro ω j hj u h1 h2
      show ((B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < ceilT T K γ ω}).indicator
        (a n j) ω) ^ 2 ≤ _
      by_cases hc : ω ∈ B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < ceilT T K γ ω}
      · rw [Set.indicator_of_mem hc]
        obtain ⟨⟨hωB, hγj⟩, hjK⟩ := hc
        simp only [Set.mem_ofPred_eq] at hγj hjK
        have hγj' : (γ ω : ℝ) ≤ j * T / 2 ^ n := by rw [← grid_coe]; exact_mod_cast hγj
        have hjK' : (j : ℝ) * T / 2 ^ n < ceilT T K γ ω := by
          rw [← grid_coe]; exact_mod_cast hjK
        have hceil := ceilT_lt hT K γ ω
        have hu_lo : (γ ω : ℝ) < u := by linarith
        have hcell : ((j : ℝ) + 1) * T / 2 ^ n = j * T / 2 ^ n + T / 2 ^ n := by ring
        have hu_hi : u ≤ γ ω + 2 * T / 2 ^ K := by
          have : (2 : ℝ) * T / 2 ^ K = T / 2 ^ K + T / 2 ^ K := by ring
          linarith
        have hu0 : 0 ≤ u := by linarith [NNReal.coe_nonneg (γ ω)]
        have hγu : γ ω ≤ u.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu_lo.le
        have hγu' : γ ω < u.toNNReal := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0]; exact hu_lo
        have huT : u.toNNReal ≤ γ ω + T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; push_cast; linarith
        have hτu : τ ω < ((u.toNNReal : ℝ≥0) : ℝ≥0∞) :=
          (hτB ω hωB).trans_lt (by exact_mod_cast hγu')
        have hHu : Hof τ Y f u.toNNReal ω = f (Y u.toNNReal ω) := if_pos hτu
        have hbd := hXf ω (hτB ω hωB) u.toNNReal hγu huT
        rw [Set.indicator_of_mem (show u ∈ Set.Ioc (γ ω : ℝ) (γ ω + 2 * T / 2 ^ K) from
          ⟨hu_lo, hu_hi⟩), hHu]
        refine sq_le_two_mul _ _ _ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      · rw [Set.indicator_of_notMem hc]
        have : 0 ≤ (Set.Ioc (γ ω : ℝ) (γ ω + 2 * T / 2 ^ K)).indicator
            (fun _ => 2 * Xf ω ^ 2) u :=
          Set.indicator_nonneg (fun _ _ => by positivity) _
        nlinarith [sq_nonneg (a n j ω - Hof τ Y f u.toNNReal ω)])
    ε δ hε hδ
  refine key.trans ?_
  calc ENNReal.ofReal (δ / ε ^ 2) + (P {ω | δ / 2 ≤ 2 * ∫ u in (0 : ℝ)..T,
            (EthierKurtz.itoStepValue T n (a n) u ω - Hof τ Y f u.toNNReal ω) ^ 2} +
          P {ω | δ / 2 ≤ 2 * Xf ω ^ 2 * (2 * T / 2 ^ K)})
      ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) := by
        refine add_le_add (le_of_eq ?_) (add_le_add ?_ ?_)
        · congr 1; rw [hδ_def]; field_simp
        · refine (measure_mono ?_).trans (hN n hnN)
          intro ω hω
          simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          exact (by linarith : δ / 4 ≤ _).trans (le_abs_self _)
        · refine (measure_mono ?_).trans (hK1 K (le_of_max_le_left hK))
          intro ω hω
          simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          exact hω.trans (le_abs_self _)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

variable {d : ℕ}

lemma W_measurable {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    (q : Fin k) (s : ℝ≥0) : Measurable (coord W q s) :=
  (measurable_pi_apply q).comp ((hW.2.2.adapted s).mono (𝔽.le s) le_rfl)

lemma J_aesm {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    (q : Fin k) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q) H J) (t : ℝ≥0) :
    AEStronglyMeasurable (J t) P := by
  obtain ⟨a, ha1, -, -, ha4⟩ := hJ.2 t
  refine ha4.aestronglyMeasurable fun n => ?_
  exact (stepSum_measurable (W_measurable hW q) t n
    fun j hj => (ha1 n j hj).mono (𝔽.le _) le_rfl).aestronglyMeasurable

lemma pcoef_ceil_eq {T : ℝ≥0} (hT : 0 < T) {n K : ℕ} (hnK : K ≤ n) (γ : Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (l : ℕ) :
    pcoef T n (ceilT T K γ) a l ω =
      if l < cidx T K γ ω * 2 ^ (n - K) then a l ω else 0 := by
  unfold pcoef ceilT
  by_cases hl : l < cidx T K γ ω * 2 ^ (n - K)
  · rw [if_pos hl, Set.indicator_of_mem]
    exact (grid_lt_grid_iff hT hnK l _).2 hl
  · rw [if_neg hl, Set.indicator_of_notMem]
    exact fun h => hl ((grid_lt_grid_iff hT hnK l _).1 h)

lemma G2 {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    (q : Fin k) {T : ℝ≥0} (hT : 0 < T) (H J : ℝ≥0 → Ω → ℝ)
    (hJ : EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q) H J)
    (hHm : ∀ ω, AEStronglyMeasurable (fun u : ℝ => H u.toNNReal ω)
      (volume.restrict (Set.Ioc 0 (T : ℝ))))
    (a : ℕ → ℕ → Ω → ℝ) (ha : Approx 𝔽 P T H a) {γ : Ω → ℝ≥0} (hγT : ∀ ω, γ ω ≤ T)
    (B : Set Ω) (K : ℕ) :
    TendstoInMeasure P
      (fun n => B.indicator
        (EthierKurtz.itoStepSum (coord W q) T n (pcoef T n (ceilT T K γ) (a n))))
      atTop (fun ω => ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J (grid T K i)) ω) := by
  have hlim : TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (2 ^ K + 1), (B ∩ {ω | cidx T K γ ω = i}).indicator
        (EthierKurtz.itoStepSum (coord W q) T n
          (fun l ω => if l < i * 2 ^ (n - K) then a n l ω else 0)) ω)
      atTop (fun ω => ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J (grid T K i)) ω) := by
    refine tim_sum _ fun i hi => ?_
    have h := ito_partial P 𝔽 W hW q H J hJ T hHm a ha.1 ha.2 K i
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    exact h.indicator _
  refine hlim.congr' ?_ (ae_eq_refl _)
  filter_upwards [eventually_ge_atTop K] with n hnK
  refine ae_of_all _ fun ω => ?_
  symm
  show B.indicator (EthierKurtz.itoStepSum (coord W q) T n (pcoef T n (ceilT T K γ) (a n))) ω =
    ∑ i ∈ Finset.range (2 ^ K + 1), (B ∩ {ω | cidx T K γ ω = i}).indicator
      (EthierKurtz.itoStepSum (coord W q) T n
        (fun l ω => if l < i * 2 ^ (n - K) then a n l ω else 0)) ω
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (cidx T K γ ω)]
    · rw [Set.indicator_of_mem (show ω ∈ B ∩ {ω' | cidx T K γ ω' = cidx T K γ ω} from
        ⟨hω, rfl⟩)]
      exact stepSum_congr _ _ _ _ _ ω fun l _ => pcoef_ceil_eq hT hnK γ (a n) ω l
    · intro i _ hi
      exact Set.indicator_of_notMem (fun h => hi h.2.symm) _
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (cidx_le hT K γ ω (hγT ω)))) h
  · rw [Set.indicator_of_notMem hω]
    exact (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hω h.1) _).symm

lemma G3a {P : Measure Ω} (b : State d → State d) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (Y : ℝ≥0 → Ω → State d) (J : Fin k → ℝ≥0 → Ω → ℝ) (p : Fin d)
    (hsde : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ (s : ℝ≥0∞) →
      Y s ω p = ζ ω p + (∫ u in (0 : ℝ)..(s : ℝ),
        if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) + ∑ q, J q s ω)
    {T : ℝ≥0} (hT : 0 < T) {γ : Ω → ℝ≥0} (hγT : ∀ ω, γ ω ≤ T) (B : Set Ω)
    (hτB : ∀ ω ∈ B, τ ω ≤ γ ω) (K : ℕ) :
    (fun ω => ∑ q, ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J q (grid T K i)) ω)
      =ᵐ[P] B.indicator (fun ω => mart b τ ζ Y (ceilT T K γ ω) ω p) := by
  have h := ae_all_iff.2 fun i : ℕ => hsde (grid T K i)
  filter_upwards [h] with ω hω
  by_cases hB : ω ∈ B
  · rw [Set.indicator_of_mem hB]
    have hcol : ∀ q, ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J q (grid T K i)) ω =
          J q (grid T K (cidx T K γ ω)) ω := fun q => by
      rw [Finset.sum_eq_single (cidx T K γ ω)]
      · exact Set.indicator_of_mem
          (show ω ∈ B ∩ {ω' | cidx T K γ ω' = cidx T K γ ω} from ⟨hB, rfl⟩) _
      · intro i _ hi
        exact Set.indicator_of_notMem (fun h => hi h.2.symm) _
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (cidx_le hT K γ ω (hγT ω)))) h
    simp only [hcol]
    have hτ : τ ω ≤ ((grid T K (cidx T K γ ω) : ℝ≥0) : ℝ≥0∞) :=
      (hτB ω hB).trans (by exact_mod_cast le_ceilT hT K γ ω)
    have := hω (cidx T K γ ω) hτ
    unfold mart driftInt ceilT
    linarith
  · rw [Set.indicator_of_notMem hB]
    exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun h => hB h.1) _

lemma ceilT_tendsto {T : ℝ≥0} (hT : 0 < T) (γ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun K => ceilT T K γ ω) atTop (𝓝 (γ ω)) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun K => by exact_mod_cast le_ceilT hT K γ ω) (fun K => (ceilT_lt hT K γ ω).le)
  have : Tendsto (fun K : ℕ => (γ ω : ℝ) + T * (1 / 2) ^ K) atTop (𝓝 (γ ω + T * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _
  simpa [div_eq_mul_inv, inv_pow] using this

lemma G3b (b : State d → State d) (hb : Continuous b) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (p : Fin d) {T : ℝ≥0} (hT : 0 < T) (γ : Ω → ℝ≥0) (ω : Ω) (hτ : τ ω ≤ γ ω) :
    Tendsto (fun K => mart b τ ζ Y (ceilT T K γ ω) ω p) atTop
      (𝓝 (mart b τ ζ Y (γ ω) ω p)) := by
  have hc := ceilT_tendsto hT γ ω
  have hY : Tendsto (fun K => Y (ceilT T K γ ω) ω) atTop (𝓝 (Y (γ ω) ω)) :=
    ((hcont ω) (γ ω) hτ).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hc, Eventually.of_forall fun K => hτ.trans (by exact_mod_cast le_ceilT hT K γ ω)⟩)
  have hproj : Continuous fun y : State d => y p := by fun_prop
  have hYp := (hproj.tendsto _).comp hY
  have hD : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..s,
      if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) :=
    intervalIntegral.continuous_primitive (fun a c =>
      ind_intervalIntegrable τ Y ω (hcont ω) (fun y => b y p) (hproj.comp hb) a c) 0
  have hDt := (hD.tendsto _).comp (NNReal.tendsto_coe.2 hc)
  unfold mart driftInt
  exact (hYp.sub tendsto_const_nhds).sub hDt

lemma pcoef_split (T : ℝ≥0) (n : ℕ) (B : Set Ω) (γ γ' : Ω → ℝ≥0)
    (hγγ' : ∀ ω, γ ω ≤ γ' ω) (a : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) (hω : ω ∈ B) :
    pcoef T n γ' a j ω = pcoef T n γ a j ω + wcoef T n B γ γ' a j ω := by
  unfold pcoef wcoef
  by_cases h1 : grid T n j < γ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | grid T n j < γ' ω} from h1.trans_le (hγγ' ω)),
      Set.indicator_of_mem (show ω ∈ {ω | grid T n j < γ ω} from h1),
      Set.indicator_of_notMem (fun h : ω ∈ B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < γ' ω} =>
        absurd h.1.2 (not_le.2 h1)), add_zero]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | grid T n j < γ ω} from h1), zero_add]
    by_cases h2 : grid T n j < γ' ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | grid T n j < γ' ω} from h2),
        Set.indicator_of_mem (show ω ∈ B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < γ' ω} from
          ⟨⟨hω, not_lt.1 h1⟩, h2⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | grid T n j < γ' ω} from h2),
        Set.indicator_of_notMem
          (fun h : ω ∈ B ∩ {ω | γ ω ≤ grid T n j} ∩ {ω | grid T n j < γ' ω} => h2 h.2)]

lemma stepSum_wcoef_out {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (n : ℕ) (B : Set Ω) (γ γ' : Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hω : ω ∉ B) :
    EthierKurtz.itoStepSum W T n (wcoef T n B γ γ' a) ω = 0 := by
  unfold EthierKurtz.itoStepSum wcoef
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Set.indicator_of_notMem (fun h => hω h.1.1), zero_mul]

lemma lemmaG {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) {T : ℝ≥0} (hT : 0 < T)
    (b : State d → State d) (hb : Continuous b) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (Kσ : ℝ≥0) (hσ : ∀ p q, LipschitzWith Kσ (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeasY : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (p : Fin d) (J : Fin k → ℝ≥0 → Ω → ℝ)
    (hJ : ∀ q, EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q)
      (Hof τ Y (fun y => σ y p q)) (J q))
    (hsde : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ (s : ℝ≥0∞) →
      Y s ω p = ζ ω p + (∫ u in (0 : ℝ)..(s : ℝ),
        if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) + ∑ q, J q s ω)
    (a : Fin k → ℕ → ℕ → Ω → ℝ) (ha : ∀ q, Approx 𝔽 P T (Hof τ Y (fun y => σ y p q)) (a q))
    {γ : Ω → ℝ≥0} (hγ : IsStoppingTime 𝔽 (fun ω => ((γ ω : ℝ≥0) : WithTop ℝ≥0)))
    (hγT : ∀ ω, γ ω ≤ T) (B : Set Ω) (hBm : MeasurableSet B)
    (hB : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (B ∩ {ω | γ ω ≤ s}))
    (hτB : ∀ ω ∈ B, τ ω ≤ γ ω) :
    TendstoInMeasure P
      (fun n => B.indicator (fun ω => ∑ q, EthierKurtz.itoStepSum (coord W q) T n
        (pcoef T n γ (a q n)) ω))
      atTop (B.indicator (fun ω => mart b τ ζ Y (γ ω) ω p)) := by
  have hγm : Measurable γ := stop_measurable_le hγ
  refine tim_of_approx
    (XK := fun K n ω => ∑ q, B.indicator (EthierKurtz.itoStepSum (coord W q) T n
      (pcoef T n (ceilT T K γ) (a q n))) ω)
    (L := fun K ω => ∑ q, ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J q (grid T K i)) ω) ?_ ?_ ?_
  · intro K
    exact tim_sum _ fun q _ => G2 hW q hT _ (J q) (hJ q)
      (fun ω => Hof_aesm τ Y ω (hcont ω) _ (hσ p q).continuous _) (a q) (ha q) hγT B K
  · have hae := fun K => G3a b τ ζ Y J p hsde hT hγT B hτB K
    have hmeasL : ∀ K, AEStronglyMeasurable (fun ω => ∑ q, ∑ i ∈ Finset.range (2 ^ K + 1),
        (B ∩ {ω | cidx T K γ ω = i}).indicator (J q (grid T K i)) ω) P := fun K =>
      Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (J_aesm hW q (hJ q) _).indicator
            (hBm.inter (measurable_cidx K hγm (measurableSet_singleton i)))
    have hconv : TendstoInMeasure P
        (fun K => B.indicator (fun ω => mart b τ ζ Y (ceilT T K γ ω) ω p)) atTop
        (B.indicator (fun ω => mart b τ ζ Y (γ ω) ω p)) := by
      refine tendstoInMeasure_of_tendsto_ae (fun K => (hmeasL K).congr (hae K))
        (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]
        exact G3b b hb τ ζ Y hcont p hT γ ω (hτB ω hω)
      · simp only [Set.indicator_of_notMem hω]
        exact tendsto_const_nhds
    exact hconv.congr_left fun K => (hae K).symm
  · refine usmall_congr (usmall_sum Finset.univ fun q _ =>
      G1 hW q hT τ Y hcont hmeasY (fun y => σ y p q) Kσ (hσ p q) (fun ω => (hJ q).1 T ω)
        (a q) (ha q) hγ B hB hτB) fun K => Eventually.of_forall fun n ω => ?_
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
      rw [← Finset.sum_sub_distrib]
      have hq : ∀ q, EthierKurtz.itoStepSum (coord W q) T n (pcoef T n γ (a q n)) ω -
          EthierKurtz.itoStepSum (coord W q) T n (pcoef T n (ceilT T K γ) (a q n)) ω =
          -EthierKurtz.itoStepSum (coord W q) T n
            (wcoef T n B γ (ceilT T K γ) (a q n)) ω := by
        intro q
        rw [stepSum_congr _ T n (pcoef T n (ceilT T K γ) (a q n))
          (fun j ω => pcoef T n γ (a q n) j ω + wcoef T n B γ (ceilT T K γ) (a q n) j ω) ω
          (fun j _ => pcoef_split T n B γ _ (le_ceilT hT K γ) (a q n) j ω hω),
          stepSum_add]
        ring
      simp only [hq, Finset.sum_neg_distrib, abs_neg]
    · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero, sub_zero, abs_zero]
      rw [Finset.sum_eq_zero fun q _ => stepSum_wcoef_out T n B γ _ (a q n) ω hω, abs_zero]

def cellEv (T : ℝ≥0) (n : ℕ) (A : Set Ω) (α β : Ω → ℝ≥0) (j : ℕ) : Set Ω :=
  A ∩ {ω | α ω ≤ grid T n j} ∩ {ω | grid T n j < β ω}

noncomputable def ccoef (C : ℝ) (T : ℝ≥0) (n : ℕ) (A : Set Ω) (α β : Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun j => (cellEv T n A α β j).indicator (fun ω => clip C (a j ω))

noncomputable def dcoef (C : ℝ) (T : ℝ≥0) (n : ℕ) (A : Set Ω) (α β : Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun j => (cellEv T n A α β j).indicator (fun ω => clip C (a j ω) - a j ω)

lemma ccoef_eq (C : ℝ) (T : ℝ≥0) (n : ℕ) (A : Set Ω) (α β : Ω → ℝ≥0) (a : ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) :
    ccoef C T n A α β a j ω = wcoef T n A α β a j ω + dcoef C T n A α β a j ω := by
  unfold ccoef wcoef dcoef cellEv
  by_cases h : ω ∈ A ∩ {ω | α ω ≤ grid T n j} ∩ {ω | grid T n j < β ω}
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    ring

lemma stepSum_ind_out {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (n : ℕ) (E : ℕ → Set Ω) (A : Set Ω)
    (hE : ∀ j, E j ⊆ A) (g : ℕ → Ω → ℝ) (ω : Ω) (hω : ω ∉ A) :
    EthierKurtz.itoStepSum W T n (fun j => (E j).indicator (g j)) ω = 0 := by
  unfold EthierKurtz.itoStepSum
  refine Finset.sum_eq_zero fun j _ => ?_
  show (E j).indicator (g j) ω * _ = 0
  rw [Set.indicator_of_notMem (fun h => hω (hE j h)), zero_mul]

lemma cellEv_sub (T : ℝ≥0) (n : ℕ) (A : Set Ω) (α β : Ω → ℝ≥0) (j : ℕ) :
    cellEv T n A α β j ⊆ A := fun _ h => h.1.1

lemma cellEv_meas {T : ℝ≥0} {n : ℕ} {A : Set Ω} {α β : Ω → ℝ≥0}
    (hA : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0))) (j : ℕ) :
    MeasurableSet[𝔽 (grid T n j)] (cellEv T n A α β j) :=
  (hA _).inter (measurableSet_stop_gt hβ _)

lemma tim_smul {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : TendstoInMeasure P f atTop (fun _ => 0))
    (c : ℝ) : TendstoInMeasure P (fun n ω => c * f n ω) atTop (fun _ => 0) := by
  rw [tim_iff_abs] at *
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf (ε / (|c| + 1))
    (by positivity)) (fun _ => bot_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, sub_zero, abs_mul] at hω ⊢
  rw [div_le_iff₀ hc]
  nlinarith [abs_nonneg c, abs_nonneg (f n ω)]

lemma tim_zero_of_window {P : Measure Ω} {S Q1 Q2 : ℕ → Ω → ℝ}
    (hb : ∀ n ε δ, 0 < ε → 0 < δ → P {ω | ε ≤ |S n ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + (P {ω | δ / 2 ≤ Q1 n ω} + P {ω | δ / 2 ≤ Q2 n ω}))
    (h1 : TendstoInMeasure P Q1 atTop (fun _ => 0))
    (h2 : TendstoInMeasure P Q2 atTop (fun _ => 0)) :
    TendstoInMeasure P S atTop (fun _ => 0) := by
  rw [tim_iff_abs]
  intro ε hε
  apply ennreal_tendsto_zero_of_real
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  set δ : ℝ := ε ^ 2 * η / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := (ENNReal.tendsto_atTop_zero.1 (tim_iff_abs.1 h1 (δ / 2) (by linarith)))
    (ENNReal.ofReal (η / 3)) (by simpa using hη3)
  obtain ⟨N2, hN2⟩ := (ENNReal.tendsto_atTop_zero.1 (tim_iff_abs.1 h2 (δ / 2) (by linarith)))
    (ENNReal.ofReal (η / 3)) (by simpa using hη3)
  filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
  simp only [sub_zero]
  calc P {ω | ε ≤ |S n ω|}
      ≤ ENNReal.ofReal (δ / ε ^ 2) + (P {ω | δ / 2 ≤ Q1 n ω} + P {ω | δ / 2 ≤ Q2 n ω}) :=
        hb n ε δ hε hδ
    _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) := by
        refine add_le_add (le_of_eq ?_) (add_le_add ?_ ?_)
        · congr 1; rw [hδ_def]; field_simp
        · refine (measure_mono fun ω hω => ?_).trans (hN1 n (le_of_max_le_left hn))
          simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          exact hω.trans (le_abs_self _)
        · refine (measure_mono fun ω hω => ?_).trans (hN2 n (le_of_max_le_right hn))
          simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          exact hω.trans (le_abs_self _)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

lemma toNNReal_mem {x : ℝ≥0} {u : ℝ} (h : (x : ℝ) ≤ u) : x ≤ u.toNNReal := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg x).trans h)]; exact h

lemma toNNReal_lt {x : ℝ≥0} {u : ℝ} (h : (x : ℝ) < u) : x < u.toNNReal := by
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg x).trans h.le)]; exact h

lemma toNNReal_le {x : ℝ≥0} {u : ℝ} (h : u ≤ (x : ℝ)) : u.toNNReal ≤ x := by
  rw [Real.toNNReal_le_iff_le_coe]; exact h

lemma clipdiff_small {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {T : ℝ≥0} (hT : 0 < T)
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeasY : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (f : State d → ℝ) (Kf : ℝ≥0) (hf : LipschitzWith Kf f)
    (hH2 : ∀ ω, IntervalIntegrable (fun u : ℝ => Hof τ Y f u.toNNReal ω ^ 2) volume 0 T)
    (a : ℕ → ℕ → Ω → ℝ) (ha : Approx 𝔽 P T (Hof τ Y f) a)
    {α β : Ω → ℝ≥0} (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (A : Set Ω)
    (hA : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}))
    (hτA : ∀ ω ∈ A, τ ω ≤ α ω) (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → |f (Y s ω)| ≤ C) :
    TendstoInMeasure P
      (fun n => EthierKurtz.itoStepSum (coord W q) T n (dcoef C T n A α β (a n)))
      atTop (fun _ => 0) := by
  obtain ⟨X, hXm, hX⟩ := local_bound τ Y hcont hmeasY β (stop_measurable_le hβ) T
  set Xf : Ω → ℝ := fun ω => |f 0| + Kf * X ω with hXf_def
  have hXfm : Measurable Xf := measurable_const.add (hXm.const_mul _)
  have hT' : (0 : ℝ) < T := hT
  refine tim_zero_of_window (Q1 := fun n ω => 2 * ∫ u in (0 : ℝ)..T,
      (EthierKurtz.itoStepValue T n (a n) u ω - Hof τ Y f u.toNNReal ω) ^ 2)
    (Q2 := fun n ω => 2 * Xf ω ^ 2 * (T / 2 ^ n)) (fun n ε δ hε hδ => ?_) (tim_smul ha.2 2) ?_
  · have hstep : IsStepCoeff 𝔽 T n (dcoef C T n A α β (a n)) :=
      isStepCoeff_ind (ha.1 n) _ (fun j _ => cellEv_meas hA hβ j) (fun x => clip C x - x)
        ((continuous_clip C).sub continuous_id) (fun x => clip_sub_self_le' hC x)
    refine window_prob hW q hT n _ hstep (a n) (Hof τ Y f) (fun ω => 2 * Xf ω ^ 2)
      (fun ω => (β ω : ℝ)) (T / 2 ^ n) (fun ω => by positivity) (by positivity)
      (fun ω => Hof_sq_integrableOn τ Y ω (hcont ω) f hf.continuous T (hH2 ω) n (a n))
      ?_ ε δ hε hδ
    intro ω j hj u h1 h2
    show ((cellEv T n A α β j).indicator (fun ω => clip C (a n j ω) - a n j ω) ω) ^ 2 ≤ _
    have hind0 : 0 ≤ (Set.Ioc (β ω : ℝ) (β ω + T / 2 ^ n)).indicator
        (fun _ => 2 * Xf ω ^ 2) u := Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hc : ω ∈ cellEv T n A α β j
    · rw [Set.indicator_of_mem hc]
      obtain ⟨⟨hωA, hαj⟩, hjβ⟩ := hc
      simp only [Set.mem_ofPred_eq] at hαj hjβ
      have hαj' : (α ω : ℝ) ≤ j * T / 2 ^ n := by rw [← grid_coe]; exact_mod_cast hαj
      have hjβ' : (j : ℝ) * T / 2 ^ n < β ω := by rw [← grid_coe]; exact_mod_cast hjβ
      have hu_lo : (α ω : ℝ) < u := by linarith
      have hτu : τ ω < ((u.toNNReal : ℝ≥0) : ℝ≥0∞) :=
        (hτA ω hωA).trans_lt (by exact_mod_cast toNNReal_lt hu_lo)
      have hHu : Hof τ Y f u.toNNReal ω = f (Y u.toNNReal ω) := if_pos hτu
      rw [hHu]
      by_cases hub : u ≤ β ω
      · have hb := hfC ω hωA u.toNNReal (toNNReal_mem hu_lo.le) (toNNReal_le hub)
        have := clip_sub_self_le (C := C) (a n j ω) _ hb
        have h3 : (clip C (a n j ω) - a n j ω) ^ 2 ≤ (a n j ω - f (Y u.toNNReal ω)) ^ 2 := by
          rw [← sq_abs, ← sq_abs (a n j ω - _)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith [sq_nonneg (a n j ω - f (Y u.toNNReal ω))]
      · push Not at hub
        have hcell : ((j : ℝ) + 1) * T / 2 ^ n = j * T / 2 ^ n + T / 2 ^ n := by ring
        have hu_hi : u ≤ β ω + T / 2 ^ n := by linarith
        have hTn : (T : ℝ) / 2 ^ n ≤ T := div_le_self hT'.le (one_le_pow₀ (by norm_num))
        have hbd : |f (Y u.toNNReal ω)| ≤ Xf ω :=
          (abs_Hof_le τ Y f Kf hf _ ω).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hX ω ((hτA ω hωA).trans (by exact_mod_cast hαβ ω))
              u.toNNReal (toNNReal_mem hub.le)
              (toNNReal_le (by push_cast; linarith))) Kf.2))
        rw [Set.indicator_of_mem (show u ∈ Set.Ioc (β ω : ℝ) (β ω + T / 2 ^ n) from
          ⟨hub, hu_hi⟩)]
        have h3 : (clip C (a n j ω) - a n j ω) ^ 2 ≤ (a n j ω) ^ 2 := by
          rw [← sq_abs, ← sq_abs (a n j ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (clip_sub_self_le' hC _) 2
        have h4 : f (Y u.toNNReal ω) ^ 2 ≤ Xf ω ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
        nlinarith [sq_nonneg (a n j ω - 2 * f (Y u.toNNReal ω))]
    · rw [Set.indicator_of_notMem hc]
      nlinarith [sq_nonneg (a n j ω - Hof τ Y f u.toNNReal ω)]
  · have := tim_const_mul_zero (P := P) (((hXfm.pow_const 2).const_mul 2))
      (c := fun n : ℕ => (T : ℝ) / 2 ^ n) (by
        have : Tendsto (fun n : ℕ => (T : ℝ) * ((1 / 2) ^ n)) atTop (𝓝 (T * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
        simpa [div_eq_mul_inv, inv_pow] using this)
    exact this

lemma I_conv {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) {T : ℝ≥0} (hT : 0 < T)
    (b : State d → State d) (hb : Continuous b) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (Kσ : ℝ≥0) (hσ : ∀ p q, LipschitzWith Kσ (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeasY : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (p : Fin d) (J : Fin k → ℝ≥0 → Ω → ℝ)
    (hJ : ∀ q, EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q)
      (Hof τ Y (fun y => σ y p q)) (J q))
    (hsde : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ (s : ℝ≥0∞) →
      Y s ω p = ζ ω p + (∫ u in (0 : ℝ)..(s : ℝ),
        if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) + ∑ q, J q s ω)
    (a : Fin k → ℕ → ℕ → Ω → ℝ) (ha : ∀ q, Approx 𝔽 P T (Hof τ Y (fun y => σ y p q)) (a q))
    {α β : Ω → ℝ≥0} (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτA : ∀ ω ∈ A, τ ω ≤ α ω) (C : ℝ) (hC : 0 ≤ C)
    (hσC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ∀ q, |σ (Y s ω) p q| ≤ C) :
    TendstoInMeasure P
      (fun n ω => ∑ q, EthierKurtz.itoStepSum (coord W q) T n (ccoef C T n A α β (a q n)) ω)
      atTop (A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p)) := by
  have hAm : MeasurableSet A := hα.measurableSpace_le A hA
  have hAα : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}) :=
    measurableSet_stop_inter hα hA
  have hAβ' : MeasurableSet[hβ.measurableSpace] A :=
    hα.measurableSpace_mono hβ (fun ω => WithTop.coe_le_coe.2 (hαβ ω)) A hA
  have hAβ : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | β ω ≤ s}) :=
    measurableSet_stop_inter hβ hAβ'
  have hGβ := lemmaG hW hT b hb σ Kσ hσ τ ζ Y hcont hmeasY p J hJ hsde a ha hβ hβT A hAm hAβ
    (fun ω hω => (hτA ω hω).trans (by exact_mod_cast hαβ ω))
  have hGα := lemmaG hW hT b hb σ Kσ hσ τ ζ Y hcont hmeasY p J hJ hsde a ha hα
    (fun ω => (hαβ ω).trans (hβT ω)) A hAm hAα hτA
  have hd := tim_sum Finset.univ fun q _ => clipdiff_small hW q hT τ Y hcont hmeasY
    (fun y => σ y p q) Kσ (hσ p q) (fun ω => (hJ q).1 T ω) (a q) (ha q) hβ hαβ A hAα hτA C hC
    (fun ω hω s h1 h2 => hσC ω hω s h1 h2 q)
  refine (tim_add (tim_sub hGβ hGα) hd).congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [stepSum_congr _ T n (ccoef C T n A α β (a q n))
          (fun j ω => wcoef T n A α β (a q n) j ω + dcoef C T n A α β (a q n) j ω) ω
          (fun j _ => ccoef_eq C T n A α β (a q n) j ω), stepSum_add,
        stepSum_congr _ T n (pcoef T n β (a q n))
          (fun j ω => pcoef T n α (a q n) j ω + wcoef T n A α β (a q n) j ω) ω
          (fun j _ => pcoef_split T n A α β hαβ (a q n) j ω hω), stepSum_add]
      ring
    · simp only [Set.indicator_of_notMem hω, sub_zero, zero_add]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold dcoef ccoef
      rw [stepSum_ind_out T n _ A (cellEv_sub T n A α β) _ ω hω,
        stepSum_ind_out T n _ A (cellEv_sub T n A α β) _ ω hω]
  · by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]

lemma abs_clip_le_abs {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clip C x| ≤ |x| := by
  unfold clip
  rcases le_total C x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hC, abs_of_nonneg (by linarith)]
    exact h1
  · rw [min_eq_right h1]
    rcases le_total x (-C) with h2 | h2
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hC, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right h2]

lemma ccoef_step {T : ℝ≥0} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {A : Set Ω} {α β : Ω → ℝ≥0}
    (hA : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 T n a) :
    IsStepCoeff 𝔽 T n (ccoef C T n A α β a) :=
  isStepCoeff_ind ha _ (fun j _ => cellEv_meas hA hβ j) (clip C) (continuous_clip C)
    (abs_clip_le_abs hC)

lemma abs_ccoef_le {T : ℝ≥0} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (A : Set Ω) (α β : Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : |ccoef C T n A α β a j ω| ≤ C := by
  unfold ccoef
  by_cases h : ω ∈ cellEv T n A α β j
  · rw [Set.indicator_of_mem h]; exact abs_clip_le hC _
  · rw [Set.indicator_of_notMem h]; simpa using hC

lemma pow4_sum_le (s : Finset (Fin k)) (x : Fin k → ℝ) :
    (∑ q ∈ s, x q) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ q ∈ s, x q ^ 4 := by
  have h1 : (∑ q ∈ s, x q) ^ 4 ≤ (∑ q ∈ s, |x q|) ^ 4 := by
    rw [show (∑ q ∈ s, x q) ^ 4 = |∑ q ∈ s, x q| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4
  have h2 := pow_sum_le_card_mul_sum_pow (s := s) (f := fun q => |x q|)
    (fun q _ => abs_nonneg _) 3
  simp only [show ∀ q, |x q| ^ (3 + 1) = x q ^ 4 from fun q => by
    rw [show 3 + 1 = 4 from rfl, pow_abs, abs_of_nonneg (by positivity)]] at h2
  exact h1.trans h2

lemma fourth_integrable {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω => f ω ^ 4) P := by
  have := (show MemLp f ((4 : ℕ) : ℝ≥0∞) P by exact_mod_cast hf).integrable_norm_pow
    (by norm_num)
  refine this.congr (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [pow_abs, abs_of_nonneg (by positivity)]

lemma I_fourth {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    {T : ℝ≥0} (hT : 0 < T) {C : ℝ} (hC : 0 ≤ C) {A : Set Ω} {α β : Ω → ℝ≥0}
    (hA : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (n : ℕ) (a : Fin k → ℕ → Ω → ℝ) (ha : ∀ q, IsStepCoeff 𝔽 T n (a q))
    (s₀ h : ℝ≥0) (hwin : ∀ ω, s₀ ≤ α ω ∧ β ω ≤ s₀ + h) :
    Integrable (fun ω => (∑ q, EthierKurtz.itoStepSum (coord W q) T n
        (ccoef C T n A α β (a q)) ω) ^ 4) P ∧
      ∫ ω, (∑ q, EthierKurtz.itoStepSum (coord W q) T n (ccoef C T n A α β (a q)) ω) ^ 4 ∂P ≤
        6 * (k : ℝ) ^ 4 * C ^ 4 * ((h : ℝ) + T / 2 ^ n) ^ 2 := by
  have hT' : (0 : ℝ) < T := hT
  set S : Fin k → Ω → ℝ := fun q => EthierKurtz.itoStepSum (coord W q) T n
    (ccoef C T n A α β (a q)) with hS
  have hstep : ∀ q, IsStepCoeff 𝔽 T n (ccoef C T n A α β (a q)) :=
    fun q => ccoef_step hC hA hβ (ha q)
  have hmem : ∀ q, MemLp (S q) 4 P := fun q => step_memLp P 𝔽 W hW q T n _ (hstep q)
  have hsum : MemLp (fun ω => ∑ q, S q ω) 4 P := memLp_finsetSum _ fun q _ => hmem q
  refine ⟨fourth_integrable hsum, ?_⟩

  set j₀ : ℕ := ⌈(s₀ : ℝ) * 2 ^ n / T⌉₊
  set j₁ : ℕ := ⌈((s₀ : ℝ) + h) * 2 ^ n / T⌉₊
  have hj : j₀ ≤ j₁ := Nat.ceil_mono (by gcongr; simp)
  have hsupp : ∀ q, ∀ j : ℕ, (j < j₀ ∨ j₁ ≤ j) → ∀ ω, ccoef C T n A α β (a q) j ω = 0 := by
    intro q j hj' ω
    unfold ccoef
    refine Set.indicator_of_notMem (fun hc => ?_) _
    obtain ⟨⟨-, hαj⟩, hjβ⟩ := hc
    simp only [Set.mem_ofPred_eq] at hαj hjβ
    have h1 : (s₀ : ℝ) ≤ j * T / 2 ^ n := by
      rw [← grid_coe]; exact_mod_cast (hwin ω).1.trans hαj
    have h2 : (j : ℝ) * T / 2 ^ n < s₀ + h := by
      rw [← grid_coe]; exact_mod_cast hjβ.trans_le (hwin ω).2
    rcases hj' with hj' | hj'
    · have : j₀ ≤ j := Nat.ceil_le.2 (by
        rw [div_le_iff₀ hT']; rw [le_div_iff₀ (by positivity)] at h1; linarith)
      omega
    · have : j < j₁ := Nat.lt_ceil.2 (by
        rw [lt_div_iff₀ hT']; rw [div_lt_iff₀ (by positivity)] at h2; linarith)
      omega
  have hlen : ((j₁ : ℝ) - j₀) * T / 2 ^ n ≤ h + T / 2 ^ n := by
    have h1 : (j₁ : ℝ) < ((s₀ : ℝ) + h) * 2 ^ n / T + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (s₀ : ℝ) * 2 ^ n / T ≤ j₀ := Nat.le_ceil _
    have e : (h : ℝ) + T / 2 ^ n =
        ((((s₀ : ℝ) + h) * 2 ^ n / T + 1) - (s₀ : ℝ) * 2 ^ n / T) * T / 2 ^ n := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT'.le)
      (by positivity)
  have hlen0 : 0 ≤ ((j₁ : ℝ) - j₀) * T / 2 ^ n := by
    have : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    have : 0 ≤ (j₁ : ℝ) - j₀ := by linarith
    positivity
  have h4 : ∀ q, ∫ ω, S q ω ^ 4 ∂P ≤ 6 * C ^ 4 * ((h : ℝ) + T / 2 ^ n) ^ 2 := by
    intro q
    refine (step_fourth P 𝔽 W hW q T n _ (hstep q) C (fun j _ ω => abs_ccoef_le hC A α β _ j ω)
      j₀ j₁ hj (hsupp q)).trans ?_
    gcongr
  calc ∫ ω, (∑ q, S q ω) ^ 4 ∂P ≤ ∫ ω, (k : ℝ) ^ 3 * ∑ q, S q ω ^ 4 ∂P := by
        refine integral_mono (fourth_integrable hsum)
          ((integrable_finsetSum _ fun q _ => fourth_integrable (hmem q)).const_mul _)
          fun ω => ?_
        have := pow4_sum_le Finset.univ (fun q => S q ω)
        simpa using this
    _ = (k : ℝ) ^ 3 * ∑ q, ∫ ω, S q ω ^ 4 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => fourth_integrable (hmem q)]
    _ ≤ (k : ℝ) ^ 3 * ∑ _q : Fin k, 6 * C ^ 4 * ((h : ℝ) + T / 2 ^ n) ^ 2 := by
        gcongr with q; exact h4 q
    _ = 6 * (k : ℝ) ^ 4 * C ^ 4 * ((h : ℝ) + T / 2 ^ n) ^ 2 := by
        simp; ring

lemma sq_mul_le {P : Measure Ω} [IsProbabilityMeasure P] {F g : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) (hF4 : Integrable (fun ω => F ω ^ 4) P)
    (hg : AEStronglyMeasurable g P) (Cg : ℝ) (hgb : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω => (g ω * F ω) ^ 2) P ∧
      ∫ ω, (g ω * F ω) ^ 2 ∂P ≤ Cg ^ 2 * (∫ ω, F ω ^ 4 ∂P + 1) := by
  have hb : ∀ ω, (g ω * F ω) ^ 2 ≤ Cg ^ 2 * (F ω ^ 4 + 1) := by
    intro ω
    have h1 : g ω ^ 2 ≤ Cg ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω) 2
    have h2 : F ω ^ 2 ≤ F ω ^ 4 + 1 := by nlinarith [sq_nonneg (F ω ^ 2 - 1)]
    rw [mul_pow]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hint : Integrable (fun ω => Cg ^ 2 * (F ω ^ 4 + 1)) P :=
    (hF4.add (integrable_const 1)).const_mul _
  have hi : Integrable (fun ω => (g ω * F ω) ^ 2) P :=
    hint.mono' ((hg.mul hF).pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨hi, (integral_mono hi hint hb).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_add hF4 (integrable_const 1)]
  simp

lemma tim_mul_bdd {P : Measure Ω} {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (g : Ω → ℝ) (Cg : ℝ) (hgb : ∀ ω, |g ω| ≤ Cg) :
    TendstoInMeasure P (fun n ω => g ω * f n ω) atTop (fun ω => g ω * F ω) := by
  have h := tim_smul (P := P) (f := fun n ω => |f n ω - F ω|) (by
    rw [tim_iff_abs] at hf ⊢
    intro ε hε
    refine (hf ε hε).congr fun n => ?_
    congr 1; ext ω; simp) (|Cg| + 1)
  rw [tim_iff_abs] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  rw [← mul_sub, abs_mul] at hω
  have h1 : |g ω| ≤ |Cg| + 1 := (hgb ω).trans (by linarith [le_abs_self Cg])
  rw [abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < |Cg| + 1)]
  nlinarith [abs_nonneg (f n ω - F ω), abs_nonneg (g ω)]

lemma lim_prod {P : Measure Ω} [IsProbabilityMeasure P] {F1 F2 : ℕ → Ω → ℝ} {G1 G2 : Ω → ℝ}
    (h1 : TendstoInMeasure P F1 atTop G1) (h2 : TendstoInMeasure P F2 atTop G2)
    (hF1 : ∀ n, AEStronglyMeasurable (F1 n) P) (hF2 : ∀ n, AEStronglyMeasurable (F2 n) P)
    (B : ℝ) (hF14 : ∀ n, Integrable (fun ω => F1 n ω ^ 4) P ∧ ∫ ω, F1 n ω ^ 4 ∂P ≤ B)
    (hF24 : ∀ n, Integrable (fun ω => F2 n ω ^ 4) P ∧ ∫ ω, F2 n ω ^ 4 ∂P ≤ B)
    (hG1 : MemLp G1 4 P) (hG2 : MemLp G2 4 P)
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g P) (Cg : ℝ) (hgb : ∀ ω, |g ω| ≤ Cg) :
    Tendsto (fun n => ∫ ω, g ω * F1 n ω * F2 n ω ∂P) atTop
      (𝓝 (∫ ω, g ω * G1 ω * G2 ω ∂P)) := by
  have hpt : ∀ (x y z : ℝ), |x| ≤ Cg → (x * y * z) ^ 2 ≤ Cg ^ 2 * ((y ^ 4 + z ^ 4) / 2) := by
    intro x y z hx
    have h1 : x ^ 2 ≤ Cg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : (y * z) ^ 2 ≤ (y ^ 4 + z ^ 4) / 2 := by nlinarith [sq_nonneg (y ^ 2 - z ^ 2)]
    rw [show x * y * z = x * (y * z) by ring, mul_pow]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms1, hms1, hae1⟩ := (h1.comp hns).exists_seq_tendsto_ae
  obtain ⟨ms2, hms2, hae2⟩ :=
    (h2.comp (hns.comp hms1.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun i => ms1 (ms2 i), ?_⟩
  have hae : ∀ᵐ ω ∂P, Tendsto (fun i => g ω * F1 (ns (ms1 (ms2 i))) ω * F2 (ns (ms1 (ms2 i))) ω)
      atTop (𝓝 (g ω * G1 ω * G2 ω)) := by
    filter_upwards [hae1, hae2] with ω hω1 hω2
    exact ((hω1.comp hms2.tendsto_atTop).const_mul (g ω)).mul hω2
  have hmeas : ∀ i, AEStronglyMeasurable
      (fun ω => g ω * F1 (ns (ms1 (ms2 i))) ω * F2 (ns (ms1 (ms2 i))) ω) P :=
    fun i => (hg.mul (hF1 _)).mul (hF2 _)
  have hG4 : Integrable (fun ω => (G1 ω ^ 4 + G2 ω ^ 4) / 2) P :=
    ((fourth_integrable hG1).add (fourth_integrable hG2)).div_const 2
  refine vitali hmeas ((hg.mul hG1.1).mul hG2.1) (tendstoInMeasure_of_tendsto_ae hmeas hae)
    (Cg ^ 2 * B) (fun i => ?_) (fun i => ?_) ?_
  · exact (((hF14 _).1.add (hF24 _).1).div_const 2 |>.const_mul (Cg ^ 2)).mono'
      ((hmeas i).pow 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt _ _ _ (hgb ω))
  · have hint : Integrable (fun ω => Cg ^ 2 * ((F1 (ns (ms1 (ms2 i))) ω ^ 4 +
        F2 (ns (ms1 (ms2 i))) ω ^ 4) / 2)) P :=
      (((hF14 (ns (ms1 (ms2 i)))).1.add (hF24 (ns (ms1 (ms2 i)))).1).div_const 2
      |>.const_mul (Cg ^ 2))
    have hi : Integrable (fun ω => (g ω * F1 (ns (ms1 (ms2 i))) ω *
        F2 (ns (ms1 (ms2 i))) ω) ^ 2) P :=
      hint.mono' ((hmeas i).pow 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt _ _ _ (hgb ω))
    refine (integral_mono hi hint fun ω => hpt _ _ _ (hgb ω)).trans ?_
    rw [integral_const_mul, integral_div, integral_add (hF14 _).1 (hF24 _).1]
    have := (hF14 (ns (ms1 (ms2 i)))).2
    have := (hF24 (ns (ms1 (ms2 i)))).2
    have hCg : 0 ≤ Cg ^ 2 := sq_nonneg _
    nlinarith
  · exact (hG4.const_mul (Cg ^ 2)).mono' (((hg.mul hG1.1).mul hG2.1).pow 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt _ _ _ (hgb ω))

lemma abs_le_amgm (C η y : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    C * |y| ≤ C / (2 * η) * y ^ 2 + C * η / 2 := by
  have h : |y| ≤ y ^ 2 / (2 * η) + η / 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|y| - η), sq_abs y]
  calc C * |y| ≤ C * (y ^ 2 / (2 * η) + η / 2) := mul_le_mul_of_nonneg_left h hC
    _ = C / (2 * η) * y ^ 2 + C * η / 2 := by ring

lemma qv_pt (C η Δ t u lo hi A A' H H' S S' : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hu1 : t < u) (hu2 : u ≤ t + Δ)
    (hS : lo < u → u ≤ hi → H = S ∧ |S| ≤ C) (hS' : lo < u → u ≤ hi → H' = S' ∧ |S'| ≤ C) :
    |(if lo ≤ t ∧ t < hi then clip C A else 0) * (if lo ≤ t ∧ t < hi then clip C A' else 0) -
      (if lo < u ∧ u ≤ hi then S else 0) * (if lo < u ∧ u ≤ hi then S' else 0)| ≤
      C / (2 * η) * ((A - H) ^ 2 + (A' - H') ^ 2) + C * η +
        (if lo < u ∧ u ≤ lo + Δ then C ^ 2 else 0) +
        (if hi < u ∧ u ≤ hi + Δ then C ^ 2 else 0) := by
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hi1 : 0 ≤ (if lo < u ∧ u ≤ lo + Δ then C ^ 2 else 0) := by split_ifs <;> linarith
  have hi2 : 0 ≤ (if hi < u ∧ u ≤ hi + Δ then C ^ 2 else 0) := by split_ifs <;> linarith
  have hq : 0 ≤ C / (2 * η) * ((A - H) ^ 2 + (A' - H') ^ 2) := by positivity
  have hCη : 0 ≤ C * η := by positivity
  by_cases ht : lo ≤ t ∧ t < hi
  · by_cases hu : lo < u ∧ u ≤ hi
    · rw [if_pos ht, if_pos ht, if_pos hu, if_pos hu]
      obtain ⟨rfl, hSC⟩ := hS hu.1 hu.2
      obtain ⟨rfl, hSC'⟩ := hS' hu.1 hu.2
      have e : clip C A * clip C A' - H * H' =
          clip C A * (clip C A' - H') + H' * (clip C A - H) := by ring
      have h1 : |clip C A * (clip C A' - H')| ≤ C * |A' - H'| := by
        rw [abs_mul]
        exact mul_le_mul (abs_clip_le hC _) (clip_sub_le _ _ hSC') (abs_nonneg _) hC
      have h2 : |H' * (clip C A - H)| ≤ C * |A - H| := by
        rw [abs_mul]
        exact mul_le_mul hSC' (clip_sub_le _ _ hSC) (abs_nonneg _) hC
      have h3 := abs_le_amgm C η (A' - H') hC hη
      have h4 := abs_le_amgm C η (A - H) hC hη
      rw [e]
      calc _ ≤ |clip C A * (clip C A' - H')| + |H' * (clip C A - H)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    · rw [if_pos ht, if_pos ht, if_neg hu, if_neg hu, mul_zero, sub_zero]
      have hu' : hi < u := by
        by_contra hc; push Not at hc; exact hu ⟨by linarith [ht.1], hc⟩
      rw [if_pos (show hi < u ∧ u ≤ hi + Δ from ⟨hu', by linarith [ht.2]⟩)]
      have : |clip C A * clip C A'| ≤ C ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (abs_clip_le hC _) (abs_clip_le hC _) (abs_nonneg _) hC
      linarith
  · rw [if_neg ht, if_neg ht, zero_mul, zero_sub, abs_neg]
    by_cases hu : lo < u ∧ u ≤ hi
    · rw [if_pos hu, if_pos hu]
      have hSC := (hS hu.1 hu.2).2
      have hSC' := (hS' hu.1 hu.2).2
      have htlo : t < lo := by
        by_contra hc; push Not at hc; exact ht ⟨hc, by linarith [hu.2]⟩
      rw [if_pos (show lo < u ∧ u ≤ lo + Δ from ⟨hu.1, by linarith⟩)]
      have : |S * S'| ≤ C ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hSC hSC' (abs_nonneg _) hC
      linarith
    · rw [if_neg hu, if_neg hu, mul_zero, abs_zero]
      linarith

lemma ind_Ioc_eq (lo hi u D : ℝ) :
    (Set.Ioc lo hi).indicator (fun _ => D) u = if lo < u ∧ u ≤ hi then D else 0 := by
  simp [Set.indicator, Set.mem_Ioc]

lemma ind_window_int_le {T : ℝ≥0} (x w D : ℝ) (hD : 0 ≤ D) (hw : 0 ≤ w) :
    ∫ u in Set.Ioc (0 : ℝ) T, (Set.Ioc x (x + w)).indicator (fun _ => D) u ≤ D * w := by
  rw [integral_indicator_const D measurableSet_Ioc, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [measureReal_restrict_apply measurableSet_Ioc]
  calc volume.real (Set.Ioc x (x + w) ∩ Set.Ioc 0 (T : ℝ))
      ≤ volume.real (Set.Ioc x (x + w)) := measureReal_mono Set.inter_subset_left (by simp)
    _ = w := by rw [Real.volume_real_Ioc_of_le (by linarith)]; ring

lemma qv_det {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ T)
    (a a' c c' : ℕ → Ω → ℝ) (ω : Ω) (h h' s s' : ℝ → ℝ)
    (hs : ContinuousOn s (Set.Icc lo hi)) (hs' : ContinuousOn s' (Set.Icc lo hi))
    (hS : ∀ u, lo < u → u ≤ hi → h u = s u ∧ |s u| ≤ C)
    (hS' : ∀ u, lo < u → u ≤ hi → h' u = s' u ∧ |s' u| ≤ C)
    (hint : IntegrableOn (fun u => (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2)
      (Set.Ioc 0 (T : ℝ)))
    (hint' : IntegrableOn (fun u => (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2)
      (Set.Ioc 0 (T : ℝ)))
    (hc : ∀ j, c j ω = if lo ≤ (j : ℝ) * T / 2 ^ n ∧ (j : ℝ) * T / 2 ^ n < hi then
      clip C (a j ω) else 0)
    (hc' : ∀ j, c' j ω = if lo ≤ (j : ℝ) * T / 2 ^ n ∧ (j : ℝ) * T / 2 ^ n < hi then
      clip C (a' j ω) else 0) :
    |∑ j ∈ Finset.range (2 ^ n), c j ω * c' j ω * ((T : ℝ) / 2 ^ n) -
        ∫ u in lo..hi, s u * s' u| ≤
      (C / 2 * ((∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
        ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2)) / η +
      C * T * η + 2 * C ^ 2 * ((T : ℝ) / 2 ^ n) := by
  have hT0 : (0 : ℝ) ≤ T := NNReal.coe_nonneg T
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (T : ℝ) / 2 ^ n := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  set f : ℝ → ℝ := fun u =>
    EthierKurtz.itoStepValue T n c u ω * EthierKurtz.itoStepValue T n c' u ω with hf_def
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun u => s u * s' u) with hG_def
  have hf_int : IntegrableOn f (Set.Ioc 0 (T : ℝ)) := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := (∑ j ∈ Finset.range (2 ^ n), |c j ω|) * ∑ j ∈ Finset.range (2 ^ n), |c' j ω|))
      ((stepValue_measurable T n c ω).mul (stepValue_measurable T n c' ω)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_stepValue_le T n c u ω) (abs_stepValue_le T n c' u ω) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hG_int : IntegrableOn G (Set.Ioc 0 (T : ℝ)) := by
    have h1 : IntegrableOn (fun u => s u * s' u) (Set.Ioc lo hi) :=
      ((hs.mul hs').integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ioc).2 h1).integrableOn
  have e1 : ∑ j ∈ Finset.range (2 ^ n), c j ω * c' j ω * ((T : ℝ) / 2 ^ n) =
      ∫ u in Set.Ioc 0 (T : ℝ), f u := by
    rw [← stepValue_mul_integral, intervalIntegral.integral_of_le hT0]
  have e2 : ∫ u in lo..hi, s u * s' u = ∫ u in Set.Ioc 0 (T : ℝ), G u := by
    rw [intervalIntegral.integral_of_le hlohi, hG_def, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioc hlo hhi)]
  rw [e1, e2, ← integral_sub hf_int hG_int]
  set X : ℝ → ℝ := fun u => (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2 with hX
  set X' : ℝ → ℝ := fun u => (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2 with hX'
  set b1 : ℝ → ℝ := fun u => C / (2 * η) * (X u + X' u)
  set b3 : ℝ → ℝ := (Set.Ioc lo (lo + Δ)).indicator (fun _ => C ^ 2)
  set b4 : ℝ → ℝ := (Set.Ioc hi (hi + Δ)).indicator (fun _ => C ^ 2)
  have hb1 : IntegrableOn b1 (Set.Ioc 0 (T : ℝ)) := (hint.add hint').const_mul _
  have hb2 : IntegrableOn (fun _ : ℝ => C * η) (Set.Ioc 0 (T : ℝ)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hb3 : IntegrableOn b3 (Set.Ioc 0 (T : ℝ)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C ^ 2)).indicator measurableSet_Ioc
  have hb4 : IntegrableOn b4 (Set.Ioc 0 (T : ℝ)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C ^ 2)).indicator measurableSet_Ioc
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) T, |f u - G u| ≤ b1 u + C * η + b3 u + b4 u := by
    intro u hu
    obtain ⟨j, hj, h1, h2⟩ := exists_cell hT n hu.1 hu.2
    simp only [hf_def, hG_def, b1, b3, b4, hX, hX']
    rw [stepValue_of_mem T n c ω j hj u h1 h2, stepValue_of_mem T n c' ω j hj u h1 h2,
      stepValue_of_mem T n a ω j hj u h1 h2, stepValue_of_mem T n a' ω j hj u h1 h2,
      hc j, hc' j, ind_Ioc_eq, ind_Ioc_eq]
    have eG : (Set.Ioc lo hi).indicator (fun u => s u * s' u) u =
        (if lo < u ∧ u ≤ hi then s u else 0) * (if lo < u ∧ u ≤ hi then s' u else 0) := by
      rw [Set.indicator_apply]; simp only [Set.mem_Ioc]; split_ifs <;> simp
    rw [eG]
    have h2' : u ≤ (j : ℝ) * T / 2 ^ n + Δ := by rw [hΔ]; linarith [h2, show
      ((j : ℝ) + 1) * T / 2 ^ n = j * T / 2 ^ n + T / 2 ^ n by ring]
    have := qv_pt C η Δ ((j : ℝ) * T / 2 ^ n) u lo hi (a j ω) (a' j ω) (h u) (h' u) (s u) (s' u)
      hC hη h1 h2' (hS u) (hS' u)
    linarith
  calc |∫ u in Set.Ioc 0 (T : ℝ), (f u - G u)|
      ≤ ∫ u in Set.Ioc 0 (T : ℝ), |f u - G u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Ioc 0 (T : ℝ), (b1 u + C * η + b3 u + b4 u) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (((hb1.add hb2).add hb3).add hb4) (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
    _ = (∫ u in Set.Ioc 0 (T : ℝ), b1 u) + (∫ u in Set.Ioc 0 (T : ℝ), C * η) +
          (∫ u in Set.Ioc 0 (T : ℝ), b3 u) + ∫ u in Set.Ioc 0 (T : ℝ), b4 u := by
        rw [integral_add (f := fun u => b1 u + C * η + b3 u) (g := b4) ((hb1.add hb2).add hb3) hb4,
          integral_add (f := fun u => b1 u + C * η) (g := b3) (hb1.add hb2) hb3,
          integral_add (f := b1) (g := fun _ => C * η) hb1 hb2]
    _ ≤ _ := by
        have i1 : ∫ u in Set.Ioc 0 (T : ℝ), b1 u = C / (2 * η) *
            ((∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
              ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2) := by
          rw [intervalIntegral.integral_of_le hT0, intervalIntegral.integral_of_le hT0,
            ← integral_add hint hint', ← integral_const_mul]
        have i2 : ∫ u in Set.Ioc 0 (T : ℝ), C * η = T * (C * η) := by
          rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
            Real.volume_real_Ioc_of_le hT0, sub_zero]
        have i3 : ∫ u in Set.Ioc 0 (T : ℝ), b3 u ≤ C ^ 2 * Δ :=
          ind_window_int_le lo Δ (C ^ 2) (sq_nonneg C) hΔ0
        have i4 : ∫ u in Set.Ioc 0 (T : ℝ), b4 u ≤ C ^ 2 * Δ :=
          ind_window_int_le hi Δ (C ^ 2) (sq_nonneg C) hΔ0
        have e : C / (2 * η) *
            ((∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
              ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2) =
            (C / 2 * ((∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2) +
              ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a' u ω - h' u) ^ 2)) / η := by
          field_simp
        rw [i1, i2, e]
        nlinarith

end IG.Ito3

namespace IG.Ito3

set_option linter.unusedSectionVars false

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {𝔽 : Filtration ℝ≥0 m}

lemma tim_of_bound {P : Measure Ω} {f : ℕ → Ω → ℝ} {F : Ω → ℝ} {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => 0)) (M : ℝ) (hM : 0 ≤ M) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ η : ℝ, 0 < η → ∀ n ω, |f n ω - F ω| ≤ X n ω / η + M * η + e n) :
    TendstoInMeasure P f atTop F := by
  rw [tim_iff_abs] at hX ⊢
  intro ε hε
  set η : ℝ := ε / (3 * (M + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hMη : M * η ≤ ε / 3 := by
    rw [hη_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hev : ∀ᶠ n in atTop, e n < ε / 3 := he.eventually (gt_mem_nhds (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX (ε * η / 3) (by positivity)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have h1 := h η hη n ω
  have h2 : ε / 3 ≤ X n ω / η := by linarith
  rw [le_div_iff₀ hη] at h2
  exact (by linarith : ε * η / 3 ≤ X n ω).trans (le_abs_self _)

lemma Z_nonneg (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (h : ℝ → ℝ) (ω : Ω) :
    0 ≤ ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n a u ω - h u) ^ 2 :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) fun _ _ => sq_nonneg _

lemma two_pow_tendsto (T : ℝ≥0) (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((T : ℝ) / 2 ^ n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (T : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa using h.const_mul c

lemma ccoef_if {C : ℝ} {T : ℝ≥0} {n : ℕ} {A : Set Ω} {α β : Ω → ℝ≥0} (a : ℕ → Ω → ℝ)
    (ω : Ω) (hω : ω ∈ A) (j : ℕ) :
    ccoef C T n A α β a j ω = if (α ω : ℝ) ≤ (j : ℝ) * T / 2 ^ n ∧
      (j : ℝ) * T / 2 ^ n < β ω then clip C (a j ω) else 0 := by
  unfold ccoef cellEv
  have e : ((α ω : ℝ) ≤ (j : ℝ) * T / 2 ^ n ∧ (j : ℝ) * T / 2 ^ n < β ω) ↔
      (α ω ≤ grid T n j ∧ grid T n j < β ω) := by
    rw [← grid_coe, NNReal.coe_le_coe, NNReal.coe_lt_coe]
  by_cases h : (α ω : ℝ) ≤ (j : ℝ) * T / 2 ^ n ∧ (j : ℝ) * T / 2 ^ n < β ω
  · rw [if_pos h, Set.indicator_of_mem (show ω ∈ A ∩ {ω | α ω ≤ grid T n j} ∩ {ω | grid T n j < β ω} from
      ⟨⟨hω, (e.1 h).1⟩, (e.1 h).2⟩)]
  · rw [if_neg h, Set.indicator_of_notMem]
    exact fun hm => h (e.2 ⟨hm.1.2, hm.2⟩)

lemma ccoef_out {C : ℝ} {T : ℝ≥0} {n : ℕ} {A : Set Ω} {α β : Ω → ℝ≥0} (a : ℕ → Ω → ℝ)
    (ω : Ω) (hω : ω ∉ A) (j : ℕ) : ccoef C T n A α β a j ω = 0 := by
  unfold ccoef
  rw [Set.indicator_of_notMem (fun hm => hω (cellEv_sub T n A α β j hm))]

lemma R_conv {P : Measure Ω} {T : ℝ≥0} (hT : 0 < T)
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f f' : State d → ℝ) (hf : Continuous f) (hf' : Continuous f')
    (a a' : ℕ → ℕ → Ω → ℝ) (ha : Approx 𝔽 P T (Hof τ Y f) a)
    (ha' : Approx 𝔽 P T (Hof τ Y f') a')
    (hH2 : ∀ ω, IntervalIntegrable (fun u : ℝ => Hof τ Y f u.toNNReal ω ^ 2) volume 0 T)
    (hH2' : ∀ ω, IntervalIntegrable (fun u : ℝ => Hof τ Y f' u.toNNReal ω ^ 2) volume 0 T)
    {α β : Ω → ℝ≥0} (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hτA : ∀ ω ∈ A, τ ω ≤ α ω) (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → |f (Y s ω)| ≤ C ∧ |f' (Y s ω)| ≤ C) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (2 ^ n),
        ccoef C T n A α β (a n) j ω * ccoef C T n A α β (a' n) j ω * ((T : ℝ) / 2 ^ n))
      atTop (A.indicator (fun ω => ∫ u in (α ω : ℝ)..(β ω : ℝ),
        f (Y u.toNNReal ω) * f' (Y u.toNNReal ω))) := by
  have h0 : TendstoInMeasure P (fun n ω =>
      (∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n (a n) u ω - Hof τ Y f u.toNNReal ω) ^ 2) +
      ∫ u in (0 : ℝ)..T, (EthierKurtz.itoStepValue T n (a' n) u ω - Hof τ Y f' u.toNNReal ω) ^ 2)
      atTop (fun _ => 0) := by
    have := tim_add ha.2 ha'.2
    simp only [add_zero] at this
    exact this
  have hX := tim_smul h0 (C / 2)
  refine tim_of_bound hX (C * T) (by positivity) (two_pow_tendsto T (2 * C ^ 2))
    fun η hη n ω => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hτA ω hω)
    have hτr : (τ ω).toReal ≤ α ω := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top (hτA ω hω)
      simpa using this
    have hsub : Set.Icc (α ω : ℝ) (β ω) ⊆ Set.Ici (τ ω).toReal := fun u hu => hτr.trans hu.1
    have hS : ∀ (g : State d → ℝ), (∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → |g (Y s ω)| ≤ C) →
        ∀ u : ℝ, (α ω : ℝ) < u → u ≤ β ω →
        Hof τ Y g u.toNNReal ω = g (Y u.toNNReal ω) ∧ |g (Y u.toNNReal ω)| ≤ C := by
      intro g hg u h1 h2
      have hlt : α ω < u.toNNReal := toNNReal_lt h1
      refine ⟨?_, hg _ hlt.le (toNNReal_le h2)⟩
      unfold Hof
      rw [if_pos ((hτA ω hω).trans_lt (ENNReal.coe_lt_coe.2 hlt))]
    exact qv_det hT n C η hC hη (α ω) (β ω) (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.2 (hαβ ω)) (NNReal.coe_le_coe.2 (hβT ω)) (a n) (a' n)
      (ccoef C T n A α β (a n)) (ccoef C T n A α β (a' n)) ω
      (fun u => Hof τ Y f u.toNNReal ω) (fun u => Hof τ Y f' u.toNNReal ω)
      (fun u => f (Y u.toNNReal ω)) (fun u => f' (Y u.toNNReal ω))
      ((ind_contOn τ Y ω hτ (hcont ω) f hf).mono hsub)
      ((ind_contOn τ Y ω hτ (hcont ω) f' hf').mono hsub)
      (hS f fun s h1 h2 => (hfC ω hω s h1 h2).1) (hS f' fun s h1 h2 => (hfC ω hω s h1 h2).2)
      (Hof_sq_integrableOn τ Y ω (hcont ω) f hf T (hH2 ω) n (a n))
      (Hof_sq_integrableOn τ Y ω (hcont ω) f' hf' T (hH2' ω) n (a' n))
      (ccoef_if (a n) ω hω) (ccoef_if (a' n) ω hω)
  · rw [Set.indicator_of_notMem hω]
    simp only [ccoef_out _ ω hω, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    have := Z_nonneg T n (a n) (fun u => Hof τ Y f u.toNNReal ω) ω
    have := Z_nonneg T n (a' n) (fun u => Hof τ Y f' u.toNNReal ω) ω
    have : 0 ≤ (T : ℝ) / 2 ^ n := by positivity
    have : 0 ≤ C / 2 * ((∫ u in (0 : ℝ)..T,
        (EthierKurtz.itoStepValue T n (a n) u ω - Hof τ Y f u.toNNReal ω) ^ 2) +
        ∫ u in (0 : ℝ)..T,
        (EthierKurtz.itoStepValue T n (a' n) u ω - Hof τ Y f' u.toNNReal ω) ^ 2) := by positivity
    have : 0 ≤ (C / 2 * ((∫ u in (0 : ℝ)..T,
        (EthierKurtz.itoStepValue T n (a n) u ω - Hof τ Y f u.toNNReal ω) ^ 2) +
        ∫ u in (0 : ℝ)..T,
        (EthierKurtz.itoStepValue T n (a' n) u ω - Hof τ Y f' u.toNNReal ω) ^ 2)) / η := by
      positivity
    have : 0 ≤ C * T * η := by positivity
    have : 0 ≤ 2 * C ^ 2 * ((T : ℝ) / 2 ^ n) := by positivity
    linarith

lemma coef_meas' {T : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 T n a) {j : ℕ}
    (hj : j < 2 ^ n) : Measurable (a j) :=
  (ha.1 j hj).mono (𝔽.le _) le_rfl

lemma int2' {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P)
    (hg : MemLp g 4 P) : Integrable (fun ω => f ω * g ω) P := by
  have h2 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  exact (hf.mono_exponent h2).integrable_mul (hg.mono_exponent h2)

lemma coef_memLp' {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (ha : IsStepCoeff 𝔽 T n a) {j : ℕ} (hj : j < 2 ^ n) : MemLp (a j) 4 P := by
  obtain ⟨C, hC⟩ := ha.2
  exact MemLp.of_bound (coef_meas' ha hj).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC j hj ω)

lemma gcoef_step {T : ℝ≥0} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {A : Set Ω} {α β : Ω → ℝ≥0}
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hA : MeasurableSet[hα.measurableSpace] A)
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    {g : Ω → ℝ} (hg : Measurable[hα.measurableSpace] g) {Cg : ℝ} (hgb : ∀ ω, |g ω| ≤ Cg)
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 T n a) :
    IsStepCoeff 𝔽 T n (fun j ω => g ω * ccoef C T n A α β a j ω) := by
  have hc := ccoef_step (C := C) (A := A) (α := α) (β := β) hC
    (measurableSet_stop_inter hα hA) hβ ha
  refine ⟨fun j hj => ?_, Cg * C, fun j hj ω => ?_⟩
  · have e : (fun ω => g ω * ccoef C T n A α β a j ω) =
        fun ω => (if α ω ≤ grid T n j then g ω else 0) * ccoef C T n A α β a j ω := by
      funext ω
      by_cases h : α ω ≤ grid T n j
      · rw [if_pos h]
      · rw [if_neg h]
        unfold ccoef
        rw [Set.indicator_of_notMem (fun hm => h hm.1.2)]; ring
    show Measurable[𝔽 (grid T n j)] (fun ω => g ω * ccoef C T n A α β a j ω)
    rw [e]
    exact (measurable_ite_stop hα hg (grid T n j)).mul (hc.1 j hj)
  · rw [abs_mul]
    exact mul_le_mul (hgb ω) (abs_ccoef_le hC A α β a j ω) (abs_nonneg _)
      ((abs_nonneg _).trans (hgb ω))

lemma cov_id {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) (T : ℝ≥0) (n : ℕ) (c c' : Fin k → ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hc' : ∀ q, IsStepCoeff 𝔽 T n (c' q))
    (hgc : ∀ q, IsStepCoeff 𝔽 T n (fun j ω => g ω * c q j ω)) :
    ∫ ω, g ω * (∑ q, EthierKurtz.itoStepSum (coord W q) T n (c q) ω) *
        (∑ r, EthierKurtz.itoStepSum (coord W r) T n (c' r) ω) ∂P =
      ∫ ω, g ω * ∑ q, ∑ j ∈ Finset.range (2 ^ n), c q j ω * c' q j ω * ((T : ℝ) / 2 ^ n) ∂P := by
  have e1 : (fun ω => g ω * (∑ q, EthierKurtz.itoStepSum (coord W q) T n (c q) ω) *
        (∑ r, EthierKurtz.itoStepSum (coord W r) T n (c' r) ω)) =
      fun ω => ∑ q, ∑ r, EthierKurtz.itoStepSum (coord W q) T n
        (fun j ω => g ω * c q j ω) ω * EthierKurtz.itoStepSum (coord W r) T n (c' r) ω := by
    funext ω
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [stepSum_mul_left]; ring
  have e2 : (fun ω => g ω * ∑ q, ∑ j ∈ Finset.range (2 ^ n),
        c q j ω * c' q j ω * ((T : ℝ) / 2 ^ n)) =
      fun ω => ∑ q, ∑ j ∈ Finset.range (2 ^ n),
        (g ω * c q j ω) * c' q j ω * ((T : ℝ) / 2 ^ n) := by
    funext ω
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun r _ =>
      int2' (step_memLp P 𝔽 W hW q T n _ (hgc q)) (step_memLp P 𝔽 W hW r T n _ (hc' r))),
    integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun j hj =>
      (int2' (coef_memLp' (hgc q) (Finset.mem_range.1 hj))
        (coef_memLp' (hc' q) (Finset.mem_range.1 hj))).mul_const _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ (fun r _ =>
      int2' (step_memLp P 𝔽 W hW q T n _ (hgc q)) (step_memLp P 𝔽 W hW r T n _ (hc' r)))]
  simp only [step_cov P 𝔽 W hW q _ T n _ _ (hgc q) (hc' _)]
  rw [Finset.sum_ite_eq]
  simp

lemma mean_id {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → (Fin k → ℝ)}
    (hW : IsBrownianBasis P 𝔽 W) (T : ℝ≥0) (n : ℕ) (c : Fin k → ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hgc : ∀ q, IsStepCoeff 𝔽 T n (fun j ω => g ω * c q j ω)) :
    ∫ ω, g ω * (∑ q, EthierKurtz.itoStepSum (coord W q) T n (c q) ω) ∂P = 0 := by
  have e1 : (fun ω => g ω * (∑ q, EthierKurtz.itoStepSum (coord W q) T n (c q) ω)) =
      fun ω => ∑ q, EthierKurtz.itoStepSum (coord W q) T n (fun j ω => g ω * c q j ω) ω := by
    funext ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (stepSum_mul_left _ _ _ _ _ _).symm
  rw [e1, integral_finsetSum _ (fun q _ => (step_memLp P 𝔽 W hW q T n _ (hgc q)).integrable
    (by norm_num))]
  exact Finset.sum_eq_zero fun q _ => step_mean_zero P 𝔽 W hW q T n _ (hgc q)

lemma contOn_window (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f : State d → ℝ) (hf : Continuous f) {α β : Ω → ℝ≥0} (ω : Ω) (hτ : τ ω ≤ α ω) :
    ContinuousOn (fun u : ℝ => f (Y u.toNNReal ω)) (Set.Icc (α ω : ℝ) (β ω)) := by
  have hτ' : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
  have hτr : (τ ω).toReal ≤ α ω := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hτ
    simpa using this
  exact (ind_contOn τ Y ω hτ' (hcont ω) f hf).mono fun u hu => hτr.trans hu.1

lemma Q_conv {P : Measure Ω} {T : ℝ≥0} (hT : 0 < T)
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (f f' : Fin k → State d → ℝ) (hf : ∀ q, Continuous (f q)) (hf' : ∀ q, Continuous (f' q))
    (a a' : Fin k → ℕ → ℕ → Ω → ℝ) (ha : ∀ q, Approx 𝔽 P T (Hof τ Y (f q)) (a q))
    (ha' : ∀ q, Approx 𝔽 P T (Hof τ Y (f' q)) (a' q))
    (hH2 : ∀ q ω, IntervalIntegrable (fun u : ℝ => Hof τ Y (f q) u.toNNReal ω ^ 2) volume 0 T)
    (hH2' : ∀ q ω, IntervalIntegrable (fun u : ℝ => Hof τ Y (f' q) u.toNNReal ω ^ 2) volume 0 T)
    {α β : Ω → ℝ≥0} (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hτA : ∀ ω ∈ A, τ ω ≤ α ω) (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ∀ q,
      |f q (Y s ω)| ≤ C ∧ |f' q (Y s ω)| ≤ C) :
    TendstoInMeasure P (fun n ω => ∑ q, ∑ j ∈ Finset.range (2 ^ n),
        ccoef C T n A α β (a q n) j ω * ccoef C T n A α β (a' q n) j ω * ((T : ℝ) / 2 ^ n))
      atTop (A.indicator (fun ω => ∫ u in (α ω : ℝ)..(β ω : ℝ),
        ∑ q, f q (Y u.toNNReal ω) * f' q (Y u.toNNReal ω))) := by
  have h := tim_sum (P := P) Finset.univ fun q _ => R_conv hT τ Y hcont (f q) (f' q) (hf q)
    (hf' q) (a q) (a' q) (ha q) (ha' q) (hH2 q) (hH2' q) hαβ hβT A hτA C hC
    (fun ω hω s h1 h2 => hfC ω hω s h1 h2 q)
  refine h.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    rw [intervalIntegral.integral_finsetSum]
    intro q _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 (hαβ ω))]
    exact (contOn_window τ Y hcont (f q) (hf q) ω (hτA ω hω)).mul
      (contOn_window τ Y hcont (f' q) (hf' q) ω (hτA ω hω))
  · simp [Set.indicator_of_notMem hω]

lemma Q_bound {T : ℝ≥0} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (A : Set Ω) (α β : Ω → ℝ≥0)
    (a a' : Fin k → ℕ → Ω → ℝ) (ω : Ω) :
    |∑ q, ∑ j ∈ Finset.range (2 ^ n),
        ccoef C T n A α β (a q) j ω * ccoef C T n A α β (a' q) j ω * ((T : ℝ) / 2 ^ n)| ≤
      k * C ^ 2 * T := by
  have hΔ : 0 ≤ (T : ℝ) / 2 ^ n := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ q : Fin k, |∑ j ∈ Finset.range (2 ^ n),
      ccoef C T n A α β (a q) j ω * ccoef C T n A α β (a' q) j ω * ((T : ℝ) / 2 ^ n)| ≤
      C ^ 2 * T := by
    intro q
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ j ∈ Finset.range (2 ^ n), |ccoef C T n A α β (a q) j ω *
        ccoef C T n A α β (a' q) j ω * ((T : ℝ) / 2 ^ n)| ≤ C ^ 2 * ((T : ℝ) / 2 ^ n) := by
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg hΔ, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_ccoef_le hC A α β _ j ω)
        (abs_ccoef_le hC A α β _ j ω) (abs_nonneg _) hC) hΔ
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  refine (Finset.sum_le_sum fun q _ => this q).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma V_bound (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d) (f f' : Fin k → State d → ℝ)
    {T : ℝ≥0} {α β : Ω → ℝ≥0} (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ∀ q,
      |f q (Y s ω)| ≤ C ∧ |f' q (Y s ω)| ≤ C) (ω : Ω) :
    |A.indicator (fun ω => ∫ u in (α ω : ℝ)..(β ω : ℝ),
        ∑ q, f q (Y u.toNNReal ω) * f' q (Y u.toNNReal ω)) ω| ≤ k * C ^ 2 * T := by
  have hk : (0 : ℝ) ≤ k * C ^ 2 * T := by positivity
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (α ω : ℝ))
      (b := (β ω : ℝ)) (C := k * C ^ 2)
      (f := fun u : ℝ => ∑ q, f q (Y u.toNNReal ω) * f' q (Y u.toNNReal ω)) (by
      intro u hu
      rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 (hαβ ω))] at hu
      have hlt : α ω < u.toNNReal := toNNReal_lt hu.1
      have hle : u.toNNReal ≤ β ω := toNNReal_le hu.2
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun q _ => ?_).trans (le_of_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [abs_mul, sq]
      exact mul_le_mul (hfC ω hω _ hlt.le hle q).1 (hfC ω hω _ hlt.le hle q).2 (abs_nonneg _) hC)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hαβ ω)))]
    have := NNReal.coe_le_coe.2 (hβT ω)
    have := NNReal.coe_nonneg (α ω)
    have hk2 : 0 ≤ (k : ℝ) * C ^ 2 := by positivity
    nlinarith
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact hk

lemma D1_abstract {P : Measure Ω} [IsProbabilityMeasure P] {I : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hI : TendstoInMeasure P I atTop G) (hIm : ∀ n, AEStronglyMeasurable (I n) P) (B : ℝ)
    (hI4 : ∀ n, Integrable (fun ω => I n ω ^ 4) P ∧ ∫ ω, I n ω ^ 4 ∂P ≤ B)
    (hG4 : MemLp G 4 P) (g : Ω → ℝ) (hgm : AEStronglyMeasurable g P) (Cg : ℝ)
    (hgb : ∀ ω, |g ω| ≤ Cg) (hzero : ∀ n, ∫ ω, g ω * I n ω ∂P = 0) :
    ∫ ω, g ω * G ω ∂P = 0 := by
  have hv := vitali (F := fun n ω => g ω * I n ω) (G := fun ω => g ω * G ω)
    (fun n => hgm.mul (hIm n)) (hgm.mul hG4.1) (tim_mul_bdd hI g Cg hgb)
    (Cg ^ 2 * (B + 1)) (fun n => (sq_mul_le (hIm n) (hI4 n).1 hgm Cg hgb).1)
    (fun n => (sq_mul_le (hIm n) (hI4 n).1 hgm Cg hgb).2.trans (by
      have : 0 ≤ Cg ^ 2 := sq_nonneg _
      have := (hI4 n).2
      nlinarith))
    (sq_mul_le hG4.1 (fourth_integrable hG4) hgm Cg hgb).1
  simp only [hzero] at hv
  exact (tendsto_nhds_unique tendsto_const_nhds hv).symm

lemma D2_abstract {P : Measure Ω} [IsProbabilityMeasure P] {I I' Q : ℕ → Ω → ℝ}
    {G G' V : Ω → ℝ}
    (hI : TendstoInMeasure P I atTop G) (hI' : TendstoInMeasure P I' atTop G')
    (hIm : ∀ n, AEStronglyMeasurable (I n) P) (hIm' : ∀ n, AEStronglyMeasurable (I' n) P)
    (B : ℝ) (hI4 : ∀ n, Integrable (fun ω => I n ω ^ 4) P ∧ ∫ ω, I n ω ^ 4 ∂P ≤ B)
    (hI4' : ∀ n, Integrable (fun ω => I' n ω ^ 4) P ∧ ∫ ω, I' n ω ^ 4 ∂P ≤ B)
    (hG4 : MemLp G 4 P) (hG4' : MemLp G' 4 P)
    (hQ : TendstoInMeasure P Q atTop V) (hQm : ∀ n, AEStronglyMeasurable (Q n) P) (L : ℝ)
    (hQb : ∀ n ω, |Q n ω| ≤ L) (hVb : ∀ ω, |V ω| ≤ L)
    (g : Ω → ℝ) (hgm : AEStronglyMeasurable g P) (Cg : ℝ)
    (hgb : ∀ ω, |g ω| ≤ Cg) (hid : ∀ n, ∫ ω, g ω * I n ω * I' n ω ∂P = ∫ ω, g ω * Q n ω ∂P) :
    ∫ ω, g ω * G ω * G' ω ∂P = ∫ ω, g ω * V ω ∂P := by
  have h1 := lim_prod hI hI' hIm hIm' B hI4 hI4' hG4 hG4' g hgm Cg hgb
  simp only [hid] at h1
  have hVm : AEStronglyMeasurable V P := hQ.aestronglyMeasurable hQm
  have hb : ∀ (x : Ω → ℝ), (∀ ω, |x ω| ≤ L) → ∀ ω, ‖(g ω * x ω) ^ 2‖ ≤ (Cg * L) ^ 2 := by
    intro x hx ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hgb ω) (hx ω) (abs_nonneg _) ((abs_nonneg _).trans (hgb ω))) 2
  have h2 := vitali (F := fun n ω => g ω * Q n ω) (G := fun ω => g ω * V ω)
    (fun n => hgm.mul (hQm n)) (hgm.mul hVm) (tim_mul_bdd hQ g Cg hgb) ((Cg * L) ^ 2)
    (fun n => Integrable.of_bound ((hgm.mul (hQm n)).pow 2) _ (ae_of_all _ (hb _ (hQb n))))
    (fun n => by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
        (integrable_const ((Cg * L) ^ 2)) (ae_of_all _ fun ω => ?_)).trans (by simp)
      have := hb _ (hQb n) ω
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this)
    (Integrable.of_bound ((hgm.mul hVm).pow 2) _ (ae_of_all _ (hb _ hVb)))
  exact tendsto_nhds_unique h1 h2

lemma C4_le (Cs : ℝ) : max Cs 0 ^ 4 ≤ Cs ^ 4 := by
  rcases le_total 0 Cs with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow (by norm_num)]; positivity

lemma B_tendsto (T' h : ℝ≥0) (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((h : ℝ) + T' / 2 ^ n) ^ 2) atTop (𝓝 (c * (h : ℝ) ^ 2)) := by
  have h0 : Tendsto (fun n : ℕ => (T' : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using two_pow_tendsto T' 1
  have := (((tendsto_const_nhds (x := (h : ℝ))).add h0).pow 2).const_mul c
  simpa using this

lemma B_unif (T' : ℝ≥0) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    c * ((T' : ℝ) + T' / 2 ^ n) ^ 2 ≤ c * (2 * T') ^ 2 := by
  have h1 : (T' : ℝ) / 2 ^ n ≤ T' :=
    div_le_self (NNReal.coe_nonneg _) (one_le_pow₀ (by norm_num))
  have h2 : (0 : ℝ) ≤ T' / 2 ^ n := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hc

lemma incr_core {P : Measure Ω} {W : ℝ≥0 → Ω → (Fin k → ℝ)} (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (α β : Ω → ℝ≥0)
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω)
    (R Cs : ℝ) (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ‖Y s ω‖ ≤ R)
    (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs)
    (g : Ω → ℝ) (hg : StronglyMeasurable[hα.measurableSpace] g)
    (hgb : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) :
    (∀ p, MemLp (fun ω => A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω) 4 P) ∧
    (∀ p, ∫ ω, g ω * A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω ∂P = 0) ∧
    (∀ p p', ∫ ω, g ω *
        A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω *
        A.indicator (fun ω => mart b τ ζ Y (β ω) ω p' - mart b τ ζ Y (α ω) ω p') ω ∂P =
      ∫ ω, g ω * A.indicator (fun ω => ∫ u in (α ω : ℝ)..(β ω : ℝ),
          ∑ q, σ (Y u.toNNReal ω) p q * σ (Y u.toNNReal ω) p' q) ω ∂P) ∧
    (∀ (s₀ h : ℝ≥0), (∀ ω, s₀ ≤ α ω ∧ β ω ≤ s₀ + h) → ∀ p,
      ∫ ω, (A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω) ^ 4 ∂P ≤
        6 * (k : ℝ) ^ 4 * Cs ^ 4 * (h : ℝ) ^ 2) := by
  have := hW.1
  obtain ⟨hcont, hmeasY, -, J, hJ, hsde⟩ := hY
  obtain ⟨K, hbL, hσL⟩ := hbσ
  have hb : Continuous b := hbL.continuous
  obtain ⟨Cg, hgb⟩ := hgb
  obtain ⟨T', hT'def⟩ : ∃ T' : ℝ≥0, T' = T + 1 := ⟨_, rfl⟩
  have hT' : 0 < T' := by rw [hT'def]; exact add_pos_of_nonneg_of_pos zero_le one_pos
  have hβT' : ∀ ω, β ω ≤ T' := fun ω => (hβT ω).trans (by rw [hT'def]; exact le_self_add)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max Cs 0 := ⟨_, rfl⟩
  have hC : 0 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hσC : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ∀ p q, |σ (Y s ω) p q| ≤ C :=
    fun ω hω s h1 h2 p q => (hCs _ (hR ω hω s h1 h2) p q).trans (by rw [hCdef]; exact le_max_left _ _)
  choose a ha1 ha2 ha3 ha4 using fun p q => (hJ p q).2 T'
  have hJ' : ∀ p q, EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q)
      (Hof τ Y (fun y => σ y p q)) (J p q) := fun p q => hJ p q
  have happ : ∀ p q, Approx 𝔽 P T' (Hof τ Y (fun y => σ y p q)) (a p q) :=
    fun p q => ⟨fun n => ⟨ha1 p q n, ha2 p q n⟩, ha3 p q⟩
  have hsde' : ∀ p, ∀ s : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ (s : ℝ≥0∞) →
      Y s ω p = ζ ω p + (∫ u in (0 : ℝ)..(s : ℝ),
        if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) + ∑ q, J p q s ω :=
    fun p s => (hsde s).mono fun ω h hτ => h hτ p
  have hmeasY' : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0) :=
    fun s => (hmeasY s).mono (𝔽.le s) le_rfl
  have hAα : ∀ s : ℝ≥0, MeasurableSet[𝔽 s] (A ∩ {ω | α ω ≤ s}) := measurableSet_stop_inter hα hA
  have hstep : ∀ p q n, IsStepCoeff 𝔽 T' n (ccoef C T' n A α β (a p q n)) :=
    fun p q n => ccoef_step hC hAα hβ ((happ p q).1 n)
  have hgm : AEStronglyMeasurable g P := (hg.mono hα.measurableSpace_le).aestronglyMeasurable
  have hgstep : ∀ p q n, IsStepCoeff 𝔽 T' n
      (fun j ω => g ω * ccoef C T' n A α β (a p q n) j ω) :=
    fun p q n => gcoef_step hC hα hA hβ hg.measurable hgb ((happ p q).1 n)

  have hIconv : ∀ p, TendstoInMeasure P
      (fun n ω => ∑ q, EthierKurtz.itoStepSum (coord W q) T' n (ccoef C T' n A α β (a p q n)) ω)
      atTop (A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p)) :=
    fun p => I_conv hW hT' b hb σ K hσL τ ζ Y hcont hmeasY' p (J p) (hJ' p) (hsde' p) (a p)
      (happ p) hα hβ hαβ hβT' A hA hτα C hC (fun ω hω s h1 h2 q => hσC ω hω s h1 h2 p q)
  have hIm : ∀ p n, AEStronglyMeasurable (fun ω => ∑ q, EthierKurtz.itoStepSum (coord W q) T' n
      (ccoef C T' n A α β (a p q n)) ω) P := fun p n =>
    (memLp_finsetSum _ fun q _ => step_memLp P 𝔽 W hW q T' n _ (hstep p q n)).1
  have hI4 : ∀ p n (s₀ h : ℝ≥0), (∀ ω, s₀ ≤ α ω ∧ β ω ≤ s₀ + h) →
      Integrable (fun ω => (∑ q, EthierKurtz.itoStepSum (coord W q) T' n
        (ccoef C T' n A α β (a p q n)) ω) ^ 4) P ∧
      ∫ ω, (∑ q, EthierKurtz.itoStepSum (coord W q) T' n
        (ccoef C T' n A α β (a p q n)) ω) ^ 4 ∂P ≤
        6 * (k : ℝ) ^ 4 * C ^ 4 * ((h : ℝ) + T' / 2 ^ n) ^ 2 :=
    fun p n s₀ h hwin => I_fourth hW hT' hC hAα hβ n (fun q => a p q n)
      (fun q => (happ p q).1 n) s₀ h hwin
  have hcpos : (0 : ℝ) ≤ 6 * (k : ℝ) ^ 4 * C ^ 4 := by positivity
  have hwin0 : ∀ ω, (0 : ℝ≥0) ≤ α ω ∧ β ω ≤ 0 + T' := fun ω => ⟨zero_le, by simpa using hβT' ω⟩
  have hI4u : ∀ p n,
      Integrable (fun ω => (∑ q, EthierKurtz.itoStepSum (coord W q) T' n
        (ccoef C T' n A α β (a p q n)) ω) ^ 4) P ∧
      ∫ ω, (∑ q, EthierKurtz.itoStepSum (coord W q) T' n
        (ccoef C T' n A α β (a p q n)) ω) ^ 4 ∂P ≤ 6 * (k : ℝ) ^ 4 * C ^ 4 * (2 * T') ^ 2 :=
    fun p n => ⟨(hI4 p n 0 T' hwin0).1,
      (hI4 p n 0 T' hwin0).2.trans (B_unif T' _ hcpos n)⟩
  have hfat : ∀ (s₀ h : ℝ≥0), (∀ ω, s₀ ≤ α ω ∧ β ω ≤ s₀ + h) → ∀ p,
      MemLp (A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p)) 4 P ∧
      ∫ ω, (A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p)) ω ^ 4 ∂P ≤
        6 * (k : ℝ) ^ 4 * C ^ 4 * (h : ℝ) ^ 2 :=
    fun s₀ h hwin p => fatou4 (hIm p) (hIconv p) _ _ (B_tendsto T' h _)
      (fun n => (hI4 p n s₀ h hwin).1) (fun n => (hI4 p n s₀ h hwin).2)
  have hwinT : ∀ ω, (0 : ℝ≥0) ≤ α ω ∧ β ω ≤ 0 + T' := hwin0
  have hmem : ∀ p, MemLp (A.indicator
      (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p)) 4 P :=
    fun p => (hfat 0 T' hwinT p).1
  refine ⟨hmem, fun p => ?_, fun p p' => ?_, fun s₀ h hwin p => ?_⟩
  · exact D1_abstract (hIconv p) (hIm p) _ (hI4u p) (hmem p) g hgm Cg hgb
      (fun n => mean_id hW T' n (fun q => ccoef C T' n A α β (a p q n)) g
        (fun q => hgstep p q n))
  · refine D2_abstract (hIconv p) (hIconv p') (hIm p) (hIm p') _ (hI4u p) (hI4u p')
      (hmem p) (hmem p')
      (Q_conv hT' τ Y hcont (fun q y => σ y p q) (fun q y => σ y p' q)
        (fun q => (hσL p q).continuous) (fun q => (hσL p' q).continuous) (a p) (a p')
        (happ p) (happ p') (fun q ω => (hJ p q).1 T' ω) (fun q ω => (hJ p' q).1 T' ω)
        hαβ hβT' A hτα C hC (fun ω hω s h1 h2 q => ⟨hσC ω hω s h1 h2 p q, hσC ω hω s h1 h2 p' q⟩))
      (fun n => (Finset.measurable_sum _ fun q _ => Finset.measurable_sum _ fun j hj =>
        ((coef_meas' (hstep p q n) (Finset.mem_range.1 hj)).mul
          (coef_meas' (hstep p' q n) (Finset.mem_range.1 hj))).mul_const _).aestronglyMeasurable)
      (k * C ^ 2 * T')
      (fun n ω => Q_bound hC A α β (fun q => a p q n) (fun q => a p' q n) ω)
      (V_bound τ Y (fun q y => σ y p q) (fun q y => σ y p' q) hαβ hβT' A C hC
        (fun ω hω s h1 h2 q => ⟨hσC ω hω s h1 h2 p q, hσC ω hω s h1 h2 p' q⟩))
      g hgm Cg hgb (fun n => cov_id hW T' n _ _ g (fun q => hstep p' q n) (fun q => hgstep p q n))
  · refine (hfat s₀ h hwin p).2.trans ?_
    have h4 : C ^ 4 ≤ Cs ^ 4 := by rw [hCdef]; exact C4_le Cs
    have : 0 ≤ 6 * (k : ℝ) ^ 4 * (h : ℝ) ^ 2 := by positivity
    nlinarith

end IG.Ito3

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

theorem incr_props (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (α β : Ω → ℝ≥0)
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω)
    (R Cs : ℝ) (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ‖Y s ω‖ ≤ R)
    (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs)
    (g : Ω → ℝ) (hg : StronglyMeasurable[hα.measurableSpace] g)
    (hgb : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) :
    (∀ p, MemLp (fun ω => A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω) 4 P) ∧
    (∀ p, ∫ ω, g ω * A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω ∂P = 0) ∧
    (∀ p p', ∫ ω, g ω *
        A.indicator (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω *
        A.indicator (fun ω => mart b τ ζ Y (β ω) ω p' - mart b τ ζ Y (α ω) ω p') ω ∂P =
      ∫ ω, g ω * A.indicator (fun ω => ∫ u in (α ω : ℝ)..(β ω : ℝ),
          ∑ q, σ (Y u.toNNReal ω) p q * σ (Y u.toNNReal ω) p' q) ω ∂P) ∧
    (∀ (s₀ h : ℝ≥0), (∀ ω, s₀ ≤ α ω ∧ β ω ≤ s₀ + h) → ∀ p,
      ∫ ω, (A.indicator
        (fun ω => mart b τ ζ Y (β ω) ω p - mart b τ ζ Y (α ω) ω p) ω) ^ 4 ∂P ≤
        6 * (k : ℝ) ^ 4 * Cs ^ 4 * (h : ℝ) ^ 2) := by
  exact Ito3.incr_core hW b σ hbσ τ ζ Y hY α β hα hβ hαβ T hβT A hA hτα R Cs hR hCs g hg hgb

end IG
end


