-- Prove2me | Definitions.hex_b4.hex_40.Def_DRSB_SICore
-- name    : DRSB_SICore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:57.178863+00:00
-- url     : https://prove2.me/theorems/b4402de7-86c1-4851-94f5-bd0c6a630db8
-- title:
--   Exponential identity, isometry and moment bounds for stochastic integrals
-- statement:
--   For $I=\int\varphi\,dM$ with $|\varphi|\le B$: the conditional exponential identity $\mathbb E[\mathbf 1_G e^{c(I_t-I_s)-\frac{c^2}{2}\int_s^t\varphi^2a}]=\mathbb P(G)$, conditional mean zero and isometry, and the exponential moment bound $e^{\frac{c^2}{2}B^2S(t-s)}$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_89.hex_81.Def_DRSB_SIDef
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
section sicore_helpers
theorem sicore_grid_mono (D : MD T 𝓕 Q) (n : ℕ) : Monotone (fun k : ℕ => D.grid n k) := by
  intro j k hjk
  unfold grid pr
  apply Set.monotone_projIcc
  have hT := D.hT
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  gcongr
theorem sicore_grid_zero (D : MD T 𝓕 Q) (n : ℕ) : D.grid n 0 = D.t0 := by
  apply Subtype.ext
  simp [grid, pr, t0]
theorem sicore_grid_top (D : MD T 𝓕 Q) (n : ℕ) : D.grid n (2 ^ n) = D.tT := by
  apply Subtype.ext
  have : ((2 : ℕ) ^ n : ℕ) * T / 2 ^ n = T := by
    push_cast; field_simp
  simp only [grid, pr, tT]
  rw [show (((2 ^ n : ℕ) : ℝ)) * T / 2 ^ n = T by push_cast; field_simp]
  simp
theorem sicore_t0_le (D : MD T 𝓕 Q) (s : Set.Icc (0 : ℝ) T) : D.t0 ≤ s := by
  show (0 : ℝ) ≤ s
  exact s.2.1
theorem sicore_simpleEval_cell (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (k : ℕ) (hk : k < 2 ^ n)
    (s : Set.Icc (0 : ℝ) T) (h1 : D.grid n k < s) (h2 : s ≤ D.grid n (k + 1)) (ω : Ω) :
    D.simpleEval n ξ s ω = ξ k ω := by
  unfold simpleEval
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · simp [h1, h2]
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with hj | hj
    · have : D.grid n (j + 1) ≤ D.grid n k := sicore_grid_mono D n (by omega)
      have : ¬ s ≤ D.grid n (j + 1) := fun h' => absurd (lt_of_lt_of_le h1 (h'.trans this)) (lt_irrefl _)
      simp [this]
    · have : D.grid n (k + 1) ≤ D.grid n j := sicore_grid_mono D n (by omega)
      have : ¬ D.grid n j < s := fun h' => absurd (lt_of_lt_of_le h' (h2.trans this)) (lt_irrefl _)
      simp [this]
theorem sicore_simpleEval_cases (D : MD T 𝓕 Q) (n : ℕ) (s : Set.Icc (0 : ℝ) T) :
    (∃ k < 2 ^ n, ∀ (ξ : ℕ → Ω → ℝ) ω, D.simpleEval n ξ s ω = ξ k ω) ∨
      (∀ (ξ : ℕ → Ω → ℝ) ω, D.simpleEval n ξ s ω = 0) := by
  by_cases h : ∃ k < 2 ^ n, D.grid n k < s ∧ s ≤ D.grid n (k + 1)
  · obtain ⟨k, hk, h1, h2⟩ := h
    exact Or.inl ⟨k, hk, fun ξ ω => sicore_simpleEval_cell D n ξ k hk s h1 h2 ω⟩
  · refine Or.inr fun ξ ω => ?_
    unfold simpleEval
    apply Finset.sum_eq_zero
    intro j hj
    have : ¬ (D.grid n j < s ∧ s ≤ D.grid n (j + 1)) := fun h' =>
      h ⟨j, Finset.mem_range.1 hj, h'⟩
    simp [this]
theorem sicore_elemInt_cell (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (k : ℕ) (hk : k < 2 ^ n)
    (r r' : Set.Icc (0 : ℝ) T) (h0 : D.grid n k ≤ r) (h1 : r ≤ r') (h2 : r' ≤ D.grid n (k + 1))
    (ω : Ω) :
    D.elemInt n ξ r' ω - D.elemInt n ξ r ω = ξ k ω * (D.M r' ω - D.M r ω) := by
  unfold elemInt
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · rw [min_eq_right h2, min_eq_left (h0.trans h1), min_eq_right (h1.trans h2), min_eq_left h0]
    ring
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with hj | hj
    · have e1 : D.grid n (j + 1) ≤ D.grid n k := sicore_grid_mono D n (by omega)
      have e2 : D.grid n j ≤ D.grid n k := sicore_grid_mono D n (by omega)
      rw [min_eq_left (e1.trans (h0.trans h1)), min_eq_left (e2.trans (h0.trans h1)),
        min_eq_left (e1.trans h0), min_eq_left (e2.trans h0)]
      ring
    · have e1 : D.grid n (k + 1) ≤ D.grid n (j + 1) := sicore_grid_mono D n (by omega)
      have e2 : D.grid n (k + 1) ≤ D.grid n j := sicore_grid_mono D n (by omega)
      rw [min_eq_right (h2.trans e1), min_eq_right (h2.trans e2),
        min_eq_right ((h1.trans h2).trans e1), min_eq_right ((h1.trans h2).trans e2)]
      ring
theorem sicore_elemInt_t0 (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    D.elemInt n ξ D.t0 ω = 0 := by
  unfold elemInt
  apply Finset.sum_eq_zero
  intro j _
  rw [min_eq_right (sicore_t0_le D _), min_eq_right (sicore_t0_le D _)]
  ring
theorem sicore_measurable_pr (D : MD T 𝓕 Q) : Measurable D.pr := by
  unfold pr; exact continuous_projIcc.measurable
theorem sicore_prog_joint (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) : Measurable (fun p : ℝ × Ω => f (D.pr p.1) p.2) := by
  have h := hf D.tT
  let g : ℝ × Ω → Set.Iic D.tT × Ω := fun p => (⟨D.pr p.1, (D.pr p.1).2.2⟩, p.2)
  have hg : @Measurable (ℝ × Ω) (Set.Iic D.tT × Ω) _
      (Subtype.instMeasurableSpace.prod (𝓕 D.tT)) g := by
    apply @Measurable.prodMk
    · exact ((sicore_measurable_pr D).comp measurable_fst).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le D.tT)
  exact (h.comp_measurable hg).measurable
theorem sicore_prog_section (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (ω : Ω) : Measurable (fun u : ℝ => f (D.pr u) ω) :=
  (sicore_prog_joint D hf).comp (measurable_id.prodMk measurable_const)
theorem sicore_simple_joint (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (fun p : ℝ × Ω => D.simpleEval n ξ (D.pr p.1) p.2) := by
  unfold simpleEval
  apply Finset.measurable_sum
  intro k _
  apply Measurable.ite _ ((hξ k).comp measurable_snd) measurable_const
  have hm : Measurable (fun p : ℝ × Ω => D.pr p.1) := (sicore_measurable_pr D).comp measurable_fst
  exact (measurableSet_lt (f := fun _ : ℝ × Ω => D.grid n k) (g := fun p : ℝ × Ω => D.pr p.1)
    measurable_const hm).inter (measurableSet_le (f := fun p : ℝ × Ω => D.pr p.1)
    (g := fun _ : ℝ × Ω => D.grid n (k + 1)) hm measurable_const)
theorem sicore_measurable_intervalIntegral (F : ℝ × Ω → ℝ) (hF : Measurable F) (s t : ℝ) :
    Measurable (fun ω => ∫ u in s..t, F (u, ω)) := by
  simp only [intervalIntegral]
  apply Measurable.sub
  · exact (hF.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s t))).measurable
  · exact (hF.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc t s))).measurable
theorem sicore_a_joint (D : MD T 𝓕 Q) : Measurable (fun p : ℝ × Ω => D.a (D.pr p.1) p.2) :=
  sicore_prog_joint D D.a_prog
theorem sicore_qv_measurable (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hφ : Measurable (fun p : ℝ × Ω => φ (D.pr p.1) p.2)) (s t : ℝ) :
    Measurable (D.qv φ s t) := by
  unfold qv
  exact sicore_measurable_intervalIntegral (fun p : ℝ × Ω => φ (D.pr p.1) p.2 ^ 2 * D.a (D.pr p.1) p.2)
    ((hφ.pow_const 2).mul (sicore_a_joint D)) s t
theorem sicore_tower (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (g f : Ω → ℝ≥0∞)
    (hg : Measurable[mΩ] g) (hf : Measurable[m] f)
    (hgH : ∀ H, MeasurableSet[m] H → ∫⁻ ω in H, g ω ∂Q = Q H) :
    ∫⁻ ω, f ω * g ω ∂Q = ∫⁻ ω, f ω ∂Q := by
  have htrim : (Q.withDensity g).trim hm = Q.trim hm := by
    ext H hH
    rw [trim_measurableSet_eq hm hH, trim_measurableSet_eq hm hH, withDensity_apply _ (hm H hH)]
    exact hgH H hH
  have h1 : ∫⁻ ω, f ω ∂(Q.withDensity g) = ∫⁻ ω, (g * f) ω ∂Q :=
    lintegral_withDensity_eq_lintegral_mul Q hg (hf.mono hm le_rfl)
  calc ∫⁻ ω, f ω * g ω ∂Q = ∫⁻ ω, (g * f) ω ∂Q := by
          congr 1; funext ω; simp [mul_comm]
    _ = ∫⁻ ω, f ω ∂(Q.withDensity g) := h1.symm
    _ = ∫⁻ ω, f ω ∂((Q.withDensity g).trim hm) := (lintegral_trim hm hf).symm
    _ = ∫⁻ ω, f ω ∂(Q.trim hm) := by rw [htrim]
    _ = ∫⁻ ω, f ω ∂Q := lintegral_trim hm hf
theorem sicore_A_meas (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 t] (fun ω => D.A t ω) := by
  have h1 := D.mart2.1 t
  have h2 := D.mart.1 t
  have : (fun ω => D.A t ω) = fun ω => D.M t ω ^ 2 -
      (D.M t ω ^ 2 - ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω) := by
    funext ω; simp [A, pr]
  rw [this]
  exact (h2.pow 2).sub h1
theorem sicore_elemInt_meas (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ξ k)) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 t] (D.elemInt n ξ t) := by
  unfold elemInt
  have : (fun ω => ∑ k ∈ Finset.range (2 ^ n),
      ξ k ω * (D.M (min (D.grid n (k + 1)) t) ω - D.M (min (D.grid n k) t) ω)) =
      ∑ k ∈ Finset.range (2 ^ n), fun ω =>
      ξ k ω * (D.M (min (D.grid n (k + 1)) t) ω - D.M (min (D.grid n k) t) ω) := by
    funext ω; simp [Finset.sum_apply]
  rw [this]
  apply Finset.stronglyMeasurable_sum
  intro k _
  by_cases hk : D.grid n k ≤ t
  · apply StronglyMeasurable.mul
    · exact (hξ k).mono (𝓕.mono hk)
    · exact ((D.mart.1 _).mono (𝓕.mono (min_le_right _ _))).sub
        ((D.mart.1 _).mono (𝓕.mono (min_le_right _ _)))
  · replace hk := not_le.mp hk
    have h1 : min (D.grid n (k + 1)) t = t :=
      min_eq_right (hk.le.trans (sicore_grid_mono D n (Nat.le_succ k)))
    have h2 : min (D.grid n k) t = t := min_eq_right hk.le
    have : (fun ω => ξ k ω * (D.M (min (D.grid n (k + 1)) t) ω - D.M (min (D.grid n k) t) ω))
        = fun _ => 0 := by
      funext ω; rw [h1, h2]; ring
    rw [this]; exact stronglyMeasurable_const
theorem sicore_ii (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ u, |f u| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hf.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs]
  exact (hC u).trans (le_abs_self C)
theorem sicore_a_bound (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (ω : Ω) : |D.a t ω| ≤ D.S := by
  rw [abs_of_nonneg (D.a_nonneg t ω)]; exact D.a_le t ω
theorem sicore_qv_add (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hφ : ∀ ω, Measurable (fun u : ℝ => φ (D.pr u) ω)) (C : ℝ) (hC : ∀ s ω, |φ s ω| ≤ C)
    (r r' r'' : ℝ) (ω : Ω) :
    D.qv φ r r'' ω = D.qv φ r r' ω + D.qv φ r' r'' ω := by
  unfold qv
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume a b :=
    fun a b => sicore_ii (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
      (((hφ ω).pow_const 2).mul (sicore_prog_section D D.a_prog ω)) (C ^ 2 * D.S)
      (fun u => by
        show |φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω| ≤ C ^ 2 * D.S
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2) (sicore_a_bound D _ _)
          (abs_nonneg _) (by nlinarith [abs_nonneg (φ (D.pr u) ω), hC (D.pr u) ω])) a b
  rw [intervalIntegral.integral_add_adjacent_intervals (hint r r') (hint r' r'')]
theorem sicore_simple_bound (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k ω, |ξ k ω| ≤ C) (s : Set.Icc (0 : ℝ) T) (ω : Ω) : |D.simpleEval n ξ s ω| ≤ C := by
  rcases sicore_simpleEval_cases D n s with ⟨k, _, hk⟩ | h
  · rw [hk]; exact hC k ω
  · rw [h]; simpa using hC0
def sicore_CP (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (c : ℝ) (r r' : Set.Icc (0 : ℝ) T) :
    Prop :=
  StronglyMeasurable[𝓕 r'] (D.qv (D.simpleEval n ξ) r r') ∧
  ∀ G, MeasurableSet[𝓕 r] G → ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.elemInt n ξ r' ω
      - D.elemInt n ξ r ω) - c ^ 2 / 2 * D.qv (D.simpleEval n ξ) r r' ω)) ∂Q = Q G
theorem sicore_CP_refl (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (c : ℝ) (r : Set.Icc (0 : ℝ) T) :
    D.sicore_CP n ξ c r r := by
  have h0 : D.qv (D.simpleEval n ξ) r r = fun _ => 0 := by
    funext ω; simp [qv]
  refine ⟨by rw [h0]; exact stronglyMeasurable_const, fun G _ => ?_⟩
  rw [h0]
  simp
theorem sicore_CP_trans (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξm : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ξ k)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k ω, |ξ k ω| ≤ C) (c : ℝ) {r r' r'' : Set.Icc (0 : ℝ) T} (h12 : r ≤ r')
    (h23 : r' ≤ r'') (h1 : D.sicore_CP n ξ c r r') (h2 : D.sicore_CP n ξ c r' r'') :
    D.sicore_CP n ξ c r r'' := by
  have hsec : ∀ ω, Measurable (fun u : ℝ => D.simpleEval n ξ (D.pr u) ω) := fun ω =>
    (sicore_simple_joint D n ξ (fun k => ((hξm k).mono (𝓕.le _)).measurable)).comp
      (measurable_id.prodMk measurable_const)
  have hadd : ∀ ω, D.qv (D.simpleEval n ξ) r r'' ω =
      D.qv (D.simpleEval n ξ) r r' ω + D.qv (D.simpleEval n ξ) r' r'' ω := fun ω =>
    sicore_qv_add D _ hsec C (fun s ω => sicore_simple_bound D n ξ C hC0 hC s ω) _ _ _ ω
  have hqv : D.qv (D.simpleEval n ξ) r r'' =
      fun ω => D.qv (D.simpleEval n ξ) r r' ω + D.qv (D.simpleEval n ξ) r' r'' ω := funext hadd
  refine ⟨by rw [hqv]; exact (h1.1.mono (𝓕.mono h23)).add h2.1, fun G hG => ?_⟩
  set F1 : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (c * (D.elemInt n ξ r' ω
      - D.elemInt n ξ r ω) - c ^ 2 / 2 * D.qv (D.simpleEval n ξ) r r' ω)) with hF1
  set F2 : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (c * (D.elemInt n ξ r'' ω
      - D.elemInt n ξ r' ω) - c ^ 2 / 2 * D.qv (D.simpleEval n ξ) r' r'' ω)) with hF2
  have hprod : ∀ ω, ENNReal.ofReal (Real.exp (c * (D.elemInt n ξ r'' ω
      - D.elemInt n ξ r ω) - c ^ 2 / 2 * D.qv (D.simpleEval n ξ) r r'' ω)) = F1 ω * F2 ω := by
    intro ω
    rw [hF1, hF2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hadd ω]
    congr 2; ring
  simp_rw [hprod]
  have hF1m : Measurable[𝓕 r'] F1 := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    exact ((((sicore_elemInt_meas D n ξ hξm r').sub
      ((sicore_elemInt_meas D n ξ hξm r).mono (𝓕.mono h12))).const_mul c).sub
      (h1.1.const_mul _)).measurable
  have hF2m : Measurable F2 := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    exact (((((sicore_elemInt_meas D n ξ hξm r'').sub
      ((sicore_elemInt_meas D n ξ hξm r').mono (𝓕.mono h23))).const_mul c).sub
      (h2.1.const_mul _)).mono (𝓕.le _)).measurable
  have hGm : MeasurableSet[𝓕 r'] G := 𝓕.mono h12 G hG
  rw [← lintegral_indicator (𝓕.le r G hG)]
  have : G.indicator (fun ω => F1 ω * F2 ω) = fun ω => G.indicator F1 ω * F2 ω := by
    funext ω; by_cases h : ω ∈ G <;> simp [h]
  rw [this, sicore_tower (𝓕 r') (𝓕.le r') F2 (G.indicator F1) hF2m (hF1m.indicator hGm) h2.2,
    lintegral_indicator (𝓕.le r G hG)]
  exact h1.2 G hG
theorem sicore_pr_coe (D : MD T 𝓕 Q) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ T) : (D.pr u : ℝ) = u := by
  simp [pr, Set.projIcc_of_mem _ ⟨h0, h1⟩]
theorem sicore_CP_cell (D : MD T 𝓕 Q) [IsProbabilityMeasure Q] (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξm : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ξ k)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k ω, |ξ k ω| ≤ C) (c : ℝ) (k : ℕ) (hk : k < 2 ^ n) {r r' : Set.Icc (0 : ℝ) T}
    (h0 : D.grid n k ≤ r) (h1 : r ≤ r') (h2 : r' ≤ D.grid n (k + 1)) :
    D.sicore_CP n ξ c r r' := by
  have hqv : ∀ ω, D.qv (D.simpleEval n ξ) r r' ω = ξ k ω ^ 2 * (D.A r' ω - D.A r ω) := by
    intro ω
    have hAi : ∀ a b : ℝ, IntervalIntegrable (fun u => D.a (D.pr u) ω) volume a b := fun a b =>
      sicore_ii _ (sicore_prog_section D D.a_prog ω) D.S (fun u => sicore_a_bound D _ _) a b
    unfold qv A
    rw [intervalIntegral.integral_interval_sub_left (hAi 0 r') (hAi 0 r),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun u hu => ?_
    have h1' : (r : ℝ) ≤ r' := h1
    rw [Set.uIoc_of_le h1'] at hu
    have hu0 : 0 ≤ u := le_trans r.2.1 hu.1.le
    have huT : u ≤ T := le_trans hu.2 r'.2.2
    have hpu := sicore_pr_coe D u hu0 huT
    have hk1 : D.grid n k < D.pr u := by
      rw [← Subtype.coe_lt_coe, hpu]; exact lt_of_le_of_lt (Subtype.coe_le_coe.2 h0) hu.1
    have hk2 : D.pr u ≤ D.grid n (k + 1) := by
      rw [← Subtype.coe_le_coe, hpu]; exact le_trans hu.2 (Subtype.coe_le_coe.2 h2)
    rw [sicore_simpleEval_cell D n ξ k hk _ hk1 hk2]
  have hqvf : D.qv (D.simpleEval n ξ) r r' = fun ω => ξ k ω ^ 2 * (D.A r' ω - D.A r ω) :=
    funext hqv
  refine ⟨?_, fun G hG => ?_⟩
  · rw [hqvf]
    exact (((hξm k).mono (𝓕.mono (h0.trans h1))).pow 2).mul
      ((sicore_A_meas D r').sub ((sicore_A_meas D r).mono (𝓕.mono h1)))
  · have := D.lexp r r' h1 (fun ω => c * ξ k ω) (((hξm k).mono (𝓕.mono h0)).const_mul c)
      (|c| * C) (fun ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC k ω) (abs_nonneg c))
      G hG
    rw [← this]
    congr 1; funext ω
    rw [hqv ω, sicore_elemInt_cell D n ξ k hk r r' h0 h1 h2 ω]
    congr 2; ring
theorem sicore_simple_CP (D : MD T 𝓕 Q) [IsProbabilityMeasure Q] (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξm : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ξ k)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k ω, |ξ k ω| ≤ C) (c : ℝ) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    D.sicore_CP n ξ c s t := by
  let f : ℕ → Set.Icc (0 : ℝ) T := fun m => max s (min t (D.grid n m))
  have hf_mono : Monotone f := fun a b hab =>
    max_le_max le_rfl (min_le_min le_rfl (sicore_grid_mono D n hab))
  have hf0 : f 0 = s := by
    show max s (min t (D.grid n 0)) = s
    rw [sicore_grid_zero, min_eq_right (sicore_t0_le D t), max_eq_left (sicore_t0_le D s)]
  have hftop : f (2 ^ n) = t := by
    show max s (min t (D.grid n (2 ^ n))) = t
    rw [sicore_grid_top, min_eq_left (show t ≤ D.tT from t.2.2), max_eq_right hst]
  have hcase : ∀ m, f m = f (m + 1) ∨ (D.grid n m ≤ f m ∧ f (m + 1) ≤ D.grid n (m + 1)) := by
    intro m
    have hg := sicore_grid_mono D n (Nat.le_succ m)
    by_cases h1 : D.grid n (m + 1) ≤ s
    · left
      show max s (min t (D.grid n m)) = max s (min t (D.grid n (m + 1)))
      rw [max_eq_left ((min_le_right _ _).trans (hg.trans h1)),
        max_eq_left ((min_le_right _ _).trans h1)]
    · by_cases h2 : t ≤ D.grid n m
      · left
        show max s (min t (D.grid n m)) = max s (min t (D.grid n (m + 1)))
        rw [min_eq_left h2, min_eq_left (h2.trans hg)]
      · right
        have h1' := not_le.mp h1
        have h2' := not_le.mp h2
        exact ⟨le_max_of_le_right (le_min h2'.le le_rfl), max_le h1'.le (min_le_right _ _)⟩
  have key : ∀ m ≤ 2 ^ n, D.sicore_CP n ξ c s (f m) := by
    intro m
    induction m with
    | zero => intro _; rw [hf0]; exact sicore_CP_refl D n ξ c s
    | succ m ih =>
      intro hm
      have hm' : m < 2 ^ n := hm
      refine sicore_CP_trans D n ξ hξm C hC0 hC c (le_max_left _ _) (hf_mono (Nat.le_succ m))
        (ih hm'.le) ?_
      rcases hcase m with heq | ⟨h0, h2⟩
      · rw [← heq]; exact sicore_CP_refl D n ξ c _
      · exact sicore_CP_cell D n ξ hξm C hC0 hC c m hm' h0 (hf_mono (Nat.le_succ m)) h2
  have := key (2 ^ n) le_rfl
  rwa [hftop] at this
theorem sicore_exp_abs_le (y : ℝ) : Real.exp (2 * |y|) ≤ Real.exp (2 * y) + Real.exp (-2 * y) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-2 * y)]
  · rw [abs_of_nonpos h]; have : 2 * -y = -2 * y := by ring
    rw [this]; linarith [Real.exp_pos (2 * y)]
theorem sicore_moments {μ : Measure Ω} [IsFiniteMeasure μ] (Y q : Ω → ℝ) (hY : Measurable Y)
    (hq : Measurable q) (K : ℝ) (hK : 0 ≤ K) (hq0 : ∀ ω, 0 ≤ q ω) (hqK : ∀ ω, q ω ≤ K)
    (h : ∀ c : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Y ω - c ^ 2 / 2 * q ω)) ∂μ = μ Set.univ) :
    Integrable (fun ω => Y ω ^ 2) μ ∧ ∫ ω, Y ω ∂μ = 0 ∧ ∫ ω, (Y ω ^ 2 - q ω) ∂μ = 0 := by
  have hexp : ∀ c, Integrable (fun ω => Real.exp (c * Y ω)) μ := by
    intro c
    refine ⟨(Real.measurable_exp.comp (hY.const_mul c)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Y ω)) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c ^ 2 / 2 * K)) *
            ENNReal.ofReal (Real.exp (c * Y ω - c ^ 2 / 2 * q ω)) ∂μ := by
          apply lintegral_mono; intro ω
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          have := hqK ω
          nlinarith [sq_nonneg c]
      _ = ENNReal.ofReal (Real.exp (c ^ 2 / 2 * K)) * μ Set.univ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h c]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = 6 + 2 * K ^ 2 + 2 * K := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  obtain ⟨b, hb⟩ : ∃ b : Ω → ℝ, ∀ ω, b ω = Cb * (Real.exp (2 * Y ω) + Real.exp (-2 * Y ω)) :=
    ⟨_, fun _ => rfl⟩
  have hbint : Integrable b μ := by
    have : b = fun ω => Cb * (Real.exp (2 * Y ω) + Real.exp (-2 * Y ω)) := funext hb
    rw [this]; exact ((hexp 2).add (hexp (-2))).const_mul Cb
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Ω → ℝ, ∀ c ω, F c ω = Real.exp (c * Y ω - c ^ 2 / 2 * q ω) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → Ω → ℝ, ∀ c ω, F' c ω = (Y ω - c * q ω) * F c ω :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨F'', hF''⟩ : ∃ F'' : ℝ → Ω → ℝ, ∀ c ω, F'' c ω = ((Y ω - c * q ω) ^ 2 - q ω) * F c ω :=
    ⟨_, fun _ _ => rfl⟩
  have hFm : ∀ c, Measurable (F c) := fun c => by
    have : F c = fun ω => Real.exp (c * Y ω - c ^ 2 / 2 * q ω) := funext (hF c)
    rw [this]; exact Real.measurable_exp.comp ((hY.const_mul c).sub (hq.const_mul _))
  have hF'm : ∀ c, Measurable (F' c) := fun c => by
    have : F' c = fun ω => (Y ω - c * q ω) * F c ω := funext (hF' c)
    rw [this]; exact (hY.sub (hq.const_mul c)).mul (hFm c)
  have hF''m : ∀ c, Measurable (F'' c) := fun c => by
    have : F'' c = fun ω => ((Y ω - c * q ω) ^ 2 - q ω) * F c ω := funext (hF'' c)
    rw [this]; exact (((hY.sub (hq.const_mul c)).pow_const 2).sub hq).mul (hFm c)
  have hd1 : ∀ c ω, HasDerivAt (fun c => F c ω) (F' c ω) c := by
    intro c ω
    have hd : HasDerivAt (fun c => c * Y ω - c ^ 2 / 2 * q ω) (Y ω - c * q ω) c :=
      (((hasDerivAt_id c).mul_const (Y ω)).sub
        (((hasDerivAt_pow 2 c).div_const 2).mul_const (q ω))).congr_deriv (by norm_num)
    have e : (fun c => F c ω) = fun c => Real.exp (c * Y ω - c ^ 2 / 2 * q ω) :=
      funext fun c => hF c ω
    rw [e, hF', hF]
    exact hd.exp.congr_deriv (by ring)
  have hd2 : ∀ c ω, HasDerivAt (fun c => F' c ω) (F'' c ω) c := by
    intro c ω
    have hl : HasDerivAt (fun c => Y ω - c * q ω) (-q ω) c :=
      ((hasDerivAt_const c (Y ω)).sub ((hasDerivAt_id c).mul_const (q ω))).congr_deriv
        (by simp)
    have e : (fun c => F' c ω) = fun c => (Y ω - c * q ω) * F c ω := funext fun c => hF' c ω
    rw [e, hF'']
    exact (hl.mul (hd1 c ω)).congr_deriv (by rw [hF']; ring)
  have hFle : ∀ c, |c| < 1 → ∀ ω, F c ω ≤ Real.exp |Y ω| := by
    intro c hc ω
    rw [hF]
    apply Real.exp_le_exp.2
    have h1 : c * Y ω ≤ |Y ω| := by
      calc c * Y ω ≤ |c * Y ω| := le_abs_self _
        _ = |c| * |Y ω| := abs_mul _ _
        _ ≤ 1 * |Y ω| := by gcongr
        _ = |Y ω| := one_mul _
    have := hq0 ω
    nlinarith [sq_nonneg c]
  have hFpos : ∀ c ω, 0 ≤ F c ω := fun c ω => by rw [hF]; exact (Real.exp_pos _).le
  have hbase : ∀ ω, |Y ω| * Real.exp |Y ω| ≤ Real.exp (2 * |Y ω|) ∧
      Y ω ^ 2 * Real.exp |Y ω| ≤ 2 * Real.exp (2 * |Y ω|) ∧
      Real.exp |Y ω| ≤ Real.exp (2 * |Y ω|) := by
    intro ω
    have e2 : Real.exp (2 * |Y ω|) = Real.exp |Y ω| * Real.exp |Y ω| := by
      rw [← Real.exp_add]; ring_nf
    have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg (Y ω))
    have hp := Real.exp_pos |Y ω|
    have ha := abs_nonneg (Y ω)
    have hsq : Y ω ^ 2 = |Y ω| ^ 2 := (sq_abs _).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [e2]; apply mul_le_mul_of_nonneg_right _ hp.le; nlinarith
    · rw [e2, hsq]; nlinarith
    · rw [e2]; nlinarith
  have hbnd : ∀ c, |c| < 1 → ∀ ω, |F' c ω| ≤ b ω ∧ |F'' c ω| ≤ b ω := by
    intro c hc ω
    have hFc := hFle c hc ω
    have hF0 : 0 ≤ F c ω := hFpos c ω
    have hY1 : |Y ω - c * q ω| ≤ |Y ω| + K := by
      calc |Y ω - c * q ω| ≤ |Y ω| + |c * q ω| := abs_sub _ _
        _ ≤ |Y ω| + K := by
          rw [abs_mul, abs_of_nonneg (hq0 ω)]
          have := hqK ω; have := hq0 ω
          nlinarith [abs_nonneg c]
    obtain ⟨b1, b2, b3⟩ := hbase ω
    have he := sicore_exp_abs_le (Y ω)
    have hea := Real.exp_pos (2 * |Y ω|)
    have hpos : 0 ≤ Real.exp |Y ω| := (Real.exp_pos _).le
    have ha := abs_nonneg (Y ω)
    constructor
    · rw [hF', abs_mul, abs_of_nonneg hF0, hb]
      calc |Y ω - c * q ω| * F c ω ≤ (|Y ω| + K) * Real.exp |Y ω| :=
            mul_le_mul hY1 hFc hF0 (by linarith)
        _ ≤ Cb * Real.exp (2 * |Y ω|) := by rw [hCb]; nlinarith
        _ ≤ Cb * (Real.exp (2 * Y ω) + Real.exp (-2 * Y ω)) :=
            mul_le_mul_of_nonneg_left he hCb0
    · rw [hF'', abs_mul, abs_of_nonneg hF0, hb]
      have hY2 : |(Y ω - c * q ω) ^ 2 - q ω| ≤ 2 * Y ω ^ 2 + 2 * K ^ 2 + K := by
        have h1 : (Y ω - c * q ω) ^ 2 ≤ (|Y ω| + K) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY1 2
        have := hq0 ω; have := hqK ω
        have h2 : (|Y ω| + K) ^ 2 ≤ 2 * Y ω ^ 2 + 2 * K ^ 2 := by
          rw [← sq_abs (Y ω)]; nlinarith [sq_nonneg (|Y ω| - K)]
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Y ω - c * q ω)]
      calc |(Y ω - c * q ω) ^ 2 - q ω| * F c ω
          ≤ (2 * Y ω ^ 2 + 2 * K ^ 2 + K) * Real.exp |Y ω| :=
            mul_le_mul hY2 hFc hF0 (by positivity)
        _ ≤ Cb * Real.exp (2 * |Y ω|) := by rw [hCb]; nlinarith
        _ ≤ Cb * (Real.exp (2 * Y ω) + Real.exp (-2 * Y ω)) :=
            mul_le_mul_of_nonneg_left he hCb0
  have hFint : ∀ c, Integrable (F c) μ := by
    intro c
    refine (hexp c).mono (hFm c).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hFpos c ω),
      abs_of_pos (Real.exp_pos _), hF]
    apply Real.exp_le_exp.2
    have := hq0 ω; nlinarith [sq_nonneg c]
  have hball : ∀ c₀, |c₀| < 1 / 2 → Metric.ball c₀ (1 / 2) ⊆ Metric.ball (0 : ℝ) 1 := by
    intro c₀ hc₀ x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    rw [sub_zero]
    calc |x| = |(x - c₀) + c₀| := by ring_nf
      _ ≤ |x - c₀| + |c₀| := abs_add_le _ _
      _ < 1 := by linarith
  have hderiv1 : ∀ c₀, |c₀| < 1 / 2 →
      HasDerivAt (fun c => ∫ ω, F c ω ∂μ) (∫ ω, F' c₀ ω ∂μ) c₀ := by
    intro c₀ hc₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := b)
      (Metric.ball_mem_nhds c₀ (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun c => (hFm c).aestronglyMeasurable) (hFint c₀)
      (hF'm c₀).aestronglyMeasurable (ae_of_all _ fun ω x hx => ?_) hbint
      (ae_of_all _ fun ω x _ => hd1 x ω)).2
    have hx' := hball c₀ hc₀ hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx'
    rw [Real.norm_eq_abs]; exact (hbnd x hx' ω).1
  have hconst : ∀ c, ∫ ω, F c ω ∂μ = (μ Set.univ).toReal := by
    intro c
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hFpos c ω)
      (hFm c).aestronglyMeasurable]
    rw [← h c]
    congr 2; funext ω; rw [hF]
  have hfun : (fun c => ∫ ω, F c ω ∂μ) = fun _ => (μ Set.univ).toReal := funext hconst
  have hzero1 : ∀ c₀, |c₀| < 1 / 2 → ∫ ω, F' c₀ ω ∂μ = 0 := by
    intro c₀ hc₀
    have := hderiv1 c₀ hc₀
    rw [hfun] at this
    exact this.unique (hasDerivAt_const _ _)
  have hF'0 : ∀ ω, F' 0 ω = Y ω := fun ω => by rw [hF', hF]; simp
  have hF''0 : ∀ ω, F'' 0 ω = Y ω ^ 2 - q ω := fun ω => by rw [hF'', hF]; simp
  have hb0 := hbnd 0 (by simp)
  have hY2int : Integrable (fun ω => Y ω ^ 2) μ := by
    have hqint : Integrable q μ := by
      refine (integrable_const K).mono hq.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hq0 ω), abs_of_nonneg hK]
      exact hqK ω
    have h2 : Integrable (fun ω => Y ω ^ 2 - q ω) μ := by
      refine hbint.mono ((hY.pow_const 2).sub hq).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have h1 := (hb0 ω).2
      rw [hF''0] at h1
      rw [Real.norm_eq_abs]
      exact h1.trans (le_abs_self _)
    refine (h2.add hqint).congr (ae_of_all _ fun ω => ?_)
    simp
  refine ⟨hY2int, ?_, ?_⟩
  · rw [← hzero1 0 (by norm_num)]
    exact integral_congr_ae (ae_of_all _ fun ω => (hF'0 ω).symm)
  · have hF'0int : Integrable (F' 0) μ := by
      refine hbint.mono (hF'm 0).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]; exact (hb0 ω).1.trans (le_abs_self _)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := b)
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun c => (hF'm c).aestronglyMeasurable) hF'0int
      (hF''m 0).aestronglyMeasurable (ae_of_all _ fun ω x hx => ?_) hbint
      (ae_of_all _ fun ω x _ => hd2 x ω)).2
    · have hev : (fun c => ∫ ω, F' c ω ∂μ) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hc
        exact hzero1 c hc
      have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      rw [← hd.unique h0]
      exact integral_congr_ae (ae_of_all _ fun ω => (hF''0 ω).symm)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rw [Real.norm_eq_abs]; exact (hbnd x (by linarith) ω).2
theorem sicore_clip_le (B x y : ℝ) (hy : |y| ≤ B) :
    |max (-B) (min B x) - y| ≤ |x - y| ∧ |max (-B) (min B x) - x| ≤ |x - y| := by
  rw [abs_le] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have k1 := le_abs_self (x - y)
  have k2 := neg_abs_le (x - y)
  have k3 := abs_nonneg (x - y)
  rcases le_total x B with h1 | h1 <;> rcases le_total (-B) x with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]; simp
  · rw [min_eq_right h1, max_eq_left h2]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem sicore_simpleEval_clip (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (s : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.simpleEval n (fun k ω => max (-B) (min B (ξ k ω))) s ω =
      max (-B) (min B (D.simpleEval n ξ s ω)) := by
  rcases sicore_simpleEval_cases D n s with ⟨k, _, hk⟩ | h
  · rw [hk, hk]
  · rw [h, h, min_eq_right hB, max_eq_right (by linarith)]
theorem sicore_simpleEval_sub (D : MD T 𝓕 Q) (n : ℕ) (ξ ξ' : ℕ → Ω → ℝ)
    (s : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.simpleEval n (fun k ω => ξ' k ω - ξ k ω) s ω = D.simpleEval n ξ' s ω - D.simpleEval n ξ s ω := by
  rcases sicore_simpleEval_cases D n s with ⟨k, _, hk⟩ | h
  · rw [hk, hk, hk]
  · rw [h, h, h]; ring
theorem sicore_elemInt_sub (D : MD T 𝓕 Q) (n : ℕ) (ξ ξ' : ℕ → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.elemInt n (fun k ω => ξ' k ω - ξ k ω) t ω = D.elemInt n ξ' t ω - D.elemInt n ξ t ω := by
  unfold elemInt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _; ring
theorem sicore_enorm_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
theorem sicore_nonempty [IsProbabilityMeasure Q] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact IsProbabilityMeasure.ne_zero Q (Measure.eq_zero_of_isEmpty Q)
theorem sicore_S_nonneg [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) : 0 ≤ D.S := by
  obtain ⟨ω⟩ := sicore_nonempty (Q := Q)
  linarith [D.a_nonneg D.t0 ω, D.a_le D.t0 ω]
theorem sicore_iso_le (D : MD T 𝓕 Q) [IsProbabilityMeasure Q] (n : ℕ) (ζ : ℕ → Ω → ℝ)
    (hζm : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ζ k)) (C : ℝ) (hC0 : 0 ≤ C)
    (hζ : ∀ k ω, |ζ k ω| ≤ C) (t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ‖D.elemInt n ζ t ω‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal D.S *
      ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖D.simpleEval n ζ (D.pr u) ω‖ₑ ^ 2 ∂volume ∂Q := by
  have hS0 : 0 ≤ D.S := sicore_S_nonneg D
  set q : Ω → ℝ := D.qv (D.simpleEval n ζ) D.t0 t with hq
  have hjoint := sicore_simple_joint D n ζ (fun k => ((hζm k).mono (𝓕.le _)).measurable)
  have hsec : ∀ ω, Measurable (fun u : ℝ => D.simpleEval n ζ (D.pr u) ω) := fun ω =>
    hjoint.comp (measurable_id.prodMk measurable_const)
  have hfint : ∀ ω, IntervalIntegrable
      (fun u => D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume 0 t := fun ω =>
    sicore_ii (fun u => D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
      (((hsec ω).pow_const 2).mul (sicore_prog_section D D.a_prog ω)) (C ^ 2 * D.S)
      (fun u => by
        show |D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω| ≤ C ^ 2 * D.S
        rw [abs_mul, abs_pow]
        have h1 := sicore_simple_bound D n ζ C hC0 hζ (D.pr u) ω
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sicore_a_bound D _ _)
          (abs_nonneg _) (by positivity)) 0 t
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => by
    simp only [hq, qv]
    exact intervalIntegral.integral_nonneg ht0 fun u _ =>
      mul_nonneg (sq_nonneg _) (D.a_nonneg _ _)
  have hqK : ∀ ω, q ω ≤ C ^ 2 * D.S * T := fun ω => by
    simp only [hq, qv]
    calc ∫ u in (D.t0 : ℝ)..(t : ℝ), D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω
        ≤ ∫ u in (D.t0 : ℝ)..(t : ℝ), C ^ 2 * D.S := by
          apply intervalIntegral.integral_mono_on ht0 (hfint ω) intervalIntegrable_const
          intro u _
          have h1 := sicore_simple_bound D n ζ C hC0 hζ (D.pr u) ω
          have h2 : D.simpleEval n ζ (D.pr u) ω ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          exact mul_le_mul h2 (D.a_le _ _) (D.a_nonneg _ _) (by positivity)
      _ = C ^ 2 * D.S * t := by simp [t0]; ring
      _ ≤ C ^ 2 * D.S * T := by
          apply mul_le_mul_of_nonneg_left t.2.2; positivity
  have hqm : Measurable q := sicore_qv_measurable D _ hjoint _ _
  have hYm : Measurable (fun ω => D.elemInt n ζ t ω - D.elemInt n ζ D.t0 ω) :=
    (((sicore_elemInt_meas D n ζ hζm t).mono (𝓕.le _)).measurable).sub
      (((sicore_elemInt_meas D n ζ hζm D.t0).mono (𝓕.le _)).measurable)
  have hcp := fun c => (sicore_simple_CP D n ζ hζm C hC0 hζ c D.t0 t (sicore_t0_le D t)).2
    Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hcp
  obtain ⟨hY2, -, hYq⟩ := sicore_moments (μ := Q) _ q hYm hqm (C ^ 2 * D.S * T)
    (by have := D.hT.le; positivity) hq0 hqK hcp
  simp only [sicore_elemInt_t0, sub_zero] at hY2 hYq
  have hqint : Integrable q Q :=
    (integrable_const (C ^ 2 * D.S * T)).mono hqm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hq0 ω),
        abs_of_nonneg (by have := D.hT.le; positivity)]
      exact hqK ω)
  have heq : ∫ ω, D.elemInt n ζ t ω ^ 2 ∂Q = ∫ ω, q ω ∂Q := by
    rw [integral_sub hY2 hqint] at hYq; linarith
  calc ∫⁻ ω, ‖D.elemInt n ζ t ω‖ₑ ^ 2 ∂Q
      = ∫⁻ ω, ENNReal.ofReal (D.elemInt n ζ t ω ^ 2) ∂Q := by simp_rw [sicore_enorm_sq]
    _ = ENNReal.ofReal (∫ ω, D.elemInt n ζ t ω ^ 2 ∂Q) :=
        (ofReal_integral_eq_lintegral_ofReal hY2 (ae_of_all _ fun ω => sq_nonneg _)).symm
    _ = ∫⁻ ω, ENNReal.ofReal (q ω) ∂Q := by
        rw [heq, ofReal_integral_eq_lintegral_ofReal hqint (ae_of_all _ hq0)]
    _ ≤ ∫⁻ ω, ENNReal.ofReal D.S *
          ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖D.simpleEval n ζ (D.pr u) ω‖ₑ ^ 2 ∂volume ∂Q := by
        apply lintegral_mono; intro ω
        have hIoc : IntegrableOn (fun u => D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
            (Set.Ioc 0 t) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).1 (hfint ω)
        calc ENNReal.ofReal (q ω)
            = ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal
                (D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) ∂volume := by
              simp only [hq, qv, t0]
              rw [intervalIntegral.integral_of_le ht0, ofReal_integral_eq_lintegral_ofReal hIoc
                (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (D.a_nonneg _ _))]
          _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal
                (D.simpleEval n ζ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) ∂volume :=
              lintegral_mono_set (Set.Ioc_subset_Ioc le_rfl t.2.2)
          _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal D.S *
                ‖D.simpleEval n ζ (D.pr u) ω‖ₑ ^ 2 ∂volume := by
              apply lintegral_mono; intro u
              dsimp only
              rw [sicore_enorm_sq, ← ENNReal.ofReal_mul hS0]
              apply ENNReal.ofReal_le_ofReal
              rw [mul_comm (D.S)]
              exact mul_le_mul_of_nonneg_left (D.a_le _ _) (sq_nonneg _)
          _ = ENNReal.ofReal D.S * ∫⁻ u in Set.Ioc (0 : ℝ) T,
                ‖D.simpleEval n ζ (D.pr u) ω‖ₑ ^ 2 ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem sicore_meas_L2 {μ : Measure Ω} (f : ℕ → Ω → ℝ) (hf : ∀ m, Measurable (f m))
    (h : Tendsto (fun m => ∫⁻ ω, ‖f m ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun m => μ {ω | η ≤ |f m ω|}) atTop (𝓝 0) := by
  have hne : ENNReal.ofReal (η ^ 2) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  have hb : ∀ m, μ {ω | η ≤ |f m ω|} ≤ (∫⁻ ω, ‖f m ω‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (η ^ 2) := by
    intro m
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf m).enorm.pow_const 2).aemeasurable) hne ENNReal.ofReal_ne_top)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sicore_enorm_sq]
    exact ENNReal.ofReal_le_ofReal (by rw [← sq_abs (f m ω)]; exact pow_le_pow_left₀ hη.le hω 2)
  have h2 : Tendsto (fun m => (∫⁻ ω, ‖f m ω‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (η ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const h (Or.inr hne)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hb
theorem sicore_meas_L1 {μ : Measure Ω} (f : ℕ → Ω → ℝ) (hf : ∀ m, Measurable (f m))
    (h : Tendsto (fun m => ∫⁻ ω, ‖f m ω‖ₑ ∂μ) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun m => μ {ω | η ≤ |f m ω|}) atTop (𝓝 0) := by
  have hne : ENNReal.ofReal η ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact hη
  have hb : ∀ m, μ {ω | η ≤ |f m ω|} ≤ (∫⁻ ω, ‖f m ω‖ₑ ∂μ) / ENNReal.ofReal η := by
    intro m
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div ((hf m).enorm.aemeasurable) hne ENNReal.ofReal_ne_top)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω
  have h2 : Tendsto (fun m => (∫⁻ ω, ‖f m ω‖ₑ ∂μ) / ENNReal.ofReal η) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const h (Or.inr hne)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hb
theorem sicore_trunc_pt (x K : ℝ≥0∞) (hK0 : K ≠ 0) (hKt : K ≠ ⊤) :
    x ≤ min x K + x ^ 2 * K⁻¹ := by
  by_cases h : x ≤ K
  · rw [min_eq_left h]; exact le_self_add
  · have h' : K ≤ x := (not_le.mp h).le
    have h1 : 1 ≤ x * K⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), one_mul]
      exact h'
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (x * K⁻¹) := by gcongr
      _ = x ^ 2 * K⁻¹ := by rw [pow_two, mul_assoc]
      _ ≤ min x K + x ^ 2 * K⁻¹ := le_add_self
theorem sicore_trunc {μ : Measure Ω} [IsFiniteMeasure μ] (Fs : ℕ → Ω → ℝ≥0∞) (F : Ω → ℝ≥0∞)
    (hFs : ∀ k, Measurable (Fs k))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => Fs k ω) atTop (𝓝 (F ω))) (a C0 : ℝ≥0∞)
    (hC0 : C0 ≠ ⊤) (hint : ∀ k, ∫⁻ ω, Fs k ω ∂μ = a) (hsq : ∀ k, ∫⁻ ω, Fs k ω ^ 2 ∂μ ≤ C0) :
    ∫⁻ ω, F ω ∂μ = a := by
  apply le_antisymm
  · calc ∫⁻ ω, F ω ∂μ = ∫⁻ ω, liminf (fun k => Fs k ω) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, Fs k ω ∂μ) atTop := lintegral_liminf_le hFs
      _ = a := by simp [hint]
  · have hj : ∀ j : ℕ, a ≤ ∫⁻ ω, F ω ∂μ + C0 * ((j : ℝ≥0∞) + 1)⁻¹ := by
      intro j
      set K : ℝ≥0∞ := (j : ℝ≥0∞) + 1 with hK
      have hK0 : K ≠ 0 := by simp [hK]
      have hKt : K ≠ ⊤ := by simp [hK]
      have hdct : Tendsto (fun k => ∫⁻ ω, min (Fs k ω) K ∂μ) atTop
          (𝓝 (∫⁻ ω, min (F ω) K ∂μ)) :=
        tendsto_lintegral_of_dominated_convergence (fun _ => K)
          (fun k => (hFs k).min measurable_const)
          (fun k => ae_of_all _ fun ω => min_le_right _ _)
          (by rw [lintegral_const]; exact ENNReal.mul_ne_top hKt (measure_ne_top μ _))
          (hlim.mono fun ω hω => hω.min tendsto_const_nhds)
      have hlow : ∀ k, a ≤ ∫⁻ ω, min (Fs k ω) K ∂μ + C0 * K⁻¹ := by
        intro k
        calc a = ∫⁻ ω, Fs k ω ∂μ := (hint k).symm
          _ ≤ ∫⁻ ω, (min (Fs k ω) K + Fs k ω ^ 2 * K⁻¹) ∂μ :=
              lintegral_mono fun ω => sicore_trunc_pt _ K hK0 hKt
          _ = ∫⁻ ω, min (Fs k ω) K ∂μ + (∫⁻ ω, Fs k ω ^ 2 ∂μ) * K⁻¹ := by
              rw [lintegral_add_left ((hFs k).min measurable_const),
                lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hK0)]
          _ ≤ ∫⁻ ω, min (Fs k ω) K ∂μ + C0 * K⁻¹ := by gcongr; exact hsq k
      have h1 : a ≤ ∫⁻ ω, min (F ω) K ∂μ + C0 * K⁻¹ :=
        ge_of_tendsto (hdct.add_const _) (Eventually.of_forall hlow)
      calc a ≤ ∫⁻ ω, min (F ω) K ∂μ + C0 * K⁻¹ := h1
        _ ≤ ∫⁻ ω, F ω ∂μ + C0 * K⁻¹ := by gcongr with ω; exact min_le_left _ _
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun j => ?_
      simp
    have ht : Tendsto (fun j : ℕ => ∫⁻ ω, F ω ∂μ + C0 * ((j : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (∫⁻ ω, F ω ∂μ + C0 * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hinv (Or.inr hC0))
    simp only [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht hj
theorem sicore_qv_bounds (D : MD T 𝓕 Q) [IsProbabilityMeasure Q] (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hsec : ∀ ω, Measurable fun u : ℝ => φ (D.pr u) ω) (C : ℝ) (hC : ∀ s ω, |φ s ω| ≤ C)
    (s t : ℝ) (hst : s ≤ t) (ω : Ω) :
    0 ≤ D.qv φ s t ω ∧ D.qv φ s t ω ≤ C ^ 2 * D.S * (t - s) := by
  have hS0 := sicore_S_nonneg D
  have hint : IntervalIntegrable (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume s t :=
    sicore_ii (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
      (((hsec ω).pow_const 2).mul (sicore_prog_section D D.a_prog ω)) (C ^ 2 * D.S)
      (fun u => by
        show |φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω| ≤ C ^ 2 * D.S
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2) (sicore_a_bound D _ _)
          (abs_nonneg _) (by positivity)) s t
  constructor
  · exact intervalIntegral.integral_nonneg hst fun u _ => mul_nonneg (sq_nonneg _) (D.a_nonneg _ _)
  · calc D.qv φ s t ω ≤ ∫ u in s..t, C ^ 2 * D.S := by
          apply intervalIntegral.integral_mono_on hst hint intervalIntegrable_const
          intro u _
          have h2 : φ (D.pr u) ω ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2
          exact mul_le_mul h2 (D.a_le _ _) (D.a_nonneg _ _) (by positivity)
      _ = C ^ 2 * D.S * (t - s) := by simp; ring
theorem sicore_qv_diff (D : MD T 𝓕 Q) [IsProbabilityMeasure Q]
    (φ₁ φ₂ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hsec₁ : ∀ ω, Measurable fun u : ℝ => φ₁ (D.pr u) ω)
    (hsec₂ : ∀ ω, Measurable fun u : ℝ => φ₂ (D.pr u) ω) (C : ℝ) (hC₁ : ∀ s ω, |φ₁ s ω| ≤ C)
    (hC₂ : ∀ s ω, |φ₂ s ω| ≤ C) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (ω : Ω) :
    ‖D.qv φ₁ s t ω - D.qv φ₂ s t ω‖ₑ ≤ ENNReal.ofReal (2 * C * D.S) *
      ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖φ₁ (D.pr u) ω - φ₂ (D.pr u) ω‖ₑ ∂volume := by
  have hS0 := sicore_S_nonneg D
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ := sicore_nonempty (Q := Q)
    exact (abs_nonneg _).trans (hC₁ D.t0 ω)
  have hii : ∀ φ : Set.Icc (0 : ℝ) T → Ω → ℝ, (∀ ω, Measurable fun u : ℝ => φ (D.pr u) ω) →
      (∀ s ω, |φ s ω| ≤ C) →
      IntervalIntegrable (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume s t :=
    fun φ hsec hC => sicore_ii (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
      (((hsec ω).pow_const 2).mul (sicore_prog_section D D.a_prog ω)) (C ^ 2 * D.S)
      (fun u => by
        show |φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω| ≤ C ^ 2 * D.S
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2) (sicore_a_bound D _ _)
          (abs_nonneg _) (by positivity)) s t
  unfold qv
  rw [← intervalIntegral.integral_sub (hii φ₁ hsec₁ hC₁) (hii φ₂ hsec₂ hC₂),
    intervalIntegral.integral_of_le hst]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set (Set.Ioc_subset_Ioc hs ht)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro u
  dsimp only
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : φ₁ (D.pr u) ω ^ 2 * D.a (D.pr u) ω - φ₂ (D.pr u) ω ^ 2 * D.a (D.pr u) ω =
      (φ₁ (D.pr u) ω - φ₂ (D.pr u) ω) * ((φ₁ (D.pr u) ω + φ₂ (D.pr u) ω) * D.a (D.pr u) ω) := by
    ring
  rw [e, abs_mul, abs_mul, mul_comm (2 * C * D.S)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h1 : |φ₁ (D.pr u) ω + φ₂ (D.pr u) ω| ≤ 2 * C := by
    calc _ ≤ |φ₁ (D.pr u) ω| + |φ₂ (D.pr u) ω| := abs_add_le _ _
      _ ≤ 2 * C := by linarith [hC₁ (D.pr u) ω, hC₂ (D.pr u) ω]
  exact mul_le_mul h1 (sicore_a_bound D _ _) (abs_nonneg _) (by positivity)
theorem sicore_ennreal_add_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]
theorem sicore_enorm_sq_mono (x y : ℝ) (h : |x| ≤ |y|) : ‖x‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2 := by
  rw [sicore_enorm_sq, sicore_enorm_sq]
  exact ENNReal.ofReal_le_ofReal (by rw [← sq_abs x, ← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
theorem sicore_L1_of_L2 [IsProbabilityMeasure Q] (g : ℕ → Ω → ℝ → ℝ)
    (h : Tendsto (fun m => ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ^ 2 ∂volume ∂Q) atTop
      (𝓝 0)) :
    Tendsto (fun m => ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ∂volume ∂Q) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, -, hpos, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 hpos
  set d : ℝ := e / (2 * (|T| + 1)) with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  set Dd : ℝ≥0∞ := ENNReal.ofReal d with hDd
  have hDd0 : Dd ≠ 0 := by rw [hDd, ENNReal.ofReal_ne_zero_iff]; exact hd0
  have hDdt : Dd ≠ ⊤ := ENNReal.ofReal_ne_top
  have hev := (ENNReal.tendsto_nhds_zero.1 h) (ENNReal.ofReal (d * e / 2))
    (by rw [gt_iff_lt, ENNReal.ofReal_pos]; positivity)
  filter_upwards [hev] with m hm
  have hbound : ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ∂volume ∂Q ≤
      Dd * ENNReal.ofReal T + (∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ^ 2 ∂volume ∂Q) * Dd⁻¹ := by
    calc ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ∂volume ∂Q
        ≤ ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, (Dd + ‖g m ω u‖ₑ ^ 2 * Dd⁻¹) ∂volume ∂Q := by
          apply lintegral_mono; intro ω; apply lintegral_mono; intro u
          exact (sicore_trunc_pt _ Dd hDd0 hDdt).trans (add_le_add (min_le_right _ _) le_rfl)
      _ = ∫⁻ ω, (Dd * ENNReal.ofReal T +
            (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ^ 2 ∂volume) * Dd⁻¹) ∂Q := by
          apply lintegral_congr; intro ω
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hDd0)]
          simp
      _ = Dd * ENNReal.ofReal T +
            (∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ^ 2 ∂volume ∂Q) * Dd⁻¹ := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hDd0)]
          simp
  refine hbound.trans (le_trans ?_ hlt.le)
  have h1 : Dd * ENNReal.ofReal T ≤ ENNReal.ofReal (e / 2) := by
    rw [hDd, ← ENNReal.ofReal_mul hd0.le]
    apply ENNReal.ofReal_le_ofReal
    have : T ≤ |T| + 1 := by linarith [le_abs_self T]
    calc d * T ≤ d * (|T| + 1) := mul_le_mul_of_nonneg_left this hd0.le
      _ = e / 2 := by rw [hd]; field_simp
  have h2 : (∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g m ω u‖ₑ ^ 2 ∂volume ∂Q) * Dd⁻¹ ≤
      ENNReal.ofReal (e / 2) := by
    calc _ ≤ ENNReal.ofReal (d * e / 2) * Dd⁻¹ := by gcongr
      _ = ENNReal.ofReal (e / 2) := by
          rw [hDd, ← ENNReal.ofReal_inv_of_pos hd0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  calc _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
end sicore_helpers
theorem SI_cei [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (c : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (I t ω - I s ω) - c ^ 2 / 2 * D.qv φ s t ω)) ∂Q
      = Q G := by
  obtain ⟨hIm, nn, ξ, hξm, hξb, hφc, hIc⟩ := hI
  choose Bm hBm using hξb
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ := sicore_nonempty (Q := Q)
    exact (abs_nonneg _).trans (hB D.t0 ω)
  have hS0 := sicore_S_nonneg D
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : ℕ → ℕ → Ω → ℝ, ξ' = fun m k ω => max (-B) (min B (ξ m k ω)) :=
    ⟨_, rfl⟩
  have hξ'm : ∀ m k, StronglyMeasurable[𝓕 (D.grid (nn m) k)] (ξ' m k) := by
    intro m k; rw [hξ']
    exact (measurable_const.max (measurable_const.min (hξm m k).measurable)).stronglyMeasurable
  have hξ'b : ∀ m k ω, |ξ' m k ω| ≤ B := by
    intro m k ω; rw [hξ', abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hφ'eq : ∀ m u ω, D.simpleEval (nn m) (ξ' m) u ω =
      max (-B) (min B (D.simpleEval (nn m) (ξ m) u ω)) := by
    intro m u ω; rw [hξ']; exact sicore_simpleEval_clip D (nn m) (ξ m) B hB0 u ω
  have hsec' : ∀ m ω, Measurable fun u : ℝ => D.simpleEval (nn m) (ξ' m) (D.pr u) ω := fun m ω =>
    (sicore_simple_joint D (nn m) (ξ' m) (fun k => ((hξ'm m k).mono (𝓕.le _)).measurable)).comp
      (measurable_id.prodMk measurable_const)
  have hjoint' : ∀ m, Measurable fun p : ℝ × Ω => D.simpleEval (nn m) (ξ' m) (D.pr p.1) p.2 :=
    fun m => sicore_simple_joint D (nn m) (ξ' m) (fun k => ((hξ'm m k).mono (𝓕.le _)).measurable)
  have hφ'b : ∀ m u ω, |D.simpleEval (nn m) (ξ' m) u ω| ≤ B := fun m u ω =>
    sicore_simple_bound D (nn m) (ξ' m) B hB0 (hξ'b m) u ω
  have hcei' : ∀ m (c' : ℝ), ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c' * (D.elemInt (nn m) (ξ' m) t ω
      - D.elemInt (nn m) (ξ' m) s ω) - c' ^ 2 / 2 * D.qv (D.simpleEval (nn m) (ξ' m)) s t ω)) ∂Q
      = Q G := fun m c' =>
    (sicore_simple_CP D (nn m) (ξ' m) (hξ'm m) B hB0 (hξ'b m) c' s t hst).2 G hG
  have hφ'c : Tendsto (fun m => ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T,
      ‖D.simpleEval (nn m) (ξ' m) (D.pr u) ω - φ (D.pr u) ω‖ₑ ^ 2 ∂volume ∂Q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφc (fun _ => zero_le)
      (fun m => lintegral_mono fun ω => lintegral_mono fun u => ?_)
    apply sicore_enorm_sq_mono
    rw [hφ'eq]
    exact (sicore_clip_le B _ _ (hB _ _)).1
  have hEm : ∀ m τ, Measurable (D.elemInt (nn m) (ξ' m) τ) := fun m τ =>
    ((sicore_elemInt_meas D (nn m) (ξ' m) (hξ'm m) τ).mono (𝓕.le τ)).measurable
  have hEm0 : ∀ m τ, Measurable (D.elemInt (nn m) (ξ m) τ) := fun m τ =>
    ((sicore_elemInt_meas D (nn m) (ξ m) (hξm m) τ).mono (𝓕.le τ)).measurable
  have hIm' : ∀ τ, Measurable (I τ) := fun τ => ((hIm τ).mono (𝓕.le τ)).measurable
  have hEc : ∀ τ, Tendsto (fun m => ∫⁻ ω, ‖D.elemInt (nn m) (ξ' m) τ ω - I τ ω‖ₑ ^ 2 ∂Q)
      atTop (𝓝 0) := by
    intro τ
    have hdiff : ∀ m, ∫⁻ ω, ‖D.elemInt (nn m) (ξ' m) τ ω - D.elemInt (nn m) (ξ m) τ ω‖ₑ ^ 2 ∂Q ≤
        ENNReal.ofReal D.S * ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn m) (ξ m) (D.pr u) ω - φ (D.pr u) ω‖ₑ ^ 2 ∂volume ∂Q := by
      intro m
      have h := sicore_iso_le D (nn m) (fun k ω => ξ' m k ω - ξ m k ω)
        (fun k => (hξ'm m k).sub (hξm m k)) (B + |Bm m|) (by positivity) (fun k ω => by
          calc |ξ' m k ω - ξ m k ω| ≤ |ξ' m k ω| + |ξ m k ω| := abs_sub _ _
            _ ≤ B + |Bm m| := add_le_add (hξ'b m k ω) ((hBm m k ω).trans (le_abs_self _))) τ
      simp only [sicore_elemInt_sub, sicore_simpleEval_sub] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
      apply lintegral_mono; intro ω; apply lintegral_mono; intro u
      apply sicore_enorm_sq_mono
      rw [hφ'eq]
      exact (sicore_clip_le B _ _ (hB _ _)).2
    have hsplit : ∀ m, ∫⁻ ω, ‖D.elemInt (nn m) (ξ' m) τ ω - I τ ω‖ₑ ^ 2 ∂Q ≤
        2 * (∫⁻ ω, ‖D.elemInt (nn m) (ξ' m) τ ω - D.elemInt (nn m) (ξ m) τ ω‖ₑ ^ 2 ∂Q +
          ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) τ ω - I τ ω‖ₑ ^ 2 ∂Q) := by
      intro m
      calc ∫⁻ ω, ‖D.elemInt (nn m) (ξ' m) τ ω - I τ ω‖ₑ ^ 2 ∂Q
          ≤ ∫⁻ ω, 2 * (‖D.elemInt (nn m) (ξ' m) τ ω - D.elemInt (nn m) (ξ m) τ ω‖ₑ ^ 2 +
              ‖D.elemInt (nn m) (ξ m) τ ω - I τ ω‖ₑ ^ 2) ∂Q := by
            apply lintegral_mono; intro ω
            have e : D.elemInt (nn m) (ξ' m) τ ω - I τ ω =
                (D.elemInt (nn m) (ξ' m) τ ω - D.elemInt (nn m) (ξ m) τ ω) +
                  (D.elemInt (nn m) (ξ m) τ ω - I τ ω) := by ring
            dsimp only
            rw [e]
            exact (pow_le_pow_left₀ (zero_le) (enorm_add_le _ _) 2).trans (sicore_ennreal_add_sq _ _)
        _ = _ := by
            rw [lintegral_const_mul' 2 _ (by simp)]
            congr 1
            exact lintegral_add_left ((((hEm m τ).sub (hEm0 m τ)).enorm).pow_const 2) _
    have ht : Tendsto (fun m => 2 * (ENNReal.ofReal D.S * ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn m) (ξ m) (D.pr u) ω - φ (D.pr u) ω‖ₑ ^ 2 ∂volume ∂Q +
          ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) τ ω - I τ ω‖ₑ ^ 2 ∂Q)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul
        ((ENNReal.Tendsto.const_mul hφc (Or.inr (ENNReal.ofReal_ne_top (r := D.S)))).add (hIc τ))
        (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun m => (hsplit m).trans ?_)
    gcongr
    exact hdiff m
  have hqc : Tendsto (fun m => ∫⁻ ω, ‖D.qv (D.simpleEval (nn m) (ξ' m)) s t ω
      - D.qv φ s t ω‖ₑ ∂Q) atTop (𝓝 0) := by
    have hL1 := sicore_L1_of_L2 (Q := Q) (T := T)
      (fun m ω u => D.simpleEval (nn m) (ξ' m) (D.pr u) ω - φ (D.pr u) ω) hφ'c
    have ht := ENNReal.Tendsto.const_mul hL1 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * B * D.S)))
    simp only [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun m => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => sicore_qv_diff D _ φ (hsec' m) (sicore_prog_section D hφ) B
      (hφ'b m) hB s t s.2.1 hst t.2.2 ω
  obtain ⟨X', hX'⟩ : ∃ X' : ℕ → Ω → ℝ, ∀ m ω, X' m ω = c * (D.elemInt (nn m) (ξ' m) t ω
      - D.elemInt (nn m) (ξ' m) s ω) - c ^ 2 / 2 * D.qv (D.simpleEval (nn m) (ξ' m)) s t ω :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ, ∀ ω, X ω = c * (I t ω - I s ω) - c ^ 2 / 2 * D.qv φ s t ω :=
    ⟨_, fun _ => rfl⟩
  have hqvm' : ∀ m, Measurable (D.qv (D.simpleEval (nn m) (ξ' m)) s t) := fun m =>
    sicore_qv_measurable D _ (hjoint' m) _ _
  have hqvm : Measurable (D.qv φ s t) := sicore_qv_measurable D φ (sicore_prog_joint D hφ) _ _
  have hX'm : ∀ m, Measurable (X' m) := by
    intro m
    have : X' m = fun ω => c * (D.elemInt (nn m) (ξ' m) t ω
      - D.elemInt (nn m) (ξ' m) s ω) - c ^ 2 / 2 * D.qv (D.simpleEval (nn m) (ξ' m)) s t ω :=
      funext (hX' m)
    rw [this]
    exact (((hEm m t).sub (hEm m s)).const_mul c).sub ((hqvm' m).const_mul _)
  have hTIM : TendstoInMeasure Q X' atTop X := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hden : 0 < 2 * |c| + c ^ 2 / 2 + 1 := by positivity
    set η := ε / (2 * |c| + c ^ 2 / 2 + 1) with hη_def
    have hη : 0 < η := by positivity
    have h1 := sicore_meas_L2 (μ := Q) (fun m ω => D.elemInt (nn m) (ξ' m) t ω - I t ω)
      (fun m => (hEm m t).sub (hIm' t)) (hEc t) η hη
    have h2 := sicore_meas_L2 (μ := Q) (fun m ω => D.elemInt (nn m) (ξ' m) s ω - I s ω)
      (fun m => (hEm m s).sub (hIm' s)) (hEc s) η hη
    have h3 := sicore_meas_L1 (μ := Q)
      (fun m ω => D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω)
      (fun m => (hqvm' m).sub hqvm) hqc η hη
    have hsub : ∀ m, {ω | ε ≤ ‖X' m ω - X ω‖} ⊆
        ({ω | η ≤ |D.elemInt (nn m) (ξ' m) t ω - I t ω|} ∪
          {ω | η ≤ |D.elemInt (nn m) (ξ' m) s ω - I s ω|}) ∪
          {ω | η ≤ |D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω|} := by
      intro m ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
      obtain ⟨⟨a1, a2⟩, a3⟩ := hcon
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
      rw [hX', hX] at hω
      have e : c * (D.elemInt (nn m) (ξ' m) t ω - D.elemInt (nn m) (ξ' m) s ω) -
          c ^ 2 / 2 * D.qv (D.simpleEval (nn m) (ξ' m)) s t ω -
          (c * (I t ω - I s ω) - c ^ 2 / 2 * D.qv φ s t ω) =
          c * (D.elemInt (nn m) (ξ' m) t ω - I t ω) - c * (D.elemInt (nn m) (ξ' m) s ω - I s ω)
            - c ^ 2 / 2 * (D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω) := by ring
      rw [e] at hω
      have hc2 : 0 ≤ c ^ 2 / 2 := by positivity
      have hb : |c * (D.elemInt (nn m) (ξ' m) t ω - I t ω) - c * (D.elemInt (nn m) (ξ' m) s ω - I s ω)
            - c ^ 2 / 2 * (D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω)| ≤
          |c| * |D.elemInt (nn m) (ξ' m) t ω - I t ω| + |c| * |D.elemInt (nn m) (ξ' m) s ω - I s ω|
            + c ^ 2 / 2 * |D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω| := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans ?_) ?_
        · rw [abs_mul, abs_mul]
        · rw [abs_mul, abs_of_nonneg hc2]
      have hb2 : |c| * |D.elemInt (nn m) (ξ' m) t ω - I t ω| + |c| * |D.elemInt (nn m) (ξ' m) s ω - I s ω|
            + c ^ 2 / 2 * |D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω| ≤
          (2 * |c| + c ^ 2 / 2) * η := by
        have := mul_le_mul_of_nonneg_left a1.le (abs_nonneg c)
        have := mul_le_mul_of_nonneg_left a2.le (abs_nonneg c)
        have := mul_le_mul_of_nonneg_left a3.le hc2
        nlinarith
      have hb3 : (2 * |c| + c ^ 2 / 2) * η < ε := by
        rw [hη_def, ← mul_div_assoc, div_lt_iff₀ hden]
        nlinarith [abs_nonneg c]
      linarith
    have hlim : Tendsto (fun m => Q {ω | η ≤ |D.elemInt (nn m) (ξ' m) t ω - I t ω|} +
        Q {ω | η ≤ |D.elemInt (nn m) (ξ' m) s ω - I s ω|} +
        Q {ω | η ≤ |D.qv (D.simpleEval (nn m) (ξ' m)) s t ω - D.qv φ s t ω|}) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      (fun m => ?_)
    exact (measure_mono (hsub m)).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  obtain ⟨ns, -, hae⟩ := hTIM.exists_seq_tendsto_ae
  have hgoal : ∫⁻ ω in G, ENNReal.ofReal (Real.exp (X ω)) ∂Q = Q G := by
    apply sicore_trunc (μ := Q.restrict G) (fun k ω => ENNReal.ofReal (Real.exp (X' (ns k) ω)))
      (fun ω => ENNReal.ofReal (Real.exp (X ω)))
      (fun k => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX'm _)))
      (ae_restrict_of_ae (hae.mono fun ω hω =>
        ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp hω))
      (Q G) (ENNReal.ofReal (Real.exp (c ^ 2 * B ^ 2 * D.S * T)) * Q G)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    · intro k
      simp_rw [hX']
      exact hcei' (ns k) c
    · intro k
      calc ∫⁻ ω in G, ENNReal.ofReal (Real.exp (X' (ns k) ω)) ^ 2 ∂Q
          ≤ ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c ^ 2 * B ^ 2 * D.S * T)) *
              ENNReal.ofReal (Real.exp ((2 * c) * (D.elemInt (nn (ns k)) (ξ' (ns k)) t ω
                - D.elemInt (nn (ns k)) (ξ' (ns k)) s ω) - (2 * c) ^ 2 / 2 *
                D.qv (D.simpleEval (nn (ns k)) (ξ' (ns k))) s t ω)) ∂Q := by
            apply lintegral_mono; intro ω
            dsimp only
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            apply ENNReal.ofReal_le_ofReal
            rw [← Real.exp_add, sq, ← Real.exp_add]
            apply Real.exp_le_exp.2
            rw [hX']
            have hq := (sicore_qv_bounds D _ (hsec' (ns k)) B (hφ'b (ns k)) s t hst ω).2
            have hts : (t : ℝ) - s ≤ T := by linarith [t.2.2, s.2.1]
            have : D.qv (D.simpleEval (nn (ns k)) (ξ' (ns k))) s t ω ≤ B ^ 2 * D.S * T :=
              hq.trans (mul_le_mul_of_nonneg_left hts (by positivity))
            nlinarith [sq_nonneg c]
        _ = ENNReal.ofReal (Real.exp (c ^ 2 * B ^ 2 * D.S * T)) * Q G := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcei' (ns k) (2 * c)]
  simp_rw [hX] at hgoal
  exact hgoal
theorem SI_condiso [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    Integrable (fun ω => (I t ω - I s ω) ^ 2) Q ∧
    ∫ ω in G, (I t ω - I s ω) ∂Q = 0 ∧
    ∫ ω in G, ((I t ω - I s ω) ^ 2 - D.qv φ s t ω) ∂Q = 0 := by
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ := sicore_nonempty (Q := Q)
    exact (abs_nonneg _).trans (hB D.t0 ω)
  have hS0 := sicore_S_nonneg D
  have hst' : (s : ℝ) ≤ t := hst
  have hY : Measurable fun ω => I t ω - I s ω :=
    ((hI.1 t).mono (𝓕.le t)).measurable.sub ((hI.1 s).mono (𝓕.le s)).measurable
  have hq : Measurable (D.qv φ s t) := sicore_qv_measurable D φ (sicore_prog_joint D hφ) _ _
  have hK : 0 ≤ B ^ 2 * D.S * T := by
    have : (0 : ℝ) ≤ T := s.2.1.trans s.2.2
    positivity
  have hq0 : ∀ ω, 0 ≤ D.qv φ s t ω := fun ω =>
    (sicore_qv_bounds D φ (sicore_prog_section D hφ) B hB s t hst' ω).1
  have hqK : ∀ ω, D.qv φ s t ω ≤ B ^ 2 * D.S * T := by
    intro ω
    have h1 := (sicore_qv_bounds D φ (sicore_prog_section D hφ) B hB s t hst' ω).2
    have hts : (t : ℝ) - s ≤ T := by linarith [t.2.2, s.2.1]
    exact h1.trans (mul_le_mul_of_nonneg_left hts (by positivity))
  have hwhole := sicore_moments (μ := Q) (fun ω => I t ω - I s ω) (D.qv φ s t) hY hq _ hK hq0 hqK
    (fun c => by
      have := SI_cei D hφ B hB hI s t hst c Set.univ MeasurableSet.univ
      rwa [Measure.restrict_univ] at this)
  have hres := sicore_moments (μ := Q.restrict G) (fun ω => I t ω - I s ω) (D.qv φ s t) hY hq _ hK
    hq0 hqK (fun c => by
      rw [Measure.restrict_apply_univ]
      exact SI_cei D hφ B hB hI s t hst c G hG)
  exact ⟨hwhole.1, hres.2.1, hres.2.2⟩
theorem SI_expbound [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (c : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (I t ω - I s ω))) ∂Q
      ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2 * (B ^ 2 * D.S * ((t : ℝ) - s)))) * Q G := by
  have hst' : (s : ℝ) ≤ t := hst
  calc ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (I t ω - I s ω))) ∂Q
      ≤ ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c ^ 2 / 2 * (B ^ 2 * D.S * ((t : ℝ) - s)))) *
          ENNReal.ofReal (Real.exp (c * (I t ω - I s ω) - c ^ 2 / 2 * D.qv φ s t ω)) ∂Q := by
        apply lintegral_mono; intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have h1 := (sicore_qv_bounds D φ (sicore_prog_section D hφ) B hB s t hst' ω).2
        have hc : 0 ≤ c ^ 2 / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hc]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, SI_cei D hφ B hB hI s t hst c G hG]
end MD
end DRS


