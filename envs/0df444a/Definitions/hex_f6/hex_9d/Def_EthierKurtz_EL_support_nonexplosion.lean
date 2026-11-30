-- Prove2me | Definitions.hex_f6.hex_9d.Def_EthierKurtz_EL_support_nonexplosion
-- name    : EthierKurtz_EL_support_nonexplosion
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:40:49.117167+00:00
-- url     : https://prove2.me/theorems/f69d210f-710b-4e68-bde2-50905f44a193
-- title:
--   Support library for localization: non-explosion of the restart construction
-- statement:
--   Support library for the localization theorem (Ethier–Kurtz, Chapter 4, Theorem 6.3): non-explosion of the recursive restart construction.
--
--   1. **Escape bound.** For every horizon $T$, radius $\rho$ and level $\lambda>0$,
--   $$P\Big(|X_0|\le\rho,\ \exists j,\ \exists q\le T\wedge\tau_j:\ V(X^{(j)}_q)\ge\lambda\Big)\le \frac{e^{(d+2)KT}\,(1+(\rho+1)^2)}{\lambda}.$$
--   2. **Displacement bound.** A solution with coefficients bounded by $M$ leaves a ball of radius $\varepsilon$ before time $\delta$ with probability at most $C\delta$, where $C$ depends only on $M$ and the radii.
--   3. **Short steps are rare.** Given that a step starts before $T$ inside a ball of radius $R$, it lasts less than $\delta$ with conditional probability at most $\tfrac12$. Hence $n$ consecutive short steps have probability at most $2^{-n}$.
--   4. **Non-explosion.** Almost surely the restart times exceed every horizon: $\tau_j\to\infty$.
--
--   **Formalization Note.** This file is a support library containing lemmas as well as definitions, because the full development exceeds the size limit for a single proof file.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.3 (existence by localization) and Chapter 5, Section 3 (Lyapunov non-explosion); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 10.

import Definitions.hex_6d.hex_68.Def_EthierKurtz_EL_support_stages
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
section generic
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
def SuperP (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ) : Prop :=
  Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) ∧
  ∀ {R : ℝ}, 0 < R → ∀ {s t : ℝ≥0}, s ≤ t → ∀ {n : ℕ} (r : Fin n → ℝ≥0), (∀ i, r i ≤ s) →
    ∀ (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ i x, 0 ≤ h i x) →
      ∫ w, psiR R (Vf (X t w)) * ∏ i, h i (X (r i) w) ∂P ≤
        (∫ w, psiR R (Vf (X s w)) * ∏ i, h i (X (r i) w) ∂P) *
          Real.exp ((d + 2) * K * ((t : ℝ) - s))
noncomputable def cutoffEL (ρ : ℝ) : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 (ρ + 1 - ‖x‖)), by fun_prop⟩ 1 (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ max 0 (min 1 (ρ + 1 - ‖x‖)) := le_max_left _ _
      have h2 : max 0 (min 1 (ρ + 1 - ‖x‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ max 0 (min 1 (ρ + 1 - ‖y‖)) := le_max_left _ _
      have h4 : max 0 (min 1 (ρ + 1 - ‖y‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith)
lemma cutoffEL_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoffEL ρ x = max 0 (min 1 (ρ + 1 - ‖x‖)) := rfl
lemma cutoffEL_nonneg (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cutoffEL ρ x := le_max_left _ _
lemma cutoffEL_le_one (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : cutoffEL ρ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
lemma cutoffEL_eq_one {ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ) : cutoffEL ρ x = 1 := by
  rw [cutoffEL_apply, min_eq_left (by linarith), max_eq_right zero_le_one]
lemma cutoffEL_mul_V_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoffEL ρ x * Vf x ≤ 1 + (ρ + 1) ^ 2 := by
  by_cases hx : ‖x‖ ≤ ρ + 1
  · have hV : Vf x ≤ 1 + (ρ + 1) ^ 2 := by
      unfold Vf; nlinarith [norm_nonneg x]
    calc cutoffEL ρ x * Vf x ≤ 1 * (1 + (ρ + 1) ^ 2) :=
          mul_le_mul (cutoffEL_le_one ρ x) hV (Vf_pos x).le zero_le_one
      _ = _ := one_mul _
  · have : cutoffEL ρ x = 0 := by
      rw [cutoffEL_apply, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    rw [this, zero_mul]; positivity
lemma super_open'
    {K : ℝ} (hK : 0 ≤ K) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SuperP P X K) {R : ℝ} (hR : 0 < R)
    {s t : ℝ≥0} (hst : s ≤ t) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (hh0 : ∀ x, 0 ≤ h0 x)
    {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hU : ∀ j, IsOpen (U j)) :
    ∫ w, psiR R (Vf (X t w)) * OW X h0 r U w ∂P ≤
      (∫ w, psiR R (Vf (X s w)) * OW X h0 r U w ∂P) * Real.exp ((d + 2) * K * ((t : ℝ) - s)) := by
  choose g hg01 hgt using fun j => open_approx (hU j)
  have hψVm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => psiR R (Vf x)) :=
    (psiR_contDiff.continuous.comp Vf_contDiff.continuous).measurable
  have hLb : ∀ x : EuclideanSpace ℝ (Fin d), |psiR R (Vf x)| ≤ 2 * R := fun x => by
    rw [abs_of_nonneg (psiV_bound hR x).1]; exact (psiV_bound hR x).2
  let Wk : ℕ → Ω → ℝ := fun k w => h0 (X 0 w) * ∏ j, g j k (X (r j) w)
  have hstepk : ∀ k, ∫ w, psiR R (Vf (X t w)) * Wk k w ∂P ≤
      (∫ w, psiR R (Vf (X s w)) * Wk k w ∂P) * Real.exp ((d + 2) * K * ((t : ℝ) - s)) := by
    intro k
    have := hX.2 hR hst
      (Fin.cons 0 r : Fin (m + 1) → ℝ≥0) (fun i => Fin.cases zero_le (fun j => hr j) i)
      (Fin.cons h0 (fun j => g j k)) (fun i x => Fin.cases (hh0 x) (fun j => (hg01 j k x).1) i)
    simpa [Fin.prod_univ_succ, Wk] using this
  have hWkb : ∀ k w, |Wk k w| ≤ ‖h0‖ := by
    intro k w
    simp only [Wk, abs_mul]
    have h1 : |∏ j, g j k (X (r j) w)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (hg01 j k _).1]; exact (hg01 j k _).2
    calc _ ≤ ‖h0‖ * 1 := mul_le_mul ((Real.norm_eq_abs _) ▸ h0.norm_coe_le_norm _) h1
          (abs_nonneg _) (norm_nonneg _)
      _ = ‖h0‖ := mul_one _
  have hWkm : ∀ k, Measurable (Wk k) := fun k =>
    (h0.continuous.measurable.comp (measurable_eval' hX.1 0)).mul
      (Finset.measurable_prod _ fun j _ => (g j k).continuous.measurable.comp
        (measurable_eval' hX.1 (r j)))
  have hWkt : ∀ w, Tendsto (fun k => Wk k w) atTop (𝓝 (OW X h0 r U w)) := by
    intro w
    unfold OW
    exact (tendsto_finset_prod _ fun j _ => hgt j (X (r j) w)).const_mul _
  have hlim : ∀ u : ℝ≥0, Tendsto (fun k => ∫ w, psiR R (Vf (X u w)) * Wk k w ∂P) atTop
      (𝓝 (∫ w, psiR R (Vf (X u w)) * OW X h0 r U w ∂P)) := by
    intro u
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * R * ‖h0‖)
      (fun k => ((hψVm.comp (measurable_eval' hX.1 u)).mul (hWkm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hLb _) (hWkb k w) (abs_nonneg _) (by linarith)
    · exact (hWkt w).const_mul _
  exact le_of_tendsto_of_tendsto' (hlim t) ((hlim s).mul_const _) hstepk
section maximal'
variable {K : ℝ} (hK : 0 ≤ K) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SuperP P X K) {R : ℝ} (hR : 0 < R)
include hK hX hR in
lemma super_W' {s t : ℝ≥0} (hst : s ≤ t) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ j, IsOpen (U j)) :
    ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R t (X t w) ∂P ≤
      ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R s (X s w) ∂P := by
  have h := super_open' hK P X hX hR hst h0 hh0 r hr U hU
  set C := ((d : ℝ) + 2) * K
  have e1 : ∀ u : ℝ≥0, ∫ w, OW X h0 r U w * Wt C R u (X u w) ∂P =
      Real.exp (-(C * u)) * ∫ w, psiR R (Vf (X u w)) * OW X h0 r U w ∂P := by
    intro u
    rw [← integral_const_mul]; congr 1; funext w; unfold Wt; ring
  rw [e1, e1]
  have hexp : Real.exp (-(C * t)) * Real.exp (C * ((t : ℝ) - s)) = Real.exp (-(C * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (-(C * t)) * ((∫ w, psiR R (Vf (X s w)) * OW X h0 r U w ∂P) *
        Real.exp (C * ((t : ℝ) - s))) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [mul_comm (∫ w, _ ∂P), ← mul_assoc, hexp]
include hK hX hR in
lemma maximal_ineq' (n : ℕ) :
    ∀ (τ : Fin (n + 1) → ℝ≥0), Monotone τ →
    ∀ (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ x, 0 ≤ h0 x) →
    ∀ {m : ℕ} (r : Fin m → ℝ≥0), (∀ j, r j ≤ τ 0) →
    ∀ (U : Fin m → Set (EuclideanSpace ℝ (Fin d))), (∀ j, IsOpen (U j)) →
    ∀ {lam : ℝ}, 0 < lam →
      lam * ∫ w, OW X h0 r U w *
          {w | ∃ k, lam ≤ Wt ((d + 2) * K) R (τ k) (X (τ k) w)}.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R (τ 0) (X (τ 0) w) ∂P := by
  have hC0 : (0 : ℝ) ≤ (d + 2) * K := by positivity
  have hXm := hX.1
  have hOWb : ∀ {m : ℕ} (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ x, 0 ≤ h0 x) →
      ∀ (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (w : Ω),
      |OW X h0 r U w| ≤ ‖h0‖ := fun h0 hh0 r U w => by
    rw [abs_of_nonneg (OW_nonneg X hh0 r U w)]; exact OW_le X hh0 r U w
  have hWm : ∀ u : ℝ≥0, Measurable (fun w => Wt ((d + 2) * K) R u (X u w)) := fun u =>
    (Wt_continuous _ _ u).measurable.comp (measurable_eval' hXm u)
  have hWb : ∀ (u : ℝ≥0) (w : Ω), |Wt ((d + 2) * K) R u (X u w)| ≤ 2 * R := fun u w => by
    rw [abs_of_nonneg (Wt_nonneg hR _ _)]; exact Wt_le hC0 hR _ _
  induction n with
  | zero =>
    intro τ _ h0 hh0 m r hr U hU lam hlam
    rw [← integral_const_mul]
    apply integral_mono
    · refine intb P (measurable_const.mul ((measurable_OW hXm h0 r hU).mul ?_))
        (C := lam * ‖h0‖) fun w => ?_
      · exact measurable_const.indicator (measurableSet_exists_le_of_fin hXm τ)
      · rw [abs_mul, abs_mul, abs_of_pos hlam]
        refine mul_le_mul_of_nonneg_left ?_ hlam.le
        calc _ ≤ ‖h0‖ * 1 := mul_le_mul (hOWb h0 hh0 r U w) (by
              unfold Set.indicator; split_ifs <;> simp) (abs_nonneg _) (norm_nonneg _)
          _ = ‖h0‖ := mul_one _
    · exact intb P ((measurable_OW hXm h0 r hU).mul (hWm _)) (C := ‖h0‖ * (2 * R)) fun w => by
        rw [abs_mul]; exact mul_le_mul (hOWb h0 hh0 r U w) (hWb _ w) (abs_nonneg _) (norm_nonneg _)
    · intro w
      beta_reduce
      by_cases hw : w ∈ {w | ∃ k, lam ≤ Wt ((d + 2) * K) R (τ k) (X (τ k) w)}
      · rw [Set.indicator_of_mem hw]
        obtain ⟨k, hk⟩ := hw
        have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
        subst hk0
        simp only [Pi.one_apply, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hk (OW_nonneg X hh0 r U w)
      · rw [Set.indicator_of_notMem hw]
        simp only [mul_zero]
        exact mul_nonneg (OW_nonneg X hh0 r U w) (Wt_nonneg hR _ _)
  | succ n ih =>
    intro τ hτ h0 hh0 m r hr U hU lam hlam
    set C := ((d : ℝ) + 2) * K with hCdef
    let B : Set Ω := {w | lam ≤ Wt C R (τ 0) (X (τ 0) w)}
    let U' : Set (EuclideanSpace ℝ (Fin d)) := {x | Wt C R (τ 0) x < lam}
    have hU' : IsOpen U' := isOpen_lt (Wt_continuous _ _ _) continuous_const
    have hBm : MeasurableSet B := measurableSet_le measurable_const (hWm _)
    let r' : Fin (m + 1) → ℝ≥0 := Fin.snoc r (τ 0)
    let Us : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d)) := Fin.snoc U U'
    have hUs : ∀ j, IsOpen (Us j) := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Us, Fin.snoc_last]; exact hU'
      · simp only [Us, Fin.snoc_castSucc]; exact hU i
    have hOW' : ∀ w, OW X h0 r' Us w = OW X h0 r U w * Bᶜ.indicator 1 w := by
      intro w
      unfold OW
      rw [Fin.prod_univ_castSucc]
      simp only [r', Us, Fin.snoc_castSucc, Fin.snoc_last]
      have : U'.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (X (τ 0) w) = Bᶜ.indicator 1 w := by
        by_cases hw : w ∈ B
        · have : X (τ 0) w ∉ U' := by
            intro h
            have h' : Wt C R (τ 0) (X (τ 0) w) < lam := h
            have hw' : lam ≤ Wt C R (τ 0) (X (τ 0) w) := hw
            linarith
          rw [Set.indicator_of_notMem this, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw)]
        · have : X (τ 0) w ∈ U' := by
            have hw' : ¬ lam ≤ Wt C R (τ 0) (X (τ 0) w) := hw
            exact not_le.mp hw'
          rw [Set.indicator_of_mem this, Set.indicator_of_mem (Set.mem_compl hw)]
          rfl
      rw [this]; ring
    have hτ01 : τ 0 ≤ τ 1 := hτ (Fin.zero_le _)
    have hr' : ∀ j, r' j ≤ Fin.tail τ 0 := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [r', Fin.snoc_last, Fin.tail]; exact hτ01
      · simp only [r', Fin.snoc_castSucc, Fin.tail]; exact (hr i).trans hτ01
    have hr'0 : ∀ j, r' j ≤ τ 0 := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [r', Fin.snoc_last]; exact le_rfl
      · simp only [r', Fin.snoc_castSucc]; exact hr i
    have hih := ih (Fin.tail τ) (fun i j hij => hτ (Fin.succ_le_succ_iff.mpr hij)) h0 hh0 r' hr' Us
      hUs hlam
    have hsup := super_W' hK P X hX hR hτ01 h0 hh0 r' hr'0 Us hUs
    set E : Set Ω := {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} with hE
    set E' : Set Ω := {w | ∃ k, lam ≤ Wt C R (Fin.tail τ k) (X (Fin.tail τ k) w)} with hE'
    have hEm : MeasurableSet E := measurableSet_exists_le_of_fin hXm τ
    have hE'm : MeasurableSet E' := measurableSet_exists_le_of_fin hXm (Fin.tail τ)
    have hpt : ∀ w, OW X h0 r U w * E.indicator 1 w ≤
        OW X h0 r U w * B.indicator 1 w + OW X h0 r' Us w * E'.indicator 1 w := by
      intro w
      rw [hOW']
      by_cases hwB : w ∈ B
      · have hwE : w ∈ E := ⟨0, hwB⟩
        rw [Set.indicator_of_mem hwE, Set.indicator_of_mem hwB,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hwB)]
        simp
      · rw [Set.indicator_of_notMem hwB, Set.indicator_of_mem (Set.mem_compl hwB)]
        simp only [Pi.one_apply, mul_zero, zero_add, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (OW_nonneg X hh0 r U w)
        by_cases hwE : w ∈ E
        · rw [Set.indicator_of_mem hwE]
          obtain ⟨k, hk⟩ := hwE
          refine Fin.cases (fun hk => absurd hk hwB) (fun k' hk => ?_) k hk
          rw [Set.indicator_of_mem (show w ∈ E' from ⟨k', hk⟩)]
        · rw [Set.indicator_of_notMem hwE]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hind : ∀ (S : Set Ω) (w : Ω), |S.indicator (1 : Ω → ℝ) w| ≤ 1 := fun S w => by
      unfold Set.indicator; split_ifs <;> simp
    have iOWind : ∀ {m : ℕ} (rr : Fin m → ℝ≥0) (UU : Fin m → Set (EuclideanSpace ℝ (Fin d))),
        (∀ j, IsOpen (UU j)) → ∀ (S : Set Ω), MeasurableSet S →
        Integrable (fun w => OW X h0 rr UU w * S.indicator 1 w) P := fun rr UU hUU S hS =>
      intb P ((measurable_OW hXm h0 rr hUU).mul (measurable_const.indicator hS))
        (C := ‖h0‖ * 1) fun w => by
          rw [abs_mul]; exact mul_le_mul (hOWb h0 hh0 rr UU w) (hind S w) (abs_nonneg _)
            (norm_nonneg _)
    have iOWW : ∀ {m : ℕ} (rr : Fin m → ℝ≥0) (UU : Fin m → Set (EuclideanSpace ℝ (Fin d))),
        (∀ j, IsOpen (UU j)) → ∀ (S : Set Ω), MeasurableSet S →
        Integrable (fun w => OW X h0 rr UU w * S.indicator 1 w * Wt C R (τ 0) (X (τ 0) w)) P :=
      fun rr UU hUU S hS => intb P (((measurable_OW hXm h0 rr hUU).mul
        (measurable_const.indicator hS)).mul (hWm _)) (C := ‖h0‖ * 1 * (2 * R)) fun w => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hOWb h0 hh0 rr UU w) (hind S w) (abs_nonneg _)
            (norm_nonneg _)) (hWb _ w) (abs_nonneg _) (by positivity)
    have step1 : lam * ∫ w, OW X h0 r U w * E.indicator 1 w ∂P ≤
        lam * ∫ w, OW X h0 r U w * B.indicator 1 w ∂P +
          lam * ∫ w, OW X h0 r' Us w * E'.indicator 1 w ∂P := by
      rw [← mul_add, ← integral_add (iOWind r U hU B hBm) (iOWind r' Us hUs E' hE'm)]
      exact mul_le_mul_of_nonneg_left (integral_mono (iOWind r U hU E hEm)
        ((iOWind r U hU B hBm).add (iOWind r' Us hUs E' hE'm)) hpt) hlam.le
    have step2 : lam * ∫ w, OW X h0 r U w * B.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r U w * B.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((iOWind r U hU B hBm).const_mul _) (iOWW r U hU B hBm) fun w => ?_
      by_cases hwB : w ∈ B
      · rw [Set.indicator_of_mem hwB]
        simp only [Pi.one_apply, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hwB (OW_nonneg X hh0 r U w)
      · rw [Set.indicator_of_notMem hwB]; simp
    have step3 : ∫ w, OW X h0 r' Us w * Wt C R (τ 0) (X (τ 0) w) ∂P =
        ∫ w, OW X h0 r U w * Bᶜ.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      congr 1; funext w; rw [hOW']
    have step4 : ∫ w, OW X h0 r U w * B.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P +
        ∫ w, OW X h0 r U w * Bᶜ.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P =
        ∫ w, OW X h0 r U w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      rw [← integral_add (iOWW r U hU B hBm) (iOWW r U hU Bᶜ hBm.compl)]
      congr 1; funext w
      by_cases hwB : w ∈ B
      · rw [Set.indicator_of_mem hwB, Set.indicator_of_notMem (show w ∉ Bᶜ from fun h => h hwB)]
        simp
      · rw [Set.indicator_of_notMem hwB, Set.indicator_of_mem (Set.mem_compl hwB)]
        simp
    have hih' : lam * ∫ w, OW X h0 r' Us w * E'.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r' Us w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      refine hih.trans ?_
      have := hsup
      simpa [Fin.tail] using this
    linarith
end maximal'
section ne'
variable {K : ℝ} (hK : 0 ≤ K) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SuperP P X K)
include hK hX in
lemma finite_bound' (N : ℝ≥0) (S : Finset ℝ≥0) (hS : ∀ q ∈ S, q ≤ N) {ρ lam : ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    P.real {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} ≤
      Real.exp ((d + 2) * K * N) * (1 + (ρ + 1) ^ 2) / lam := by
  set C : ℝ := ((d : ℝ) + 2) * K with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hbound0 : 0 ≤ Real.exp (C * N) * (1 + (ρ + 1) ^ 2) / lam := by positivity
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have : {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} = ∅ := by
      ext w; simp [hSe]
    rw [this]; simpa using hbound0
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by
    have := Finset.card_pos.mpr hSne; omega⟩
  let τ : Fin (n + 1) → ℝ≥0 := S.orderEmbOfFin hn
  have hτm : Monotone τ := (S.orderEmbOfFin hn).monotone
  have hXm := hX.1
  set lam' : ℝ := Real.exp (-(C * N)) * lam with hlam'
  have hlam'0 : 0 < lam' := mul_pos (Real.exp_pos _) hlam
  let h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ := cutoffEL ρ
  have hh0 : ∀ x, 0 ≤ h0 x := cutoffEL_nonneg ρ
  have hR : 0 < lam := hlam
  have hmax := maximal_ineq' hK P X hX hR n τ hτm h0 hh0
    (m := 0) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j) hlam'0
  have hsup := super_W' hK P X hX hR (s := 0) (t := τ 0) zero_le
    h0 hh0 (m := 0) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j)
  have hOW : ∀ w, OW X h0 (Fin.elim0 : Fin 0 → ℝ≥0)
      (Fin.elim0 : Fin 0 → Set (EuclideanSpace ℝ (Fin d))) w = h0 (X 0 w) := fun w => by
    simp [OW]
  simp only [hOW] at hmax hsup
  have hWm : ∀ u : ℝ≥0, Measurable (fun w => Wt C lam u (X u w)) := fun u =>
    (Wt_continuous _ _ u).measurable.comp (measurable_eval' hXm u)
  have h0m : Measurable (fun w => h0 (X 0 w)) := h0.continuous.measurable.comp (measurable_eval' hXm 0)
  have h0bd : ∫ w, h0 (X 0 w) * Wt C lam 0 (X 0 w) ∂P ≤ 1 + (ρ + 1) ^ 2 := by
    have hpt : ∀ w, h0 (X 0 w) * Wt C lam 0 (X 0 w) ≤ 1 + (ρ + 1) ^ 2 := by
      intro w
      have hW : Wt C lam 0 (X 0 w) ≤ Vf (X 0 w) := by
        unfold Wt; simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
        exact psiR_le (Vf_pos _).le
      exact (mul_le_mul_of_nonneg_left hW (hh0 _)).trans (cutoffEL_mul_V_le hρ _)
    calc _ ≤ ∫ _w, (1 + (ρ + 1) ^ 2 : ℝ) ∂P := by
          apply integral_mono _ (integrable_const _) hpt
          refine intb P (h0m.mul (hWm 0)) (C := 1 * (2 * lam)) fun w => ?_
          rw [abs_mul, abs_of_nonneg (hh0 _), abs_of_nonneg (Wt_nonneg hR _ _)]
          exact mul_le_mul (cutoffEL_le_one ρ _) (Wt_le hC0 hR _ _) (Wt_nonneg hR _ _) zero_le_one
      _ = 1 + (ρ + 1) ^ 2 := by simp
  set E : Set Ω := {w | ∃ k, lam' ≤ Wt C lam (τ k) (X (τ k) w)} with hE
  have hEm : MeasurableSet E := measurableSet_exists_le_of_fin hXm τ
  set A : Set Ω := {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} with hA
  have hAE : ∀ w, A.indicator (1 : Ω → ℝ) w ≤ h0 (X 0 w) * E.indicator 1 w := by
    intro w
    by_cases hw : w ∈ A
    · obtain ⟨hw0, q, hqS, hq⟩ := hw
      have hq' : q ∈ Set.range τ := by
        rw [show Set.range τ = (S : Set ℝ≥0) from Finset.range_orderEmbOfFin S hn]; exact hqS
      obtain ⟨k, hk⟩ := hq'
      have hwE : w ∈ E := by
        refine ⟨k, ?_⟩
        rw [hk]
        unfold Wt
        have h1 : Real.exp (-(C * N)) ≤ Real.exp (-(C * q)) := Real.exp_le_exp.mpr (by
          have : (q : ℝ) ≤ N := by exact_mod_cast hS q hqS
          nlinarith)
        have h2 : lam ≤ psiR lam (Vf (X q w)) := by
          have := psiR_ge_min hR (Vf_pos (X q w)).le
          rw [min_eq_right hq] at this; exact this
        rw [hlam']
        exact mul_le_mul h1 h2 hlam.le (Real.exp_pos _).le
      rw [Set.indicator_of_mem (show w ∈ A from ⟨hw0, q, hqS, hq⟩), Set.indicator_of_mem hwE,
        cutoffEL_eq_one hw0]
      simp
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (hh0 _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hAm : MeasurableSet A := by
    have : A = {w | ‖X 0 w‖ ≤ ρ} ∩ ⋃ q ∈ S, {w | lam ≤ Vf (X q w)} := by
      ext w; simp [A]
    rw [this]
    refine (measurableSet_le (measurable_eval' hXm 0).norm measurable_const).inter
      (MeasurableSet.biUnion S.countable_toSet fun q _ => measurableSet_le measurable_const
        ((Vf_contDiff.continuous.measurable).comp (measurable_eval' hXm q)))
  have hPA : P.real A ≤ ∫ w, h0 (X 0 w) * E.indicator 1 w ∂P := by
    rw [← integral_indicator_one hAm]
    refine integral_mono (intb P (measurable_const.indicator hAm) (C := 1) fun w => by
        unfold Set.indicator; split_ifs <;> simp)
      (intb P (h0m.mul (measurable_const.indicator hEm)) (C := 1) fun w => by
        rw [abs_mul, abs_of_nonneg (hh0 _)]
        calc _ ≤ 1 * 1 := mul_le_mul (cutoffEL_le_one ρ _) (by unfold Set.indicator; split_ifs <;> simp)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _) hAE
  have hchain : lam' * P.real A ≤ 1 + (ρ + 1) ^ 2 :=
    (mul_le_mul_of_nonneg_left hPA hlam'0.le).trans (hmax.trans (hsup.trans (by
      simpa using h0bd)))
  rw [le_div_iff₀ hlam]
  have : Real.exp (-(C * N)) * Real.exp (C * N) = 1 := by rw [← Real.exp_add]; simp
  calc P.real A * lam = (Real.exp (-(C * N)) * Real.exp (C * N)) * (lam * P.real A) := by
        rw [this]; ring
    _ = Real.exp (C * N) * (lam' * P.real A) := by rw [hlam']; ring
    _ ≤ Real.exp (C * N) * (1 + (ρ + 1) ^ 2) := mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le
end ne'
end generic
section stop
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
def stopP (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℚ≥0) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  fun t w => X (min t ((τ w : ℚ≥0) : ℝ≥0)) w
lemma measurable_stopP {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {τ : Ω → ℚ≥0} (hτ : Measurable τ) :
    Measurable (fun z : ℝ≥0 × Ω => stopP X τ z.1 z.2) := by
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
  exact hX.comp ((measurable_fst.min (hτr.comp measurable_snd)).prodMk measurable_snd)
lemma superP_of_upTo
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℚ≥0) (hX : SolvesUpTo a b μ P X τ) :
    SuperP P (stopP X τ) K := by
  have hXm := hX.1
  have hτ := hX.2.1
  have hYm := measurable_stopP hXm hτ
  refine ⟨hYm, ?_⟩
  intro R hR s t hst n r hr h hh
  have hψVm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => psiR R (Vf x)) :=
    (psiR_contDiff.continuous.comp Vf_contDiff.continuous).measurable
  have hLb : ∀ x : EuclideanSpace ℝ (Fin d), |psiR R (Vf x)| ≤ 2 * R := fun x => by
    rw [abs_of_nonneg (psiV_bound hR x).1]; exact (psiV_bound hR x).2
  have hL0 : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ psiR R (Vf x) := fun x => (psiV_bound hR x).1
  have hC0 : (0 : ℝ) ≤ (d + 2) * K := by positivity
  refine super_gronwall (stopP X τ) hYm P hψVm hLb hC0 (measurable_hist hYm r h)
    (abs_hist_le (stopP X τ) r h) hst ?_
  intro t' hst'
  set C : ℝ := ((d : ℝ) + 2) * K with hCdef
  set Y := stopP X τ with hYdef
  set H : Ω → ℝ := fun w => ∏ i, h i (Y (r i) w) with hHdef
  have hH0 : ∀ w, 0 ≤ H w := fun w => Finset.prod_nonneg fun i _ => hh i _
  have hHm : Measurable H := measurable_hist hYm r h
  have hHb : ∀ w, |H w| ≤ ∏ i, ‖h i‖ := abs_hist_le Y r h
  have hBH : 0 ≤ ∏ i, ‖h i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  set G := Gf a b (lyapF R) with hG
  obtain ⟨MG, hMG0, hMG⟩ := exists_gen_bound a b hlocal lyapF_contDiff
    (lyapF_hasCompactSupport hR) t'
  have hGb : ∀ u : ℝ≥0, u ≤ t' → ∀ x, |G (u, x)| ≤ MG := fun u hu x => (hMG u hu x).1
  have hGm : Measurable G := (measurable_gen a b ha hb lyapF_contDiff).1
  have hgen : ∀ (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), G (u, x) ≤ C * psiR R (Vf x) :=
    fun u x => gen_lyapF_le hR (fun y => a (u, y)) (fun y => b (u, y))
      (fun y v => hnonneg _ v) hK (fun y => hgr u y) x
  set τr : Ω → ℝ≥0 := fun w => ((τ w : ℚ≥0) : ℝ≥0) with hτrdef
  have hτr : Measurable τr := (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
  have h0 := hX.2.2.2 (lyapF R) lyapF_contDiff (lyapF_hasCompactSupport hR) s t' hst' n r hr h
  have hPI0 : ∀ (u : ℝ≥0) (w : Ω), PI G X u u w = 0 := fun u w => by simp [PI]
  have hpt : ∀ w, mpInc a b (lyapF R) X (min s (τr w)) (min t' (τr w)) w *
      ∏ i, h i (X (r i) w) =
      (psiR R (Vf (Y t' w)) - psiR R (Vf (Y s w))) * H w -
        PI G X (min s (τr w)) (min t' (τr w)) w * H w := by
    intro w
    by_cases hτs : τr w ≤ s
    · have e1 : min s (τr w) = τr w := min_eq_right hτs
      have e2 : min t' (τr w) = τr w := min_eq_right (hτs.trans hst')
      have e3 : Y t' w = Y s w := by
        simp only [hYdef, stopP]
        show X (min t' (τr w)) w = X (min s (τr w)) w
        rw [e1, e2]
      rw [e1, e2, mpInc_self, hPI0, e3]; ring
    · push_neg at hτs
      have e1 : min s (τr w) = s := min_eq_left hτs.le
      have hHw : ∏ i, h i (X (r i) w) = H w := Finset.prod_congr rfl fun i _ => by
        simp only [hYdef, stopP]
        show h i (X (r i) w) = h i (X (min (r i) (τr w)) w)
        rw [min_eq_left ((hr i).trans hτs.le)]
      have eYs : Y s w = X s w := by
        simp only [hYdef, stopP]
        show X (min s (τr w)) w = X s w
        rw [e1]
      have eYt : Y t' w = X (min t' (τr w)) w := rfl
      rw [hHw, e1, eYs, eYt]
      simp only [mpInc, lyapF]
      ring
  have iL : ∀ u : ℝ≥0, Integrable (fun w => psiR R (Vf (Y u w)) * H w) P := fun u =>
    Integrable.of_bound ((hψVm.comp (measurable_eval' hYm u)).mul hHm).aestronglyMeasurable
      (2 * R * ∏ i, ‖h i‖) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hLb _) (hHb w) (abs_nonneg _) (by linarith))
  have hmI : Measurable (fun w => mpInc a b (lyapF R) X (min s (τr w)) (min t' (τr w)) w) :=
    measurable_mpInc_var (GB_of_local hlocal) ha hb hXm lyapF_contDiff
      (lyapF_hasCompactSupport hR) (measurable_const.min hτr) (measurable_const.min hτr)
  have hPIm : Measurable (fun w => PI G X (min s (τr w)) (min t' (τr w)) w * H w) := by
    have e : (fun w => PI G X (min s (τr w)) (min t' (τr w)) w * H w) =
        fun w => (psiR R (Vf (Y t' w)) - psiR R (Vf (Y s w))) * H w -
          mpInc a b (lyapF R) X (min s (τr w)) (min t' (τr w)) w * ∏ i, h i (X (r i) w) := by
      funext w; rw [hpt w]; ring
    rw [e]
    exact (((hψVm.comp (measurable_eval' hYm t')).sub (hψVm.comp (measurable_eval' hYm s))).mul
      hHm).sub (hmI.mul (measurable_hist hXm r h))
  have iPI : Integrable (fun w => PI G X (min s (τr w)) (min t' (τr w)) w * H w) P := by
    refine Integrable.of_bound hPIm.aestronglyMeasurable (MG * t' * ∏ i, ‖h i‖)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hab := abs_PI_le G X hGb (min_le_min_right (τr w) hst') (min_le_left _ _) w
    have h1 : ((min t' (τr w) : ℝ≥0) : ℝ) ≤ t' := by exact_mod_cast min_le_left _ _
    have h2 : (0 : ℝ) ≤ ((min s (τr w) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hPIb : |PI G X (min s (τr w)) (min t' (τr w)) w| ≤ MG * t' :=
      hab.trans (mul_le_mul_of_nonneg_left (by linarith) hMG0)
    exact mul_le_mul hPIb (hHb w) (abs_nonneg _) (by positivity)
  have hpath2 : Measurable (fun p : ℝ × Ω => C * psiR R (Vf (Y p.1.toNNReal p.2))) :=
    measurable_const.mul (measurable_path hYm (φ := fun z => psiR R (Vf z.2))
      (hψVm.comp measurable_snd))
  have hLabs : ∀ x : EuclideanSpace ℝ (Fin d), |C * psiR R (Vf x)| ≤ C * (2 * R) := fun x => by
    rw [abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_left (hLb x) hC0
  have hst'R : (s : ℝ) ≤ t' := by exact_mod_cast hst'
  have iR : Integrable (fun w => (∫ u in (s : ℝ)..(t' : ℝ), C * psiR R (Vf (Y u.toNNReal w))) *
      H w) P := by
    refine Integrable.of_bound ((measurable_iint hpath2 _ _).mul hHm).aestronglyMeasurable
      (C * (2 * R) * |(t' : ℝ) - s| * ∏ i, ‖h i‖) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hHb w) (abs_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
      (Real.norm_eq_abs _).symm ▸ hLabs _
  have hid : ∫ w, psiR R (Vf (Y t' w)) * H w ∂P - ∫ w, psiR R (Vf (Y s w)) * H w ∂P =
      ∫ w, PI G X (min s (τr w)) (min t' (τr w)) w * H w ∂P := by
    have e0 : ∫ w, ((psiR R (Vf (Y t' w)) - psiR R (Vf (Y s w))) * H w -
        PI G X (min s (τr w)) (min t' (τr w)) w * H w) ∂P = 0 := by
      rw [← h0]; congr 1; funext w; rw [hpt w]
    rw [integral_sub (((iL t').sub (iL s)).congr (ae_of_all _ fun w => by
        simp only [Pi.sub_apply]; ring)) iPI] at e0
    rw [← integral_sub (iL t') (iL s)]
    have : ∫ w, psiR R (Vf (Y t' w)) * H w - psiR R (Vf (Y s w)) * H w ∂P =
        ∫ w, (psiR R (Vf (Y t' w)) - psiR R (Vf (Y s w))) * H w ∂P := by
      congr 1; funext w; ring
    rw [this]; linarith
  rw [hid]
  refine integral_mono iPI iR fun w => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hH0 w)
  have hRHS0 : 0 ≤ ∫ u in (s : ℝ)..(t' : ℝ), C * psiR R (Vf (Y u.toNNReal w)) :=
    intervalIntegral.integral_nonneg hst'R fun u _ => mul_nonneg hC0 (hL0 _)
  by_cases hτs : τr w ≤ s
  · rw [min_eq_right hτs, min_eq_right (hτs.trans hst'), hPI0]
    exact hRHS0
  push_neg at hτs
  rw [min_eq_left hτs.le]
  set β := min t' (τr w) with hβ
  have hsβ : s ≤ β := le_min hst' hτs.le
  have hsβR : (s : ℝ) ≤ β := by exact_mod_cast hsβ
  have hβt'R : (β : ℝ) ≤ t' := by exact_mod_cast min_le_left _ _
  have hpath1 : Measurable (fun p : ℝ × Ω => G (p.1.toNNReal, X p.1.toNNReal p.2)) :=
    measurable_path hXm hGm
  have hpathX : Measurable (fun p : ℝ × Ω => C * psiR R (Vf (X p.1.toNNReal p.2))) :=
    measurable_const.mul (measurable_path hXm (φ := fun z => psiR R (Vf z.2))
      (hψVm.comp measurable_snd))
  have step1 : PI G X s β w ≤ ∫ u in (s : ℝ)..(β : ℝ), C * psiR R (Vf (X u.toNNReal w)) := by
    unfold PI
    apply intervalIntegral.integral_mono_on hsβR
    · exact ii_of_meas_bound hsβR (meas_section hpath1 w) (C := MG)
        fun u hu => hGb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hβt'R)) _
    · exact ii_of_meas_bound hsβR (meas_section hpathX w) (C := C * (2 * R)) fun u _ => hLabs _
    · intro u _; exact hgen _ _
  have step2 : ∫ u in (s : ℝ)..(β : ℝ), C * psiR R (Vf (X u.toNNReal w)) =
      ∫ u in (s : ℝ)..(β : ℝ), C * psiR R (Vf (Y u.toNNReal w)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hsβR] at hu
    have hu' : u.toNNReal ≤ τr w :=
      Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (by exact_mod_cast min_le_right _ _))
    simp only [hYdef, stopP]
    show C * psiR R (Vf (X u.toNNReal w)) = C * psiR R (Vf (X (min u.toNNReal (τr w)) w))
    rw [min_eq_left hu']
  have step3 : ∫ u in (s : ℝ)..(β : ℝ), C * psiR R (Vf (Y u.toNNReal w)) ≤
      ∫ u in (s : ℝ)..(t' : ℝ), C * psiR R (Vf (Y u.toNNReal w)) :=
    intervalIntegral.integral_mono_interval le_rfl hsβR hβt'R
      (ae_of_all _ fun u => mul_nonneg hC0 (hL0 _))
      (ii_of_meas_bound hst'R (meas_section hpath2 w) (C := C * (2 * R)) fun u _ => hLabs _)
  linarith
end stop
lemma upTo_finite_bound {d : ℕ}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℚ≥0) (hX : SolvesUpTo a b μ P X τ)
    (N : ℝ≥0) (S : Finset ℝ≥0) (hS : ∀ q ∈ S, q ≤ N) {ρ lam : ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    P.real {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X (min q ((τ w : ℚ≥0) : ℝ≥0)) w)} ≤
      Real.exp ((d + 2) * K * N) * (1 + (ρ + 1) ^ 2) / lam := by
  have h := finite_bound' hK P (stopP X τ)
    (superP_of_upTo a b ha hb hnonneg hlocal hK hgr μ P X τ hX) N S hS hρ hlam
  have e : {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X (min q ((τ w : ℚ≥0) : ℝ≥0)) w)} =
      {w | ‖stopP X τ 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (stopP X τ q w)} := by
    ext w; simp [stopP]
  rw [e]; exact h
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section stages
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
noncomputable def Xs (j : ℕ) : ℝ≥0 → Om → E d := (stage A B cen rad ξ0 j).1
noncomputable def τs (j : ℕ) : Om → ℚ≥0 := (stage A B cen rad ξ0 j).2
lemma τs_mono {j J : ℕ} (h : j ≤ J) (w : Om) :
    τs A B cen rad ξ0 j w ≤ τs A B cen rad ξ0 J w := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_mono A B cen rad ξ0 _ w)
lemma Xs_agree {j J : ℕ} (h : j ≤ J) (w : Om) {t : ℝ≥0}
    (ht : t ≤ τs A B cen rad ξ0 j w) : Xs A B cen rad ξ0 J t w = Xs A B cen rad ξ0 j t w := by
  induction h with
  | refl => rfl
  | step hjm ih =>
    rename_i m
    have hm : t ≤ ((τs A B cen rad ξ0 m w : ℚ≥0) : ℝ≥0) :=
      ht.trans (by exact_mod_cast τs_mono A B cen rad ξ0 hjm w)
    rw [← ih]
    exact stage_agree A B cen rad ξ0 m w hm
lemma Xs_zero (hξ : Measurable ξ0) (hrad : ∀ N k, 0 < rad N k) (j : ℕ) (w : Om) :
    Xs A B cen rad ξ0 j 0 w = ξ0 (w 0) :=
  (sInv_stage A B cen rad ξ0 hξ hrad j).2.2.2.2.2 w
end stages
section allstages
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
theorem upTo_stage (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    (hA : ∀ N k, Measurable (A N k)) (hB : ∀ N k, Measurable (B N k))
    (hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖A N k z‖ ≤ M ∧ ‖B N k z‖ ≤ M)
    (hagr : ∀ (N k : ℕ) (t : ℝ≥0) (x : E d), t ≤ (N : ℝ≥0) → dist x (cen N k) < rad N k →
      A N k (t, x) = a (t, x) ∧ B N k (t, x) = b (t, x))
    (hrad : ∀ N k, 0 < rad N k)
    (hcov : ∀ N (x : E d), ∃ k, dist x (cen N k) < rad N k / 8)
    (hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A N k (s + z.1, z.2))
              (fun z => B N k (s + z.1, z.2)) ν P X)
    (μ : Measure (E d)) (hξ : Measurable ξ0) (hμ : (volume : Measure I).map ξ0 = μ) (j : ℕ) :
    SolvesUpTo a b μ Pinf (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) := by
  induction j with
  | zero =>
    refine ⟨?_, measurable_const, ?_, ?_⟩
    · exact hξ.comp ((measurable_pi_apply 0).comp measurable_snd)
    · have e : Xs A B cen rad ξ0 0 0 = ξ0 ∘ (fun w : Om => w 0) := rfl
      rw [e, ← Measure.map_map hξ (measurable_pi_apply 0), ← hμ]
      congr 1
      unfold Pinf
      exact Measure.infinitePi_map_eval _ 0
    · intro f hf hfc s t hst n rr hrr h
      have e : ∀ w : Om, ((τs A B cen rad ξ0 0 w : ℚ≥0) : ℝ≥0) = 0 := fun w => by
        simp [τs, stage]
      simp only [e, min_zero, mpInc_self, zero_mul, integral_zero]
  | succ j ih =>
    have hinv := sInv_stage A B cen rad ξ0 hξ hrad j
    exact step_upTo A B cen rad ha hb hgb hA hB hbd hagr hrad hcov hex μ j hinv.1 hinv.2.1 ih
theorem esc_bound (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (E d)) (hξ : Measurable ξ0) (hrad : ∀ N k, 0 < rad N k)
    (hall : ∀ j, SolvesUpTo a b μ Pinf (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j))
    (T : ℝ≥0) {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    Pinf {w | ‖ξ0 (w 0)‖ ≤ ρ ∧ ∃ j, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ T ∧ q ≤ τs A B cen rad ξ0 j w ∧
        lam ≤ Vf (Xs A B cen rad ξ0 j q w)} ≤
      ENNReal.ofReal (Real.exp ((d + 2) * K * T) * (1 + (ρ + 1) ^ 2) / lam) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set S : ℕ → Finset ℝ≥0 := fun k => ((Finset.range k).image (fun i => ((e i : ℚ≥0) : ℝ≥0))).filter
    (fun t => t ≤ T) with hS
  set Ev : ℕ → Set Om := fun n => {w | ‖ξ0 (w 0)‖ ≤ ρ ∧ ∃ i < n, ((e i : ℚ≥0) : ℝ≥0) ≤ T ∧
    e i ≤ τs A B cen rad ξ0 n w ∧ lam ≤ Vf (Xs A B cen rad ξ0 n (e i) w)} with hEv
  have hsub : {w | ‖ξ0 (w 0)‖ ≤ ρ ∧ ∃ j, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ T ∧
      q ≤ τs A B cen rad ξ0 j w ∧ lam ≤ Vf (Xs A B cen rad ξ0 j q w)} ⊆ ⋃ n, Ev n := by
    rintro w ⟨h0, j, q, hqT, hqτ, hV⟩
    obtain ⟨i, rfl⟩ := he q
    refine mem_iUnion.2 ⟨max j (i + 1), h0, i, by omega, hqT, ?_, ?_⟩
    · exact hqτ.trans (τs_mono A B cen rad ξ0 (le_max_left _ _) w)
    · rw [Xs_agree A B cen rad ξ0 (le_max_left _ _) w (by exact_mod_cast hqτ)]
      exact hV
  have hmono : Monotone Ev := by
    intro n n' hnn' w ⟨h0, i, hi, hT, hτ, hV⟩
    refine ⟨h0, i, by omega, hT, hτ.trans (τs_mono A B cen rad ξ0 hnn' w), ?_⟩
    rw [Xs_agree A B cen rad ξ0 hnn' w (by exact_mod_cast hτ)]
    exact hV
  have hbound : ∀ n, Pinf (Ev n) ≤
      ENNReal.ofReal (Real.exp ((d + 2) * K * T) * (1 + (ρ + 1) ^ 2) / lam) := by
    intro n
    have hfb := upTo_finite_bound a b ha hb hnonneg hlocal hK hgr μ Pinf
      (Xs A B cen rad ξ0 n) (τs A B cen rad ξ0 n) (hall n) T (S n)
      (fun q hq => (Finset.mem_filter.mp hq).2) hρ hlam
    have hsub2 : Ev n ⊆ {w | ‖Xs A B cen rad ξ0 n 0 w‖ ≤ ρ ∧ ∃ q ∈ S n,
        lam ≤ Vf (Xs A B cen rad ξ0 n (min q ((τs A B cen rad ξ0 n w : ℚ≥0) : ℝ≥0)) w)} := by
      rintro w ⟨h0, i, hi, hT, hτ, hV⟩
      refine ⟨by rw [Xs_zero A B cen rad ξ0 hξ hrad]; exact h0, ((e i : ℚ≥0) : ℝ≥0), ?_, ?_⟩
      · simp only [hS, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        exact ⟨⟨i, hi, rfl⟩, hT⟩
      · rw [min_eq_left (by exact_mod_cast hτ)]; exact hV
    calc Pinf (Ev n) ≤ Pinf {w | ‖Xs A B cen rad ξ0 n 0 w‖ ≤ ρ ∧ ∃ q ∈ S n,
          lam ≤ Vf (Xs A B cen rad ξ0 n (min q ((τs A B cen rad ξ0 n w : ℚ≥0) : ℝ≥0)) w)} :=
          measure_mono hsub2
      _ = ENNReal.ofReal (Pinf.real {w | ‖Xs A B cen rad ξ0 n 0 w‖ ≤ ρ ∧ ∃ q ∈ S n,
          lam ≤ Vf (Xs A B cen rad ξ0 n (min q ((τs A B cen rad ξ0 n w : ℚ≥0) : ℝ≥0)) w)}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfb
  calc _ ≤ Pinf (⋃ n, Ev n) := measure_mono hsub
    _ = ⨆ n, Pinf (Ev n) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hbound
end allstages
end EthierKurtz.EL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
lemma disp_fderiv_shift (φ : (E d) → ℝ) (z x : E d) :
    fderiv ℝ (fun y => φ (y - z)) x = fderiv ℝ φ (x - z) := by
  have : (fun y => φ (y - z)) = fun y => φ (y + -z) := by
    funext y; rw [sub_eq_add_neg]
  rw [this, fderiv_comp_add_right, ← sub_eq_add_neg]
lemma disp_gen_bound (g : ContDiffBump (0 : E d)) :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧ ∀ (A : (E d) → (E d) →L[ℝ] (E d)) (v : (E d) → E d)
      (z x : E d), |diffusionOperator A v (fun y => g (y - z)) x| ≤
        (1 / 2) * ((d : ℝ) * ((d : ℝ) * (‖A x‖ * B2))) + B1 * ‖v x‖ := by
  have hg : ContDiff ℝ ∞ (g : (E d) → ℝ) := g.contDiff
  obtain ⟨B1, hB1⟩ := (g.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  have hB2 : ∀ j : Fin d, ∃ B, ∀ y,
      ‖fderiv ℝ (fun y => fderiv ℝ (g : (E d) → ℝ) y (EuclideanSpace.single j 1)) y‖ ≤ B :=
    fun j => ((g.hasCompactSupport.fderiv_apply (𝕜 := ℝ)
      (EuclideanSpace.single j 1)).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((fderiv_apply_smooth hg _).continuous_fderiv (by simp))
  choose B2 hB2 using hB2
  set C2 := ∑ j, max (B2 j) 0 with hC2
  have hC2j : ∀ j, max (B2 j) 0 ≤ C2 := fun j =>
    Finset.single_le_sum (f := fun j => max (B2 j) 0) (fun i _ => le_max_right _ _)
      (Finset.mem_univ j)
  refine ⟨max B1 0, C2, le_max_right _ _, Finset.sum_nonneg fun j _ => le_max_right _ _,
    fun A v z x => ?_⟩
  have hD1 : fderiv ℝ (fun y => g (y - z)) = fun y => fderiv ℝ (g : (E d) → ℝ) (y - z) := by
    funext y; exact disp_fderiv_shift _ z y
  have hD2 : ∀ j : Fin d, fderiv ℝ (fun y => fderiv ℝ (fun y => g (y - z)) y
      (EuclideanSpace.single j 1)) x =
      fderiv ℝ (fun y => fderiv ℝ (g : (E d) → ℝ) y (EuclideanSpace.single j 1)) (x - z) := by
    intro j
    rw [hD1]
    exact disp_fderiv_shift (fun y => fderiv ℝ (g : (E d) → ℝ) y (EuclideanSpace.single j 1)) z x
  unfold diffusionOperator
  simp only [hD2]
  rw [hD1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hterm : ∀ i j : Fin d, |(A x (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ (g : (E d) → ℝ) y (EuclideanSpace.single j 1)) (x - z)
          (EuclideanSpace.single i 1)| ≤ ‖A x‖ * C2 := by
      intro i j
      rw [abs_mul]
      refine mul_le_mul (coord_le _ i j) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
      exact ((hB2 j _).trans (le_max_left _ _)).trans (hC2j j)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        hterm i j))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  · rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((hB1 _).trans (le_max_left _ _)) (norm_nonneg _)
lemma disp_finite {α : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {β : ℝ≥0 × (E d) → (E d)}
    (hα : Measurable α) (hβ : Measurable β) (hgb : GB α β)
    {ν : Measure (E d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → E d}
    (hZ : SolvesTimeInhomogeneousDiffusion α β ν P Z)
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {C : ℝ}
    (hGf : ∀ u x, |Gf α β f (u, x)| ≤ C) (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    {z : E d} {ε η : ℝ} (hf1 : ∀ y, dist y z ≤ η → f y = 1)
    (hf0 : ∀ y, ε ≤ dist y z → f y = 0)
    (δ : ℚ≥0) {S : Set (E d)} (hS : MeasurableSet S) (hSz : S ⊆ Metric.closedBall z η)
    (F : Finset ℚ≥0) (hF : ∀ q ∈ F, q ≤ δ) :
    P.real {w | Z 0 w ∈ S ∧ ∃ q ∈ F, ε ≤ dist (Z (q : ℝ≥0) w) z} ≤
      C * ((δ : ℝ≥0) : ℝ) * P.real (Z 0 ⁻¹' S) := by
  classical
  have hZm := hZ.1
  have hle := Fil_le hZm
  set hit : ℚ≥0 → Ω → Prop := fun q w => ε ≤ dist (Z (q : ℝ≥0) w) z with hhit
  set sw : Ω → Finset ℚ≥0 := fun w => insert δ (F.filter (fun q => hit q w)) with hsw
  set ρ : Ω → ℚ≥0 := fun w => (sw w).min' (Finset.insert_nonempty _ _) with hρ
  have hρδ : ∀ w, ρ w ≤ δ := fun w => Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hρeq : ∀ w v, ρ w = v ↔ (v = δ ∨ (v ∈ F ∧ hit v w)) ∧ v ≤ δ ∧
      ∀ q ∈ F, hit q w → v ≤ q := by
    intro w v
    have hmem : ∀ q, q ∈ sw w ↔ q = δ ∨ (q ∈ F ∧ hit q w) := fun q => by
      simp [hsw, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro rfl
      refine ⟨(hmem _).1 (Finset.min'_mem _ _), hρδ w, fun q hq hqh => ?_⟩
      exact Finset.min'_le _ _ ((hmem q).2 (Or.inr ⟨hq, hqh⟩))
    · rintro ⟨h1, h2, h3⟩
      refine le_antisymm (Finset.min'_le _ _ ((hmem v).2 h1)) (Finset.le_min' _ _ _ fun q hq => ?_)
      rcases (hmem q).1 hq with rfl | ⟨hq1, hq2⟩
      · exact h2
      · exact h3 q hq1 hq2
  have hhitm : ∀ q v : ℚ≥0, q ≤ v → MeasurableSet[Fil Z v] {w | hit q w} := by
    intro q v hqv
    exact measurableSet_Fil Z (by exact_mod_cast hqv)
      (measurableSet_le measurable_const (measurable_id.dist measurable_const))
  have hlev : ∀ v : ℚ≥0, MeasurableSet[Fil Z v] {w | ρ w = v} := by
    intro v
    have e : {w | ρ w = v} = ({w | v = δ} ∪ ({w | v ∈ F} ∩ {w | hit v w})) ∩ {w | v ≤ δ} ∩
        ⋂ q ∈ (F : Set ℚ≥0), {w | hit q w → v ≤ q} := by
      ext w
      simp only [mem_setOf_eq, hρeq, mem_inter_iff, mem_union, mem_iInter, Finset.mem_coe, and_assoc]
    rw [e]
    refine ((MeasurableSet.const _).union ((MeasurableSet.const _).inter (hhitm v v le_rfl))).inter
      (MeasurableSet.const _) |>.inter (MeasurableSet.biInter F.countable_toSet fun q _ => ?_)
    by_cases hvq : v ≤ q
    · have : {w | hit q w → v ≤ q} = univ := by ext w; simp [hvq]
      rw [this]; exact MeasurableSet.univ
    · have : {w | hit q w → v ≤ q} = {w | hit q w}ᶜ := by ext w; simp [hvq]
      rw [this]; exact (hhitm q v (le_of_not_ge hvq)).compl
  have hρm : Measurable ρ := measurable_to_countable' fun v => hle (v : ℝ≥0) _ (hlev v)
  have hρr : Measurable (fun w => ((ρ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hρm
  set G : Ω → ℝ := fun w => (Z 0 ⁻¹' S).indicator (fun _ => (1 : ℝ)) w with hG
  have hS' : MeasurableSet[Fil Z 0] (Z 0 ⁻¹' S) := measurableSet_Fil Z le_rfl hS
  have hGF : StronglyMeasurable[Fil Z 0] G :=
    (measurable_const.indicator hS').stronglyMeasurable
  have hGm : Measurable G := measurable_const.indicator (hle 0 _ hS')
  have hGb : ∀ w, |G w| ≤ 1 := fun w => by
    by_cases h : w ∈ Z 0 ⁻¹' S <;> simp [hG, h]
  have hos := optional_stopping hα hβ hgb hZ hf hfc (s := 0) (t := δ) zero_le hGF hGb ρ hlev
  obtain ⟨C', hC'0, hC'⟩ := mpInc_bound (Ω := Ω) hgb hf hfc (δ : ℝ≥0)
  have hmpm := measurable_mpInc_var hgb hα hβ hZm hf hfc
    (measurable_const.min hρr : Measurable (fun w => min (0 : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)))
    (measurable_const.min hρr : Measurable (fun w => min ((δ : ℚ≥0) : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)))
  have hρδ' : ∀ w, ((ρ w : ℚ≥0) : ℝ≥0) ≤ ((δ : ℚ≥0) : ℝ≥0) := fun w => by exact_mod_cast hρδ w
  have i1 : Integrable (fun w => G w * mpInc α β f Z (min 0 ((ρ w : ℚ≥0) : ℝ≥0))
      (min ((δ : ℚ≥0) : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)) w) P := by
    refine integrable_of_bound (hGm.mul hmpm).aestronglyMeasurable (C := 1 * C') fun w => ?_
    rw [abs_mul]
    exact mul_le_mul (hGb w) (hC' Z _ _ (min_le_min_right _ zero_le) (min_le_left _ _) w)
      (abs_nonneg _) zero_le_one
  have i2 : Integrable G P := integrable_of_bound hGm.aestronglyMeasurable hGb
  set Ev := {w | Z 0 w ∈ S ∧ ∃ q ∈ F, hit q w} with hEv
  have hEvm : MeasurableSet Ev := by
    have : Ev = Z 0 ⁻¹' S ∩ ⋃ q ∈ (F : Set ℚ≥0), {w | hit q w} := by
      ext w; simp [hEv]
    rw [this]
    exact (hle 0 _ hS').inter (MeasurableSet.biUnion F.countable_toSet fun q _ =>
      hle (q : ℝ≥0) _ (hhitm q q le_rfl))
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hGf 0 0)
  have hpt : ∀ w, Ev.indicator (fun _ => (1 : ℝ)) w ≤
      -(G w * mpInc α β f Z (min 0 ((ρ w : ℚ≥0) : ℝ≥0))
        (min ((δ : ℚ≥0) : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)) w) + C * ((δ : ℝ≥0) : ℝ) * G w := by
    intro w
    rw [min_eq_left zero_le, min_eq_right (hρδ' w)]
    have hPI := abs_PI_le (Gf α β f) Z (T := ((ρ w : ℚ≥0) : ℝ≥0)) (M := C)
      (fun u _ x => hGf u x) zero_le le_rfl w
    have hPI' : |PI (Gf α β f) Z 0 ((ρ w : ℚ≥0) : ℝ≥0) w| ≤ C * ((δ : ℝ≥0) : ℝ) := by
      refine hPI.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have : (((ρ w : ℚ≥0) : ℝ≥0) : ℝ) ≤ ((δ : ℝ≥0) : ℝ) := by exact_mod_cast hρδ w
      simpa using this
    by_cases hw : Z 0 w ∈ S
    · have hG1 : G w = 1 := by simp [hG, hw]
      have hf1' : f (Z 0 w) = 1 := hf1 _ (Metric.mem_closedBall.1 (hSz hw))
      rw [hG1]
      unfold mpInc
      rw [hf1']
      have hfr := hf01 (Z ((ρ w : ℚ≥0) : ℝ≥0) w)
      have habs := neg_abs_le (PI (Gf α β f) Z 0 ((ρ w : ℚ≥0) : ℝ≥0) w)
      by_cases he : w ∈ Ev
      · rw [Set.indicator_of_mem he]
        obtain ⟨-, q, hq, hqh⟩ := he
        have hhr : hit (ρ w) w := by
          have hmem : ρ w ∈ sw w := Finset.min'_mem _ _
          simp only [hsw, Finset.mem_insert, Finset.mem_filter] at hmem
          rcases hmem with h | ⟨-, h⟩
          · have h1 : ρ w ≤ q := (hρeq w (ρ w)).1 rfl |>.2.2 q hq hqh
            have h2 : q ≤ δ := hF q hq
            have : ρ w = q := le_antisymm h1 (h ▸ h2)
            rw [this]; exact hqh
          · exact h
        have hf0' : f (Z ((ρ w : ℚ≥0) : ℝ≥0) w) = 0 := hf0 _ hhr
        rw [hf0']
        linarith
      · rw [Set.indicator_of_notMem he]
        linarith
    · have hG0 : G w = 0 := by simp [hG, hw]
      have : w ∉ Ev := fun h => hw h.1
      rw [Set.indicator_of_notMem this, hG0]
      simp
  have hint : ∫ w, Ev.indicator (fun _ => (1 : ℝ)) w ∂P ≤
      ∫ w, (-(G w * mpInc α β f Z (min 0 ((ρ w : ℚ≥0) : ℝ≥0))
        (min ((δ : ℚ≥0) : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)) w) + C * ((δ : ℝ≥0) : ℝ) * G w) ∂P :=
    integral_mono ((integrable_indicator_iff hEvm).2 (integrable_const _).integrableOn)
      ((i1.neg).add (i2.const_mul _)) hpt
  have hL : ∫ w, Ev.indicator (fun _ => (1 : ℝ)) w ∂P = P.real Ev := by
    rw [integral_indicator_const _ hEvm, smul_eq_mul, mul_one]
  have hGint : ∫ w, G w ∂P = P.real (Z 0 ⁻¹' S) := by
    simp only [hG]
    rw [integral_indicator_const _ (hle 0 _ hS'), smul_eq_mul, mul_one]
  have hR : ∫ w, (-(G w * mpInc α β f Z (min 0 ((ρ w : ℚ≥0) : ℝ≥0))
        (min ((δ : ℚ≥0) : ℝ≥0) ((ρ w : ℚ≥0) : ℝ≥0)) w) + C * ((δ : ℝ≥0) : ℝ) * G w) ∂P =
      C * ((δ : ℝ≥0) : ℝ) * P.real (Z 0 ⁻¹' S) := by
    have := integral_add i1.neg (i2.const_mul (C * ((δ : ℝ≥0) : ℝ)))
    simp only [Pi.neg_apply] at this
    rw [this, integral_neg, hos, integral_const_mul, hGint, neg_zero, zero_add]
  rw [hL, hR] at hint
  exact hint
lemma displacement_bound (M ε η : ℝ) (hη : 0 < η) (hηε : η < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (β : ℝ≥0 × (E d) → (E d)),
      Measurable α → Measurable β → (∀ z, ‖α z‖ ≤ M ∧ ‖β z‖ ≤ M) →
      ∀ (ν : Measure (E d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → E d),
        SolvesTimeInhomogeneousDiffusion α β ν P Z →
      ∀ (z : E d) (δ : ℚ≥0) (S : Set (E d)), MeasurableSet S → S ⊆ Metric.closedBall z η →
        P {w | Z 0 w ∈ S ∧ ∃ q : ℚ≥0, q ≤ δ ∧ ε ≤ dist (Z (q : ℝ≥0) w) z} ≤
          ENNReal.ofReal (C * ((δ : ℝ≥0) : ℝ)) * P {w | Z 0 w ∈ S} := by
  classical
  let g : ContDiffBump (0 : E d) := ⟨η, ε, hη, hηε⟩
  obtain ⟨B1, B2, hB1, hB2, hbd⟩ := disp_gen_bound g
  set C := (1 / 2) * ((d : ℝ) * ((d : ℝ) * (max M 0 * B2))) + B1 * max M 0 with hC
  refine ⟨C, by positivity, ?_⟩
  intro α β hα hβ hM ν Ω _ P _ Z hZ z δ S hS hSz
  set f : (E d) → ℝ := fun y => g (y - z) with hfdef
  have hf : ContDiff ℝ ∞ f := g.contDiff.comp (contDiff_id.sub contDiff_const)
  have hfc : HasCompactSupport f :=
    g.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z)
  have hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := fun y => ⟨g.nonneg, g.le_one⟩
  have hf1 : ∀ y, dist y z ≤ η → f y = 1 := fun y hy =>
    g.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hy)
  have hf0 : ∀ y, ε ≤ dist y z → f y = 0 := fun y hy =>
    g.zero_of_le_dist (by rw [dist_zero_right, ← dist_eq_norm]; exact hy)
  have hgb : GB α β := GB_of_local fun C _ => ⟨M, fun z _ => hM z⟩
  have hGf : ∀ u x, |Gf α β f (u, x)| ≤ C := by
    intro u x
    have h := hbd (fun y => α (u, y)) (fun y => β (u, y)) z x
    refine h.trans ?_
    have ha : ‖α (u, x)‖ ≤ max M 0 := (hM _).1.trans (le_max_left _ _)
    have hb : ‖β (u, x)‖ ≤ max M 0 := (hM _).2.trans (le_max_left _ _)
    simp only [hC]
    gcongr
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set F : ℕ → Finset ℚ≥0 := fun n => ((Finset.range n).image e).filter (fun q => q ≤ δ) with hF
  set A : ℕ → Set Ω := fun n => {w | Z 0 w ∈ S ∧ ∃ q ∈ F n, ε ≤ dist (Z (q : ℝ≥0) w) z}
  have hAmono : Monotone A := by
    intro n n' hnn w ⟨h1, q, hq, h2⟩
    refine ⟨h1, q, ?_, h2⟩
    simp only [hF, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hq ⊢
    obtain ⟨⟨i, hi, rfl⟩, hδ⟩ := hq
    exact ⟨⟨i, lt_of_lt_of_le hi hnn, rfl⟩, hδ⟩
  have hAeq : {w | Z 0 w ∈ S ∧ ∃ q : ℚ≥0, q ≤ δ ∧ ε ≤ dist (Z (q : ℝ≥0) w) z} = ⋃ n, A n := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, A, hF, Finset.mem_filter, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨h1, q, hq, h2⟩
      obtain ⟨i, rfl⟩ := he q
      exact ⟨i + 1, h1, e i, ⟨⟨i, by omega, rfl⟩, hq⟩, h2⟩
    · rintro ⟨n, h1, q, ⟨_, hq⟩, h2⟩
      exact ⟨h1, q, hq, h2⟩
  have hZ0m : Measurable (Z 0) := measurable_eval' hZ.1 0
  have hbound : ∀ n, P (A n) ≤ ENNReal.ofReal (C * ((δ : ℝ≥0) : ℝ)) * P {w | Z 0 w ∈ S} := by
    intro n
    have h := disp_finite hα hβ hgb hZ hf hfc hGf hf01 hf1 hf0 δ hS hSz (F n)
      (fun q hq => (Finset.mem_filter.1 hq).2)
    have hC0 : 0 ≤ C * ((δ : ℝ≥0) : ℝ) := by positivity
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n)), ← measureReal_def]
    have e2 : P {w | Z 0 w ∈ S} = ENNReal.ofReal (P.real (Z 0 ⁻¹' S)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
    rw [e2, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal h
  rw [hAeq, hAmono.measure_iUnion]
  exact iSup_le hbound
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def DispZ (δ : ℚ≥0) (ε : ℝ) (z : E d) : Set (ℚ≥0 → E d) :=
  {ζ | ∃ q : ℚ≥0, q ≤ δ ∧ ε ≤ dist (ζ q) z}
lemma measurableSet_DispZ (δ : ℚ≥0) (ε : ℝ) (z : E d) : MeasurableSet (DispZ δ ε z) := by
  have : DispZ δ ε z = ⋃ q : ℚ≥0, ({_ζ | q ≤ δ} ∩ {ζ : ℚ≥0 → E d | ε ≤ dist (ζ q) z}) := by
    ext ζ; simp [DispZ]
  rw [this]
  refine MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_
  exact measurableSet_le measurable_const ((measurable_pi_apply q).dist measurable_const)
lemma kern_disp (M ε η : ℝ) (hη : 0 < η) (hηε : η < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (β : ℝ≥0 × (E d) → (E d)),
      Measurable α → Measurable β → (∀ z, ‖α z‖ ≤ M ∧ ‖β z‖ ≤ M) →
      ∀ (ν : Measure (E d)) [IsProbabilityMeasure ν] (κ : Kernel (E d) (ℚ≥0 → E d))
        [IsMarkovKernel κ] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → E d),
        SolvesTimeInhomogeneousDiffusion α β ν P Z →
        ν ⊗ₘ κ = P.map (fun w => (Z 0 w, RP Z w)) →
      ∀ δ : ℚ≥0, C * ((δ : ℝ≥0) : ℝ) ≤ 1 / 2 →
        ∀ᵐ x ∂ν, κ x {ζ | ∃ q : ℚ≥0, q ≤ δ ∧ ε + η ≤ dist (ζ q) x} ≤ 1 / 2 := by
  obtain ⟨C, hC, hDL⟩ := displacement_bound (d := d) M ε η hη hηε
  refine ⟨C, hC, ?_⟩
  intro α β hα hβ hM ν _ κ _ Ω _ P _ Z hZ hjoint δ hCδ
  have hZm := measurable_RP hZ.1
  have hZ0 : Measurable (Z 0) := measurable_eval' hZ.1 0
  have hCδ' : ENNReal.ofReal (C * ((δ : ℝ≥0) : ℝ)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal hCδ
  have hz : ∀ z : E d, ∀ᵐ x ∂ν, x ∈ Metric.closedBall z η → κ x (DispZ δ ε z) ≤ 1 / 2 := by
    intro z
    set Bz := Metric.closedBall z η
    have hBm : MeasurableSet Bz := Metric.isClosed_closedBall.measurableSet
    have hf : Measurable (Bz.indicator (fun x => κ x (DispZ δ ε z))) :=
      (κ.measurable_coe (measurableSet_DispZ δ ε z)).indicator hBm
    have hle : Bz.indicator (fun x => κ x (DispZ δ ε z)) ≤ᵐ[ν] fun _ => 1 / 2 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf fun s hs _ => ?_
      rw [lintegral_indicator hBm, Measure.restrict_restrict hBm, setLIntegral_const]
      have hsB : MeasurableSet (Bz ∩ s) := hBm.inter hs
      have h1 : ∫⁻ x in Bz ∩ s, κ x (DispZ δ ε z) ∂ν
          = P {w | Z 0 w ∈ Bz ∩ s ∧ ∃ q : ℚ≥0, q ≤ δ ∧ ε ≤ dist (Z (q : ℝ≥0) w) z} := by
        rw [← Measure.compProd_apply_prod hsB (measurableSet_DispZ δ ε z), hjoint,
          Measure.map_apply (hZ0.prodMk hZm) (hsB.prod (measurableSet_DispZ δ ε z))]
        rfl
      have h2 : P {w | Z 0 w ∈ Bz ∩ s} = ν (Bz ∩ s) := by
        rw [← hZ.2.1, Measure.map_apply hZ0 hsB]; rfl
      rw [h1]
      calc P {w | Z 0 w ∈ Bz ∩ s ∧ ∃ q : ℚ≥0, q ≤ δ ∧ ε ≤ dist (Z (q : ℝ≥0) w) z}
          ≤ ENNReal.ofReal (C * ((δ : ℝ≥0) : ℝ)) * P {w | Z 0 w ∈ Bz ∩ s} :=
            hDL α β hα hβ hM ν P Z hZ z δ (Bz ∩ s) hsB inter_subset_left
        _ ≤ 1 / 2 * ν (Bz ∩ s) := by rw [h2]; gcongr
        _ ≤ 1 / 2 * ν s := by gcongr; exact inter_subset_right
    filter_upwards [hle] with x hx hxB
    have := hx
    simp only [Set.indicator_of_mem hxB] at this
    exact this
  obtain ⟨Dn, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (E d)
  have hall : ∀ᵐ x ∂ν, ∀ z ∈ Dn, x ∈ Metric.closedBall z η → κ x (DispZ δ ε z) ≤ 1 / 2 :=
    (ae_ball_iff hDc).2 fun z _ => hz z
  filter_upwards [hall] with x hx
  obtain ⟨z, hzD, hxz⟩ := hDd.exists_dist_lt x hη
  refine le_trans (measure_mono fun ζ hζ => ?_) (hx z hzD (Metric.mem_closedBall.2 hxz.le))
  obtain ⟨q, hq, hd⟩ := hζ
  refine ⟨q, hq, ?_⟩
  have := dist_triangle (ζ q) z x
  rw [dist_comm z x] at this
  linarith
lemma exists_pos_lb (f : ℕ → ℕ → ℝ) (hf : ∀ N k, 0 < f N k) (n m : ℕ) :
    ∃ r, 0 < r ∧ ∀ N ≤ n, ∀ k ≤ m, r ≤ f N k := by
  set s := Finset.range (n + 1) ×ˢ Finset.range (m + 1)
  have hs : s.Nonempty := ⟨(0, 0), by simp [s]⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => f p.1 p.2) hs
  refine ⟨f p.1 p.2, hf _ _, fun N hN k hk => hmin (N, k) ?_⟩
  simp only [s, Finset.mem_product, Finset.mem_range]
  omega
lemma exists_ub (f : ℕ → ℕ → ℝ) (n m : ℕ) :
    ∃ M, ∀ N ≤ n, ∀ k ≤ m, f N k ≤ M := by
  set s := Finset.range (n + 1) ×ˢ Finset.range (m + 1)
  refine ⟨∑ p ∈ s, max (f p.1 p.2) 0, fun N hN k hk => ?_⟩
  have hmem : (N, k) ∈ s := by
    simp only [s, Finset.mem_product, Finset.mem_range]; omega
  calc f N k ≤ max (f (N, k).1 (N, k).2) 0 := le_max_left _ _
    _ ≤ ∑ p ∈ s, max (f p.1 p.2) 0 :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ => max (f p.1 p.2) 0)
          (fun _ _ => le_max_right _ _) hmem
lemma exists_small_delta (C : ℝ) :
    ∃ δ : ℚ≥0, 0 < δ ∧ δ < 1 ∧ C * ((δ : ℝ≥0) : ℝ) ≤ 1 / 2 := by
  set n := ⌈C⌉₊
  refine ⟨1 / (2 * ((n : ℚ≥0) + 1)), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    have : (0 : ℚ≥0) ≤ n := by positivity
    calc (1 : ℚ≥0) < 2 * (0 + 1) := by norm_num
      _ ≤ 2 * ((n : ℚ≥0) + 1) := by gcongr
  · have hn : C ≤ n := Nat.le_ceil C
    have e : (((1 / (2 * ((n : ℚ≥0) + 1)) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / (2 * ((n : ℝ) + 1)) := by
      push_cast; rfl
    rw [e, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
lemma Nv_le_of_lt {v : ℚ≥0} {T : ℕ} (hv : (v : ℝ≥0) < T) : Nv v ≤ T + 1 := by
  unfold Nv
  have : v ≤ (T : ℚ≥0) := by
    have h : (v : ℝ≥0) ≤ ((T : ℚ≥0) : ℝ≥0) := by simpa using hv.le
    exact_mod_cast h
  have := Nat.ceil_le.2 this
  omega
lemma measurableSet_sp_eq : MeasurableSet {p : (E d) × (ℚ≥0 → E d) | sp p = p.2} := by
  have : {p : (E d) × (ℚ≥0 → E d) | sp p = p.2} = ⋂ q : ℚ≥0, {p | sp p q = p.2 q} := by
    ext p; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun q => measurableSet_eq_fun
    ((measurable_pi_apply q).comp measurable_sp) ((measurable_pi_apply q).comp measurable_snd)
section step
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ)
theorem step_small
    (hA : ∀ N k, Measurable (A N k)) (hB : ∀ N k, Measurable (B N k))
    (hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖A N k z‖ ≤ M ∧ ‖B N k z‖ ≤ M)
    (hrad : ∀ N k, 0 < rad N k)
    (hcov : ∀ N (x : E d), ∃ k, dist x (cen N k) < rad N k / 8)
    (hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A N k (s + z.1, z.2))
              (fun z => B N k (s + z.1, z.2)) ν P X)
    (T : ℕ) (R : ℝ) :
    ∃ δ : ℚ≥0, 0 < δ ∧ ∀ (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0),
      Measurable (fun z : ℝ≥0 × Om => X z.1 z.2) → Measurable τ →
      ∀ᵐ w ∂Pinf, ((τ w : ℚ≥0) : ℝ≥0) < T → ‖X (τ w) w‖ ≤ R →
        volume {u : I | τn A B cen rad X τ (w, u) < τ w + δ} ≤ 1 / 2 := by
  have hfin : ∀ N, ∃ mN : ℕ, ∀ x : E d, ‖x‖ ≤ R → ∃ k ≤ mN, dist x (cen N k) < rad N k / 8 := by
    intro N
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : E d) R).elim_finite_subcover
      (fun k => Metric.ball (cen N k) (rad N k / 8)) (fun _ => Metric.isOpen_ball)
      (fun x _ => by obtain ⟨k, hk⟩ := hcov N x; exact mem_iUnion.2 ⟨k, hk⟩)
    refine ⟨t.sup id, fun x hx => ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : E d) R := by simpa using hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht hx')
    exact ⟨k, Finset.le_sup (f := id) hk, hxk⟩
  choose mf hmf using hfin
  set KM := ∑ N ∈ Finset.range (T + 2), mf N
  have hKM : ∀ N ≤ T + 1, mf N ≤ KM := fun N hN =>
    Finset.single_le_sum (f := mf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨rmin, hrmin, hrminle⟩ := exists_pos_lb rad hrad (T + 1) KM
  choose Mf hMf using hbd
  obtain ⟨Mmax, hMmax⟩ := exists_ub Mf (T + 1) KM
  set ε := rmin / 8
  set η := rmin / 16
  obtain ⟨C, hC, hkd⟩ := kern_disp (d := d) Mmax ε η (by positivity) (by simp only [ε, η]; linarith)
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta C
  refine ⟨δ, hδ0, fun X τ hX hτ => ?_⟩
  have hlab := measurable_lab cen rad hX hτ
  have hY : ∀ v : ℚ≥0, Measurable (X v) := fun v => measurable_eval' hX v
  have hℓ : ∀ ℓ : ℚ≥0 × ℕ, ∀ᵐ w ∂Pinf, lab cen rad X τ w = ℓ →
      ((ℓ.1 : ℝ≥0) < T → ‖X ℓ.1 w‖ ≤ R → ℓ.2 = Jx cen rad (Nv ℓ.1) (X ℓ.1 w) →
        volume {u : I | ruleL A B cen rad X τ ℓ
          (sp (X ℓ.1 w, rep A B cen rad ℓ.1 ℓ.2 (rl cen rad X τ ℓ) (X ℓ.1 w) u)) < δ} ≤ 1 / 2) := by
    rintro ⟨v, k⟩
    by_cases h0 : Pinf {w | lab cen rad X τ w = (v, k)} = 0
    · rw [ae_iff]
      refine measure_mono_null (fun w hw => ?_) h0
      simp only [Set.mem_setOf_eq, _root_.not_imp] at hw
      exact hw.1
    refine ae_of_ae_rlawG Pinf (hY v) hlab (p := fun x => ((v : ℝ≥0) < T → ‖x‖ ≤ R →
        k = Jx cen rad (Nv v) x → volume {u : I | ruleL A B cen rad X τ (v, k)
          (sp (x, rep A B cen rad v k (rl cen rad X τ (v, k)) x u)) < δ} ≤ 1 / 2)) ?_
    by_cases hgood : (v : ℝ≥0) < T ∧ ∃ x0 : E d, ‖x0‖ ≤ R ∧ k = Jx cen rad (Nv v) x0
    swap
    · exact ae_of_all _ fun x hv hxR hk => absurd ⟨hv, x, hxR, hk⟩ hgood
    obtain ⟨hv, x0, hx0, hk0⟩ := hgood
    set N := Nv v with hN
    have hNT : N ≤ T + 1 := Nv_le_of_lt hv
    have hkKM : k ≤ KM := by
      obtain ⟨k', hk', hd⟩ := hmf N x0 hx0
      rw [hk0]
      exact (Jx_le hd).trans (hk'.trans (hKM N hNT))
    have hrk : rmin ≤ rad N k := hrminle N hNT k hkKM
    set ν := rl cen rad X τ (v, k) with hνdef
    haveI : IsProbabilityMeasure ν := rlawG_prob Pinf (hY v) hlab (v, k)
    have hν : ∀ᵐ x ∂ν, dist x (cen N k) < rad N k / 8 := by
      refine rlawG_ae_of_forall Pinf (hY v) hlab (S := Metric.ball (cen N k) (rad N k / 8))
        Metric.isOpen_ball.measurableSet h0 fun w hw => ?_
      simp only [lab, Prod.mk.injEq] at hw
      obtain ⟨hw1, hw2⟩ := hw
      rw [hw1] at hw2
      have := Jx_spec (hcov (Nv v) (X v w))
      rw [hw2] at this
      exact this
    have hc := cond_choose A B cen rad (exists_cond A B cen rad v k (hrad _ _)
      (fun ν' hν' => hex N k v ν' hν') ν hν)
    obtain ⟨_, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩ := hc.1
    let _ := m'
    have hαm : Measurable (fun z : ℝ≥0 × (E d) => A N k ((v : ℝ≥0) + z.1, z.2)) :=
      (hA N k).comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
    have hβm : Measurable (fun z : ℝ≥0 × (E d) => B N k ((v : ℝ≥0) + z.1, z.2)) :=
      (hB N k).comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
    have hMb : ∀ z : ℝ≥0 × (E d), ‖A N k ((v : ℝ≥0) + z.1, z.2)‖ ≤ Mmax ∧
        ‖B N k ((v : ℝ≥0) + z.1, z.2)‖ ≤ Mmax := fun z =>
      ⟨(hMf N k _).1.trans (hMmax N hNT k hkKM), (hMf N k _).2.trans (hMmax N hNT k hkKM)⟩
    have hk1 := hkd _ _ hαm hβm hMb ν (kern A B cen rad v k ν) P' Z hZ hjoint δ hCδ
    have hsp : ∀ᵐ x ∂ν, ∀ᵐ ζ ∂(kern A B cen rad v k ν x), sp (x, ζ) = ζ := by
      have h : ∀ᵐ p ∂(ν ⊗ₘ kern A B cen rad v k ν), sp p = p.2 := by
        rw [hjoint, ae_map_iff ((measurable_eval' hZ.1 0).prodMk
          (measurable_RP hZ.1)).aemeasurable measurableSet_sp_eq]
        exact ae_of_all _ fun w => sp_of_continuous (hZc w)
      exact Measure.ae_ae_of_ae_compProd h
    filter_upwards [hk1, hsp, hν] with x hx1 hx2 hx3
    intro _ _ _
    have hrepm : Measurable (rep A B cen rad v k ν x) :=
      (measurable_rep A B cen rad v k ν).comp (measurable_const.prodMk measurable_id)
    calc volume {u : I | ruleL A B cen rad X τ (v, k) (sp (x, rep A B cen rad v k ν x u)) < δ}
        = volume (rep A B cen rad v k ν x ⁻¹'
            {ζ | ruleL A B cen rad X τ (v, k) (sp (x, ζ)) < δ}) := rfl
      _ ≤ (volume.map (rep A B cen rad v k ν x))
            {ζ | ruleL A B cen rad X τ (v, k) (sp (x, ζ)) < δ} :=
          Measure.le_map_apply hrepm.aemeasurable _
      _ = kern A B cen rad v k ν x {ζ | ruleL A B cen rad X τ (v, k) (sp (x, ζ)) < δ} := by
          rw [map_rep]
      _ ≤ kern A B cen rad v k ν x {ζ | ∃ q : ℚ≥0, q ≤ δ ∧ ε + η ≤ dist (ζ q) x} := by
          refine measure_mono_ae ?_
          filter_upwards [hx2] with ζ hζ hE
          have hE' : rule (cen N k) (rad N k) 1 (mm A B cen rad v k ν) (sp (x, ζ)) < δ := hE
          obtain ⟨q', hq', hd⟩ := rule_displace (cen N k) 1 (mm A B cen rad v k ν)
            (hrad N k).le (hE'.trans hδ1)
          rw [hζ] at hq' hd hE'
          refine ⟨q', (hq'.trans_lt hE').le, ?_⟩
          have ht := dist_triangle (ζ q') x (cen N k)
          simp only [ε, η]
          linarith
      _ ≤ 1 / 2 := hx1
  have hall := ae_all_iff.2 hℓ
  filter_upwards [hall] with w hw hv hR
  have h := hw (lab cen rad X τ w) rfl hv hR rfl
  have e : {u : I | τn A B cen rad X τ (w, u) < τ w + δ} =
      {u : I | ruleL A B cen rad X τ (lab cen rad X τ w)
        (sp (X (lab cen rad X τ w).1 w, rep A B cen rad (lab cen rad X τ w).1
          (lab cen rad X τ w).2 (rl cen rad X τ (lab cen rad X τ w))
          (X (lab cen rad X τ w).1 w) u)) < δ} := by
    ext u
    exact add_lt_add_iff_left (τ w)
  rw [e]
  exact h
end step
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section geom
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
def Aset (T : ℕ) (R : ℝ) (δ : ℚ≥0) (i : ℕ) : Set Om :=
  {w | ((τs A B cen rad ξ0 i w : ℚ≥0) : ℝ≥0) < T ∧ ‖Xs A B cen rad ξ0 i (τs A B cen rad ξ0 i w) w‖ ≤ R ∧
    τs A B cen rad ξ0 (i + 1) w < τs A B cen rad ξ0 i w + δ}
def Bset (T : ℕ) (R : ℝ) (δ : ℚ≥0) (j0 n : ℕ) : Set Om :=
  {w | ∀ i < n, w ∈ Aset A B cen rad ξ0 T R δ (j0 + i)}
variable (hξ : Measurable ξ0) (hrad : ∀ N k, 0 < rad N k)
include hξ hrad
lemma measurable_Xτs (i : ℕ) :
    Measurable (fun w => Xs A B cen rad ξ0 i (τs A B cen rad ξ0 i w) w) :=
  measurable_Xtau (sInv_stage A B cen rad ξ0 hξ hrad i).2.2.1 (sInv_stage A B cen rad ξ0 hξ hrad i).2.2.2.1
lemma measurableSet_Aset (T : ℕ) (R : ℝ) (δ : ℚ≥0) (i : ℕ) :
    MeasurableSet (Aset A B cen rad ξ0 T R δ i) := by
  have hτ := (sInv_stage A B cen rad ξ0 hξ hrad i).2.2.2.1
  have hτ' := (sInv_stage A B cen rad ξ0 hξ hrad (i + 1)).2.2.2.1
  have h1 : MeasurableSet {w | ((τs A B cen rad ξ0 i w : ℚ≥0) : ℝ≥0) < T} :=
    measurableSet_lt (measurable_cast_nnrat.comp hτ) measurable_const
  have h2 : MeasurableSet {w | ‖Xs A B cen rad ξ0 i (τs A B cen rad ξ0 i w) w‖ ≤ R} :=
    measurableSet_le (measurable_Xτs A B cen rad ξ0 hξ hrad i).norm measurable_const
  have h3 : MeasurableSet {w | τs A B cen rad ξ0 (i + 1) w < τs A B cen rad ξ0 i w + δ} := by
    have : {w | τs A B cen rad ξ0 (i + 1) w < τs A B cen rad ξ0 i w + δ} =
        (fun w => (τs A B cen rad ξ0 i w, τs A B cen rad ξ0 (i + 1) w)) ⁻¹'
          {p : ℚ≥0 × ℚ≥0 | p.2 < p.1 + δ} := rfl
    rw [this]
    exact (hτ.prodMk hτ') (Set.to_countable _).measurableSet
  exact h1.inter (h2.inter h3)
lemma measurableSet_Bset (T : ℕ) (R : ℝ) (δ : ℚ≥0) (j0 n : ℕ) :
    MeasurableSet (Bset A B cen rad ξ0 T R δ j0 n) := by
  have : Bset A B cen rad ξ0 T R δ j0 n = ⋂ i ∈ {i | i < n}, Aset A B cen rad ξ0 T R δ (j0 + i) := by
    ext w; simp [Bset]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    measurableSet_Aset A B cen rad ξ0 hξ hrad T R δ _
lemma Aset_trunc (T : ℕ) (R : ℝ) (δ : ℚ≥0) {i j : ℕ} (hij : i + 1 ≤ j) (w : Om) :
    trunc j w ∈ Aset A B cen rad ξ0 T R δ i ↔ w ∈ Aset A B cen rad ξ0 T R δ i := by
  have hi := sInv_stage A B cen rad ξ0 hξ hrad i
  have hi' := sInv_stage A B cen rad ξ0 hξ hrad (i + 1)
  have h1 : τs A B cen rad ξ0 i (trunc j w) = τs A B cen rad ξ0 i w := (hi.2.1.mono (by omega)) w
  have h2 : ∀ t, Xs A B cen rad ξ0 i t (trunc j w) = Xs A B cen rad ξ0 i t w :=
    fun t => (hi.1 t).mono (by omega) w
  have h3 : τs A B cen rad ξ0 (i + 1) (trunc j w) = τs A B cen rad ξ0 (i + 1) w :=
    (hi'.2.1.mono hij) w
  simp only [Aset, mem_setOf_eq, h1, h2, h3]
lemma Bset_trunc (T : ℕ) (R : ℝ) (δ : ℚ≥0) (j0 n : ℕ) (w : Om) :
    trunc (j0 + n) w ∈ Bset A B cen rad ξ0 T R δ j0 n ↔ w ∈ Bset A B cen rad ξ0 T R δ j0 n := by
  simp only [Bset, mem_setOf_eq]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  exact Aset_trunc A B cen rad ξ0 hξ hrad T R δ (by omega) w
lemma Bset_le (hA : ∀ N k, Measurable (A N k)) (hB : ∀ N k, Measurable (B N k))
    (hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖A N k z‖ ≤ M ∧ ‖B N k z‖ ≤ M)
    (hcov : ∀ N (x : E d), ∃ k, dist x (cen N k) < rad N k / 8)
    (hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A N k (s + z.1, z.2))
              (fun z => B N k (s + z.1, z.2)) ν P X)
    (T : ℕ) (R : ℝ) :
    ∃ δ : ℚ≥0, 0 < δ ∧ ∀ j0 n, Pinf (Bset A B cen rad ξ0 T R δ j0 n) ≤ (1 / 2) ^ n := by
  obtain ⟨δ, hδ, hstep⟩ := step_small A B cen rad hA hB hbd hrad hcov hex T R
  refine ⟨δ, hδ, fun j0 n => ?_⟩
  induction n with
  | zero => simpa using prob_le_one
  | succ n ih =>
    set j := j0 + n
    have hinv := sInv_stage A B cen rad ξ0 hξ hrad j
    have hXm := hinv.2.2.1
    have hτm := hinv.2.2.2.1
    have hBm := measurableSet_Bset A B cen rad ξ0 hξ hrad T R δ j0 n
    set S : Set (Om × I) := {p | p.1 ∈ Bset A B cen rad ξ0 T R δ j0 n ∧
        ((τs A B cen rad ξ0 j p.1 : ℚ≥0) : ℝ≥0) < T ∧
        ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j p.1) p.1‖ ≤ R ∧
        τn A B cen rad (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) p <
          τs A B cen rad ξ0 j p.1 + δ} with hSdef
    have h4m : MeasurableSet {p : Om × I | τn A B cen rad (Xs A B cen rad ξ0 j)
        (τs A B cen rad ξ0 j) p < τs A B cen rad ξ0 j p.1 + δ} := by
      have hτn := measurable_τn A B cen rad hXm hτm hrad
      have : {p : Om × I | τn A B cen rad (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) p <
          τs A B cen rad ξ0 j p.1 + δ} = (fun p : Om × I => (τs A B cen rad ξ0 j p.1,
            τn A B cen rad (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) p)) ⁻¹'
              {q : ℚ≥0 × ℚ≥0 | q.2 < q.1 + δ} := rfl
      rw [this]
      exact ((hτm.comp measurable_fst).prodMk hτn) (Set.to_countable _).measurableSet
    have h1m : MeasurableSet {w | ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0) < T} :=
      measurableSet_lt (measurable_cast_nnrat.comp hτm) measurable_const
    have h2m : MeasurableSet {w | ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ R} :=
      measurableSet_le (measurable_Xτs A B cen rad ξ0 hξ hrad j).norm measurable_const
    have hSm : MeasurableSet S :=
      (measurable_fst hBm).inter ((measurable_fst h1m).inter ((measurable_fst h2m).inter h4m))
    have hF : Measurable (S.indicator (1 : Om × I → ℝ≥0∞)) := measurable_one.indicator hSm
    have hdep : ∀ w u, S.indicator (1 : Om × I → ℝ≥0∞) (trunc j w, u) =
        S.indicator 1 (w, u) := by
      intro w u
      have e : ((trunc j w, u) ∈ S) ↔ ((w, u) ∈ S) := by
        have h1 : τs A B cen rad ξ0 j (trunc j w) = τs A B cen rad ξ0 j w := hinv.2.1 w
        have h2 : ∀ t, Xs A B cen rad ξ0 j t (trunc j w) = Xs A B cen rad ξ0 j t w :=
          fun t => hinv.1 t w
        have h3 : τn A B cen rad (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) (trunc j w, u) =
            τn A B cen rad (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) (w, u) :=
          τn_trunc A B cen rad hinv.1 hinv.2.1 w u
        have h4 : trunc j w ∈ Bset A B cen rad ξ0 T R δ j0 n ↔ w ∈ Bset A B cen rad ξ0 T R δ j0 n :=
          Bset_trunc A B cen rad ξ0 hξ hrad T R δ j0 n w
        simp only [hSdef, mem_setOf_eq, h1, h2, h3, h4]
      by_cases h : (w, u) ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (e.2 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (e.1 h'))]
    have hset : Bset A B cen rad ξ0 T R δ j0 (n + 1) = (fun w => (w, w (j + 1))) ⁻¹' S := by
      ext w
      simp only [Bset, mem_preimage, hSdef, mem_setOf_eq]
      constructor
      · intro h
        have hn := h n (Nat.lt_succ_self n)
        exact ⟨fun i hi => h i (by omega), hn.1, hn.2.1, hn.2.2⟩
      · rintro ⟨h1, h2, h3, h4⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact ⟨h2, h3, h4⟩
    have hpre : MeasurableSet ((fun w : Om => (w, w (j + 1))) ⁻¹' S) :=
      (measurable_id.prodMk (measurable_pi_apply (j + 1))) hSm
    have hsec : ∀ᵐ w ∂Pinf, ∫⁻ u, S.indicator (1 : Om × I → ℝ≥0∞) (w, u) ∂volume ≤
        (Bset A B cen rad ξ0 T R δ j0 n).indicator (fun _ => (1 / 2 : ℝ≥0∞)) w := by
      filter_upwards [hstep (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) hXm hτm] with w hw
      have e1 : ∫⁻ u, S.indicator (1 : Om × I → ℝ≥0∞) (w, u) ∂volume =
          volume (Prod.mk w ⁻¹' S) := by
        rw [← lintegral_indicator_one (measurable_prodMk_left hSm)]
        rfl
      rw [e1]
      by_cases hb : w ∈ Bset A B cen rad ξ0 T R δ j0 n ∧
          ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0) < T ∧
          ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ R
      · rw [indicator_of_mem hb.1]
        refine le_trans (measure_mono fun u hu => ?_) (hw hb.2.1 hb.2.2)
        exact hu.2.2.2
      · have : Prod.mk w ⁻¹' S = ∅ := by
          ext u
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          intro hu
          exact hb ⟨hu.1, hu.2.1, hu.2.2.1⟩
        rw [this, measure_empty]
        exact bot_le
    calc Pinf (Bset A B cen rad ξ0 T R δ j0 (n + 1))
        = ∫⁻ w, S.indicator (1 : Om × I → ℝ≥0∞) (w, w (j + 1)) ∂Pinf := by
          rw [hset, ← lintegral_indicator_one hpre]
          rfl
      _ = ∫⁻ w, ∫⁻ u, S.indicator (1 : Om × I → ℝ≥0∞) (w, u) ∂volume ∂Pinf :=
          lintegral_next j hF hdep
      _ ≤ ∫⁻ w, (Bset A B cen rad ξ0 T R δ j0 n).indicator (fun _ => (1 / 2 : ℝ≥0∞)) w ∂Pinf :=
          lintegral_mono_ae hsec
      _ = 1 / 2 * Pinf (Bset A B cen rad ξ0 T R δ j0 n) := lintegral_indicator_const hBm _
      _ ≤ 1 / 2 * (1 / 2) ^ n := by gcongr
      _ = (1 / 2) ^ (n + 1) := by rw [pow_succ, mul_comm]
end geom
section ne
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
theorem tau_unbounded (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hA : ∀ N k, Measurable (A N k)) (hB : ∀ N k, Measurable (B N k))
    (hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖A N k z‖ ≤ M ∧ ‖B N k z‖ ≤ M)
    (hagr : ∀ (N k : ℕ) (t : ℝ≥0) (x : E d), t ≤ (N : ℝ≥0) → dist x (cen N k) < rad N k →
      A N k (t, x) = a (t, x) ∧ B N k (t, x) = b (t, x))
    (hrad : ∀ N k, 0 < rad N k)
    (hcov : ∀ N (x : E d), ∃ k, dist x (cen N k) < rad N k / 8)
    (hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A N k (s + z.1, z.2))
              (fun z => B N k (s + z.1, z.2)) ν P X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hξ : Measurable ξ0)
    (hμ : (volume : Measure I).map ξ0 = μ) :
    ∀ᵐ w ∂Pinf, ∀ T : ℕ, ∃ j, (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w := by
  have hgb : GB a b := GB_of_local hlocal
  have hall : ∀ j, SolvesUpTo a b μ Pinf (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j) :=
    upTo_stage A B cen rad ξ0 ha hb hgb hA hB hbd hagr hrad hcov hex μ hξ hμ
  rw [ae_all_iff]
  intro T
  rw [ae_iff]
  set G := {w : Om | ¬ ∃ j, (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w} with hG
  have hcore : ∀ R : ℝ, Pinf (G ∩ {w | ∀ j,
      ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ R}) = 0 := by
    intro R
    obtain ⟨δ, hδ, hBle⟩ := Bset_le A B cen rad ξ0 hξ hrad hA hB hbd hcov hex T R
    have htail : ∀ j0, Pinf {w | ∀ i, w ∈ Aset A B cen rad ξ0 T R δ (j0 + i)} = 0 := by
      intro j0
      refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) fun n => ?_) bot_le
      exact (measure_mono (show {w | ∀ i, w ∈ Aset A B cen rad ξ0 T R δ (j0 + i)} ⊆
        Bset A B cen rad ξ0 T R δ j0 n from fun w hw i _ => hw i)).trans (hBle j0 n)
    refine measure_mono_null ?_ (measure_iUnion_null htail)
    rintro w ⟨hwG, hwR⟩
    simp only [hG, mem_setOf_eq, not_exists, not_le] at hwG
    simp only [mem_iUnion, mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have hlong : ∀ j0, ∃ i, τs A B cen rad ξ0 j0 w + δ ≤ τs A B cen rad ξ0 (j0 + i + 1) w := by
      intro j0
      obtain ⟨i, hi⟩ := hcon j0
      refine ⟨i, ?_⟩
      have hin : ¬ (τs A B cen rad ξ0 (j0 + i + 1) w < τs A B cen rad ξ0 (j0 + i) w + δ) :=
        fun h => hi ⟨hwG _, hwR _, h⟩
      push_neg at hin
      exact (add_le_add (τs_mono A B cen rad ξ0 (Nat.le_add_right j0 i) w) le_rfl).trans hin
    have hgrow : ∀ n : ℕ, ∃ j, (n : ℚ≥0) * δ ≤ τs A B cen rad ξ0 j w := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨i, hi⟩ := hlong j
        refine ⟨j + i + 1, le_trans ?_ hi⟩
        push_cast
        rw [add_mul, one_mul]
        exact add_le_add hj le_rfl
    obtain ⟨j, hj⟩ := hgrow ⌈(T : ℚ≥0) / δ⌉₊
    have hT : (T : ℚ≥0) ≤ τs A B cen rad ξ0 j w := by
      refine le_trans ?_ hj
      rw [← div_le_iff₀ hδ]
      exact Nat.le_ceil _
    have h1 := hwG j
    have h2 : ((T : ℚ≥0) : ℝ≥0) ≤ ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0) := by exact_mod_cast hT
    have h3 : ((T : ℚ≥0) : ℝ≥0) = (T : ℝ≥0) := by norm_cast
    rw [h3] at h2
    exact absurd h1 (not_lt.2 h2)
  set c : ℝ → ℝ := fun ρ => Real.exp ((d + 2) * K * (T : ℝ≥0)) * (1 + (ρ + 1) ^ 2) with hc
  have hbound : ∀ m R : ℕ, Pinf G ≤ Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} +
      ENNReal.ofReal (c m / (1 + (R : ℝ) ^ 2)) := by
    intro m R
    have hsub : G ⊆ {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} ∪
        ({w | ‖ξ0 (w 0)‖ ≤ (m : ℝ) ∧ ∃ j, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ (T : ℝ≥0) ∧
          q ≤ τs A B cen rad ξ0 j w ∧ 1 + (R : ℝ) ^ 2 ≤ Vf (Xs A B cen rad ξ0 j q w)} ∪
        (G ∩ {w | ∀ j, ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ (R : ℝ)})) := by
      intro w hw
      by_cases h1 : (m : ℝ) < ‖ξ0 (w 0)‖
      · exact Or.inl h1
      right
      by_cases h2 : ∀ j, ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ (R : ℝ)
      · exact Or.inr ⟨hw, h2⟩
      left
      push_neg at h1 h2
      obtain ⟨j, hj⟩ := h2
      have hwG := hw
      simp only [hG, mem_setOf_eq, not_exists, not_le] at hwG
      refine ⟨h1, j, τs A B cen rad ξ0 j w, (hwG j).le, le_rfl, ?_⟩
      unfold Vf
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith [norm_nonneg (Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w)]
    calc Pinf G ≤ Pinf ({w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} ∪
        ({w | ‖ξ0 (w 0)‖ ≤ (m : ℝ) ∧ ∃ j, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ (T : ℝ≥0) ∧
          q ≤ τs A B cen rad ξ0 j w ∧ 1 + (R : ℝ) ^ 2 ≤ Vf (Xs A B cen rad ξ0 j q w)} ∪
        (G ∩ {w | ∀ j, ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ (R : ℝ)}))) :=
          measure_mono hsub
      _ ≤ Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} +
          (Pinf {w | ‖ξ0 (w 0)‖ ≤ (m : ℝ) ∧ ∃ j, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ (T : ℝ≥0) ∧
            q ≤ τs A B cen rad ξ0 j w ∧ 1 + (R : ℝ) ^ 2 ≤ Vf (Xs A B cen rad ξ0 j q w)} +
          Pinf (G ∩ {w | ∀ j, ‖Xs A B cen rad ξ0 j (τs A B cen rad ξ0 j w) w‖ ≤ (R : ℝ)})) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} +
          (ENNReal.ofReal (c m / (1 + (R : ℝ) ^ 2)) + 0) := by
          gcongr
          · exact esc_bound A B cen rad ξ0 ha hb hgb hnonneg hlocal hK hgr μ hξ hrad hall
              (T : ℝ≥0) (Nat.cast_nonneg m) (by positivity)
          · exact (hcore R).le
      _ = Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} + ENNReal.ofReal (c m / (1 + (R : ℝ) ^ 2)) := by
          rw [add_zero]
  have hlimR : ∀ m : ℕ, Pinf G ≤ Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} := by
    intro m
    have ht : Tendsto (fun R : ℕ => c m / (1 + (R : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
    have ht' : Tendsto (fun R : ℕ => Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} +
        ENNReal.ofReal (c m / (1 + (R : ℝ) ^ 2))) atTop
        (𝓝 (Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} + 0)) := by
      refine tendsto_const_nhds.add ?_
      have := ENNReal.tendsto_ofReal ht
      rwa [ENNReal.ofReal_zero] at this
    rw [add_zero] at ht'
    exact ge_of_tendsto' ht' (hbound m)
  have hlimm : Tendsto (fun m : ℕ => Pinf {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖}) atTop (𝓝 0) := by
    have hmeas : ∀ m : ℕ, NullMeasurableSet {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖} Pinf := fun m =>
      (measurableSet_lt measurable_const (hξ.comp (measurable_pi_apply 0)).norm).nullMeasurableSet
    have hanti : Antitone (fun m : ℕ => {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖}) := by
      intro m m' hmm' w hw
      simp only [mem_setOf_eq] at hw ⊢
      exact lt_of_le_of_lt (by exact_mod_cast hmm') hw
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, {w : Om | (m : ℝ) < ‖ξ0 (w 0)‖}) = ∅ := by
      ext w
      simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨m, hm⟩ := exists_nat_ge ‖ξ0 (w 0)‖
      exact ⟨m, hm⟩
    rw [hempty, measure_empty] at h
    exact h
  exact le_antisymm (ge_of_tendsto' hlimm hlimR) bot_le
end ne
end EthierKurtz.EL


