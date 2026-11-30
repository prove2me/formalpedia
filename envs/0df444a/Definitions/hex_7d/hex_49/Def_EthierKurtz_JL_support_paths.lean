-- Prove2me | Definitions.hex_7d.hex_49.Def_EthierKurtz_JL_support_paths
-- name    : EthierKurtz_JL_support_paths
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:30:08.027877+00:00
-- url     : https://prove2.me/theorems/7d49febc-67fd-41e0-9e6e-df0085c228e5
-- title:
--   Support library for localization uniqueness: path space and martingale calculus
-- statement:
--   Support library for the localization uniqueness theorem for Lévy-type martingale problems (Ethier–Kurtz, Chapter 4, Theorem 6.2): the canonical path space and the martingale-problem calculus on it.
--
--   1. **Rational path space.** A path is sampled at nonnegative rationals, $\pi:\mathbb Q_{\ge 0}\to\mathbb R^d$. The measurable set `Good` consists of the samples of càdlàg paths (no infinitely many $\varepsilon$-oscillations on bounded intervals); `R π t` reconstructs the càdlàg path by right limits, and `samp` samples a càdlàg path. The operations stop (`st t`), shift (`θ t`) and concatenate (`glue t`) act on this space, and `IsRule ρ` says that $\rho$ is a measurable functional with the Galmarino property: it depends only on the path up to time $\rho$.
--   2. **Martingale increments.** For a test function $f$ and generator values $Gf$, the increment $f(X_t)-f(X_s)-\int_s^t Gf(u,X_u)\,du$ and the martingale property against bounded continuous histories (`MPf`).
--   3. **Optional stopping** for bounded stopping rules on the path space (`opt_stop`).
--   4. **Countable reduction.** A countable family `fs d` of smooth compactly supported functions that is dense in $C^2$; the martingale property for this family, rational times and countably many cylinder histories (`MPc`) implies the full martingale property (`mpf_of_mpc`).
--
--   **Formalization Note.** This file is a support library containing lemmas as well as definitions, because the full development exceeds the size limit for a single proof file.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.2 (uniqueness by localization) and Section 4.4 (optional sampling, regular conditional distributions); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 6 (localization) and Theorem 6.6.1.

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace LevyJL
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)
lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)
lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))
lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)
lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hb : ∀ z, |φ z| ≤ M) {s t : ℝ≥0} (hst : s ≤ t)
    (w : Ω) : |PI φ X s t w| ≤ M * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := M) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u hu => by
      rw [Real.norm_eq_abs]; exact hb _)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h
def MPf (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ (n : ℕ) (r : Fin n → ℝ≥0), (∀ i, r i ≤ s) →
    ∀ h : Fin n → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (X t w) - f (X s w) - PI G X s t w) * ∏ i, h i (X (r i) w) ∂P = 0
def Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : ℝ≥0, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
lemma Fil_mono (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℝ≥0} (h : s ≤ t) :
    Fil X s ≤ Fil X t :=
  iSup_mono fun _ => iSup_mono' fun hr => ⟨hr.trans h, le_rfl⟩
lemma Fil_le {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : ℝ≥0) : Fil X s ≤ mΩ :=
  iSup_le fun r => iSup_le fun _ => (measurable_eval' hX r).comap_le
lemma comap_le_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    MeasurableSpace.comap (X r) inferInstance ≤ Fil X s :=
  le_iSup₂ (f := fun r (_ : r ≤ s) => MeasurableSpace.comap (X r) inferInstance) r h
lemma measurableSet_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet[Fil X s] (X r ⁻¹' A) :=
  comap_le_Fil X h _ ⟨A, hA, rfl⟩
lemma measurable_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    Measurable[Fil X s] (X r) :=
  fun A hA => measurableSet_Fil X h hA
lemma open_approx {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => 1 - (hF.apprSeq n x : ℝ), by fun_prop⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h2 := HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        have h1' : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h2' : ((hF.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 := (hF.apprSeq n x).2
        have h4 := (hF.apprSeq n y).2
        rw [abs_le]; constructor <;> linarith)
  refine ⟨g, fun n x => ?_, fun x => ?_⟩
  · have h1 : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h3 := (hF.apprSeq n x).2
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    constructor <;> linarith
  · have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have := ht'.const_sub (1 : ℝ)
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    have heq : U.indicator 1 x = 1 - ((Uᶜ.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
      by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
    rw [heq]
    exact this
def cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : Set (Set Ω) :=
  {A | ∃ (n : ℕ) (r : Fin n → ℝ≥0) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, r i ≤ s) ∧ (∀ i, IsOpen (U i)) ∧ A = {w | ∀ i, X (r i) w ∈ U i}}
lemma isPiSystem_cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    IsPiSystem (cyl X s) := by
  rintro A ⟨n, r, U, hr, hU, rfl⟩ B ⟨m, r', U', hr', hU', rfl⟩ -
  refine ⟨n + m, Fin.append r r', Fin.append U U', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr, hr']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hU, hU']
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h1, h2]
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i),
        fun i => by simpa using h (Fin.natAdd n i)⟩
lemma Fil_eq_generateFrom (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    Fil X s = MeasurableSpace.generateFrom (cyl X s) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin d)), borel,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨1, fun _ => r, fun _ => U, fun _ => hr, fun _ => hU, ?_⟩
    ext w; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, r, U, hr, hU, rfl⟩
    have : {w | ∀ i, X (r i) w ∈ U i} = ⋂ i, X (r i) ⁻¹' U i := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Fil X (hr i) (hU i).measurableSet
section mp
variable {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}
noncomputable def mpInc (f : EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  f (X t w) - f (X s w) - PI G X s t w
lemma measurable_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) (s t : ℝ≥0) : Measurable (mpInc f G X s t) :=
  ((hf.measurable.comp (measurable_eval' hX t)).sub (hf.measurable.comp (measurable_eval' hX s))).sub
    (measurable_PI hX hG s t)
lemma abs_mpInc_le {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C) {s t : ℝ≥0} (hst : s ≤ t)
    (w : Ω) : |mpInc f G X s t w| ≤ B + B + C * (t - s) := by
  have h1 := abs_PI_le G X hGC hst w
  unfold mpInc
  have := abs_sub (f (X t w) - f (X s w)) (PI G X s t w)
  have := abs_sub (f (X t w)) (f (X s w))
  linarith [hfB (X t w), hfB (X s w)]
lemma integrable_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C) {s t : ℝ≥0}
    (hst : s ≤ t) : Integrable (mpInc f G X s t) P :=
  Integrable.of_bound (measurable_mpInc hX hf hG s t).aestronglyMeasurable _
    (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ abs_mpInc_le hfB hGC hst w)
lemma hist_cyl (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ i, IsOpen (U i)) :
    ∫ w, mpInc f G X s t w * ∏ i, (U i).indicator 1 (X (r i) w) ∂P = 0 := by
  choose g hg01 hgt using fun i => open_approx (hU i)
  set K := B + B + C * (t - s)
  have hC := fun w => abs_mpInc_le (X := X) hfB hGC hst w
  have hmp' := measurable_mpInc hX hf hG s t
  have hk : ∀ k : ℕ, ∫ w, mpInc f G X s t w * ∏ i, g i k (X (r i) w) ∂P = 0 := fun k =>
    hmp s t hst n r hr (fun i => g i k)
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => mpInc f G X s t w * ∏ i, g i k (X (r i) w))
    (f := fun w => mpInc f G X s t w * ∏ i, (U i).indicator 1 (X (r i) w))
    (fun _ => K) (fun k => ?_) (integrable_const K) (fun k => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · simp only [hk] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · exact (hmp'.mul (Finset.measurable_prod _ fun i _ =>
      (g i k).continuous.measurable.comp (measurable_eval' hX (r i)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs]
    have : ‖∏ i, g i k (X (r i) w)‖ ≤ 1 := by
      rw [norm_prod]
      apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
      intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 i k _).1]; exact (hg01 i k _).2
    calc |mpInc f G X s t w| * ‖∏ i, g i k (X (r i) w)‖ ≤ K * 1 :=
          mul_le_mul (hC w) this (norm_nonneg _) ((abs_nonneg _).trans (hC w))
      _ = K := mul_one K
  · exact (tendsto_finsetProd _ fun i _ => hgt i (X (r i) w)).const_mul _
lemma setIntegral_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ A, MeasurableSet[Fil X s] A → ∫ w in A, mpInc f G X s t w ∂P = 0 := by
  have hint : Integrable (mpInc f G X s t) P := integrable_mpInc hX hf hG hfB hGC hst
  have hle := Fil_le hX s
  have htot : ∫ w, mpInc f G X s t w ∂P = 0 := by
    have := hist_cyl hX hf hG hfB hGC hmp hst (n := 0) Fin.elim0 (fun i => i.elim0)
      Fin.elim0 (fun i => i.elim0)
    simpa using this
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ w in A, mpInc f G X s t w ∂P = 0)
    (Fil_eq_generateFrom X s) (isPiSystem_cyl X s) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨n, r, U, hr, hU, rfl⟩
    rw [← integral_indicator (hle _ ((Fil_eq_generateFrom X s) ▸
      MeasurableSpace.measurableSet_generateFrom ⟨n, r, U, hr, hU, rfl⟩))]
    rw [← hist_cyl hX hf hG hfB hGC hmp hst r hr U hU]
    congr 1; funext w
    by_cases hw : ∀ i, X (r i) w ∈ U i
    · rw [Set.indicator_of_mem (by exact hw), Finset.prod_eq_one (fun i _ => by
        simp [Set.indicator_of_mem (hw i)]), mul_one]
    · rw [Set.indicator_of_notMem (by exact hw)]
      push_neg at hw
      obtain ⟨i, hi⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi]),
        mul_zero]
  · intro B hB hB0
    rw [setIntegral_compl (hle _ hB) hint, htot, hB0, sub_zero]
  · intro F hdisj hFm hF0
    rw [integral_iUnion (fun i => hle _ (hFm i)) hdisj hint.integrableOn]
    simp [hF0]
end mp
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
noncomputable def qn (n : ℕ) (t : ℝ≥0) : ℚ≥0 := ((⌊(t : ℝ) * 2 ^ n⌋₊ + 1 : ℕ) : ℚ≥0) / 2 ^ n
lemma qn_coe (n : ℕ) (t : ℝ≥0) :
    (((qn n t : ℚ≥0) : ℝ≥0) : ℝ) = ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) + 1) / 2 ^ n := by
  simp [qn]
lemma lt_qn (n : ℕ) (t : ℝ≥0) : t < ((qn n t : ℚ≥0) : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe, qn_coe, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _
lemma qn_le (n : ℕ) (t : ℝ≥0) : (((qn n t : ℚ≥0) : ℝ≥0) : ℝ) ≤ t + 1 / 2 ^ n := by
  rw [qn_coe, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
  have := Nat.floor_le (show (0:ℝ) ≤ (t : ℝ) * 2 ^ n by positivity)
  linarith
lemma qn_mono (n : ℕ) {s t : ℝ≥0} (h : s ≤ t) : ((qn n s : ℚ≥0) : ℝ≥0) ≤ ((qn n t : ℚ≥0) : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, qn_coe, qn_coe]
  gcongr
lemma tendsto_qn (t : ℝ≥0) :
    Tendsto (fun n => ((qn n t : ℚ≥0) : ℝ≥0)) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => lt_qn n t⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => dist_nonneg) (fun n => ?_) ?_
  · rw [NNReal.dist_eq, abs_le, one_div_pow]
    have h1 := qn_le n t
    have h2 : (t : ℝ) < ((qn n t : ℚ≥0) : ℝ≥0) := by exact_mod_cast lt_qn n t
    rw [one_div] at h1 ⊢
    constructor <;> linarith
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma measurableSet_qn_eq (n : ℕ) (q : ℚ≥0) : MeasurableSet {t : ℝ≥0 | qn n t = q} := by
  have hf : Measurable (fun t : ℝ≥0 => ⌊(t : ℝ) * 2 ^ n⌋₊) :=
    (measurable_subtype_coe.mul_const _).nat_floor
  have : {t : ℝ≥0 | qn n t = q} =
      (fun t : ℝ≥0 => ⌊(t : ℝ) * 2 ^ n⌋₊) ⁻¹' {m : ℕ | ((m + 1 : ℕ) : ℚ≥0) / 2 ^ n = q} := by
    ext t; simp [qn]
  rw [this]; exact hf (MeasurableSet.of_discrete)
lemma measurable_eval_comp {α : Type*} [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
    (g : α → ℚ≥0) (hg : ∀ q, MeasurableSet {a | g a = q}) :
    Measurable (fun p : α × (ℚ≥0 → β) => p.2 (g p.1)) := by
  intro B hB
  have : (fun p : α × (ℚ≥0 → β) => p.2 (g p.1)) ⁻¹' B =
      ⋃ q : ℚ≥0, {a | g a = q} ×ˢ ((fun π : ℚ≥0 → β => π q) ⁻¹' B) := by
    ext p; simp only [mem_preimage, mem_iUnion, mem_prod, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨q, hq, h⟩ => hq ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun q => (hg q).prod (measurable_pi_apply q hB)
lemma exists_nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from h)
  have hq : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) < q := lt_of_le_of_lt a.2 h1
    exact_mod_cast this.le
  refine ⟨⟨q, hq⟩, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]; exact h1
  · rw [← NNReal.coe_lt_coe]; exact h2
def PairsIn (π : ℚ≥0 → E d) (lo hi : ℝ≥0) (ε : ℝ) (M : ℕ) : Prop :=
  ∃ a b : Fin M → ℚ≥0, (∀ i, lo < (a i : ℝ≥0) ∧ a i < b i ∧ (b i : ℝ≥0) < hi) ∧
    (∀ i j, i < j → b i < a j) ∧ ∀ i, ε ≤ dist (π (a i)) (π (b i))
def Pairs0 (π : ℚ≥0 → E d) (hi : ℝ≥0) (ε : ℝ) (M : ℕ) : Prop :=
  ∃ a b : Fin M → ℚ≥0, (∀ i, a i < b i ∧ (b i : ℝ≥0) < hi) ∧
    (∀ i j, i < j → b i < a j) ∧ ∀ i, ε ≤ dist (π (a i)) (π (b i))
lemma PairsIn.pairs0 {π : ℚ≥0 → E d} {lo hi : ℝ≥0} {ε : ℝ} {M : ℕ} (h : PairsIn π lo hi ε M) :
    Pairs0 π hi ε M := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨a, b, fun i => ⟨(h1 i).2.1, (h1 i).2.2⟩, h2, h3⟩
lemma Pairs0.mono {π : ℚ≥0 → E d} {hi hi' : ℝ≥0} {ε : ℝ} {M : ℕ} (h : Pairs0 π hi ε M) (hh : hi ≤ hi')
    {ε' : ℝ} (hε : ε' ≤ ε) : Pairs0 π hi' ε' M := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨a, b, fun i => ⟨(h1 i).1, (h1 i).2.trans_le hh⟩, h2, fun i => hε.trans (h3 i)⟩
def Good : Set (ℚ≥0 → E d) :=
  {π | (∀ q : ℚ≥0, ∀ k : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, dist (π (qn n q)) (π q) ≤ 1 / ((k : ℝ) + 1)) ∧
       ∀ N k : ℕ, ∃ M : ℕ, ¬ Pairs0 π N (1 / ((k : ℝ) + 1)) M}
lemma measurableSet_Pairs0 (hi : ℝ≥0) (ε : ℝ) (M : ℕ) :
    MeasurableSet {π : ℚ≥0 → E d | Pairs0 π hi ε M} := by
  have : {π : ℚ≥0 → E d | Pairs0 π hi ε M} = ⋃ a : Fin M → ℚ≥0, ⋃ b : Fin M → ℚ≥0,
      ⋃ (_ : (∀ i, a i < b i ∧ (b i : ℝ≥0) < hi) ∧ (∀ i j, i < j → b i < a j)),
      ⋂ i, {π : ℚ≥0 → E d | ε ≤ dist (π (a i)) (π (b i))} := by
    ext π; simp only [Pairs0, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    constructor
    · rintro ⟨a, b, h1, h2, h3⟩; exact ⟨a, b, ⟨h1, h2⟩, h3⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, h3⟩; exact ⟨a, b, h1, h2, h3⟩
  rw [this]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => measurableSet_le measurable_const
      ((measurable_pi_apply _).dist (measurable_pi_apply _))
lemma measurableSet_Good : MeasurableSet (Good (d := d)) := by
  have : (Good (d := d)) =
      (⋂ q : ℚ≥0, ⋂ k : ℕ, ⋃ n0 : ℕ, ⋂ n : ℕ, ⋂ (_ : n ≥ n0),
        {π : ℚ≥0 → E d | dist (π (qn n q)) (π q) ≤ 1 / ((k : ℝ) + 1)}) ∩
      ⋂ N : ℕ, ⋂ k : ℕ, ⋃ M : ℕ, {π | Pairs0 π N (1 / ((k : ℝ) + 1)) M}ᶜ := by
    ext π; simp [Good]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun n0 => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
    (MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun M =>
      (measurableSet_Pairs0 _ _ _).compl)
  exact measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
lemma cast_lt_iff {q q' : ℚ≥0} : (q : ℝ≥0) < (q' : ℝ≥0) ↔ q < q' := NNRat.cast_lt
lemma pairs_right {π : ℚ≥0 → E d} {t : ℝ≥0} {ε : ℝ}
    (H : ∀ c, t < c → ∃ q q' : ℚ≥0, t < (q : ℝ≥0) ∧ q < q' ∧ (q' : ℝ≥0) < c ∧ ε ≤ dist (π q) (π q')) :
    ∀ M : ℕ, ∀ c, t < c → PairsIn π t c ε M := by
  intro M
  induction M with
  | zero => intro c hc; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ M ih =>
    intro c hc
    obtain ⟨q, q', h1, h2, h3, h4⟩ := H c hc
    obtain ⟨a, b, ha, hab, hd⟩ := ih q h1
    have hqq : (q : ℝ≥0) < q' := cast_lt_iff.2 h2
    refine ⟨Fin.snoc a q, Fin.snoc b q', fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ⟨h1, h2, h3⟩
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ⟨(ha i).1, (ha i).2.1, ((ha i).2.2.trans hqq).trans h3⟩
    · induction j using Fin.lastCases with
      | last =>
        have hi : i ≠ Fin.last M := ne_of_lt hij
        obtain ⟨i0, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact cast_lt_iff.1 (ha i0).2.2
      | cast j0 =>
        have hi : i ≠ Fin.last M := ne_of_lt (hij.trans (Fin.castSucc_lt_last j0))
        obtain ⟨i0, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        simp only [Fin.snoc_castSucc]
        exact hab i0 j0 (Fin.castSucc_lt_castSucc_iff.1 hij)
    · induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact h4
      | cast i => simp only [Fin.snoc_castSucc]; exact hd i
lemma pairs_left {π : ℚ≥0 → E d} {t : ℝ≥0} {ε : ℝ}
    (H : ∀ c, c < t → ∃ q q' : ℚ≥0, c < (q : ℝ≥0) ∧ q < q' ∧ (q' : ℝ≥0) < t ∧ ε ≤ dist (π q) (π q')) :
    ∀ M : ℕ, ∀ c, c < t → PairsIn π c t ε M := by
  intro M
  induction M with
  | zero => intro c hc; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ M ih =>
    intro c hc
    obtain ⟨q, q', h1, h2, h3, h4⟩ := H c hc
    obtain ⟨a, b, ha, hab, hd⟩ := ih q' h3
    have hqq : (q : ℝ≥0) < q' := cast_lt_iff.2 h2
    refine ⟨Fin.cons q a, Fin.cons q' b, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact ⟨h1, h2, h3⟩
      | succ i =>
        simp only [Fin.cons_succ]
        exact ⟨(h1.trans hqq).trans (ha i).1, (ha i).2.1, (ha i).2.2⟩
    · induction i using Fin.cases with
      | zero =>
        have hj : j ≠ 0 := ne_of_gt hij
        obtain ⟨j0, rfl⟩ := Fin.exists_succ_eq.2 hj
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact cast_lt_iff.1 (ha j0).1
      | succ i0 =>
        have hj : j ≠ 0 := ne_of_gt ((Fin.succ_pos i0).trans hij)
        obtain ⟨j0, rfl⟩ := Fin.exists_succ_eq.2 hj
        simp only [Fin.cons_succ]
        exact hab i0 j0 (Fin.succ_lt_succ_iff.1 hij)
    · induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact h4
      | succ i => simp only [Fin.cons_succ]; exact hd i
lemma exists_N (t : ℝ≥0) : ∃ N : ℕ, t + 1 ≤ (N : ℝ≥0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t + 1); exact ⟨N, hN⟩
lemma contra_pairs {π : ℚ≥0 → E d} (hπ : π ∈ Good) {ε : ℝ} (hε : 0 < ε) {t : ℝ≥0}
    (h : ∀ M : ℕ, Pairs0 π (t + 1) ε M) : False := by
  obtain ⟨N, hN⟩ := exists_N t
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := hπ.2 N k
  exact hM ((h M).mono hN hk.le)
lemma swap_pair {π : ℚ≥0 → E d} {ε : ℝ} (hε : 0 < ε) {q q' : ℚ≥0} (h : ε ≤ dist (π q) (π q')) :
    ∃ p p' : ℚ≥0, p < p' ∧ ε ≤ dist (π p) (π p') ∧ ((p = q ∧ p' = q') ∨ (p = q' ∧ p' = q)) := by
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exact ⟨q, q', hlt, h, Or.inl ⟨rfl, rfl⟩⟩
  · subst heq; simp at h; linarith
  · exact ⟨q', q, hgt, by rwa [dist_comm], Or.inr ⟨rfl, rfl⟩⟩
lemma cauchy_right {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q q' : ℚ≥0, t < (q : ℝ≥0) → (q : ℝ≥0) < t + δ → t < (q' : ℝ≥0) →
      (q' : ℝ≥0) < t + δ → dist (π q) (π q') < ε := by
  by_contra hc
  push_neg at hc
  have H : ∀ c, t < c → ∃ q q' : ℚ≥0, t < (q : ℝ≥0) ∧ q < q' ∧ (q' : ℝ≥0) < c ∧
      ε ≤ dist (π q) (π q') := by
    intro c hc'
    obtain ⟨q, q', h1, h2, h3, h4, h5⟩ := hc (c - t) (tsub_pos_of_lt hc')
    rw [add_tsub_cancel_of_le hc'.le] at h2 h4
    obtain ⟨p, p', hp, hd, hor⟩ := swap_pair hε h5
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, p', h1, hp, h4, hd⟩
    · exact ⟨p, p', h3, hp, h2, hd⟩
  exact contra_pairs hπ hε (fun M => (pairs_right H M (t + 1) (by simp)).pairs0)
lemma lt_add_tsub_iff {c t x : ℝ≥0} (h : c ≤ t) : t < x + (t - c) ↔ c < x := by
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_sub h]
  constructor <;> intro <;> linarith
lemma cauchy_left {π : ℚ≥0 → E d} (hπ : π ∈ Good) {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q q' : ℚ≥0, (q : ℝ≥0) < t → t < (q : ℝ≥0) + δ → (q' : ℝ≥0) < t →
      t < (q' : ℝ≥0) + δ → dist (π q) (π q') < ε := by
  by_contra hc
  push_neg at hc
  have H : ∀ c, c < t → ∃ q q' : ℚ≥0, c < (q : ℝ≥0) ∧ q < q' ∧ (q' : ℝ≥0) < t ∧
      ε ≤ dist (π q) (π q') := by
    intro c hc'
    obtain ⟨q, q', h1, h2, h3, h4, h5⟩ := hc (t - c) (tsub_pos_of_lt hc')
    have e1 : c < (q : ℝ≥0) := (lt_add_tsub_iff hc'.le).1 h2
    have e2 : c < (q' : ℝ≥0) := (lt_add_tsub_iff hc'.le).1 h4
    obtain ⟨p, p', hp, hd, hor⟩ := swap_pair hε h5
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, p', e1, hp, h3, hd⟩
    · exact ⟨p, p', e2, hp, h1, hd⟩
  refine contra_pairs hπ hε (t := t) (fun M => ?_)
  have ht : (0 : ℝ≥0) < t := by
    by_contra h0; push_neg at h0
    obtain ⟨q, q', h1, h2, h3, h4, h5⟩ := hc 1 one_pos
    exact absurd (lt_of_lt_of_le h1 h0) (by simp)
  exact ((pairs_left H M 0 ht).pairs0).mono (by simp) le_rfl
noncomputable def R (π : ℚ≥0 → E d) (t : ℝ≥0) : E d := limUnder atTop (fun n => π (qn n t))
lemma cauchySeq_qn {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) : CauchySeq (fun n => π (qn n t)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := cauchy_right hπ t hε
  have hev : ∀ᶠ n in atTop, ((qn n t : ℚ≥0) : ℝ≥0) < t + δ :=
    (tendsto_nhdsWithin_iff.1 (tendsto_qn t)).1.eventually (gt_mem_nhds (lt_add_of_pos_right t hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun m hm n hn => h _ _ (lt_qn m t) (hN m hm) (lt_qn n t) (hN n hn)⟩
lemma tendsto_R {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) :
    Tendsto (fun n => π (qn n t)) atTop (𝓝 (R π t)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_qn hπ t)
  exact tendsto_nhds_limUnder ⟨l, hl⟩
lemma R_rlim {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℚ≥0, t < (q : ℝ≥0) → (q : ℝ≥0) < t + δ → dist (π q) (R π t) < ε := by
  obtain ⟨δ, hδ, h⟩ := cauchy_right hπ t (half_pos hε)
  refine ⟨δ, hδ, fun q h1 h2 => ?_⟩
  have hev : ∀ᶠ n in atTop, ((qn n t : ℚ≥0) : ℝ≥0) < t + δ :=
    (tendsto_nhdsWithin_iff.1 (tendsto_qn t)).1.eventually (gt_mem_nhds (lt_add_of_pos_right t hδ))
  have : dist (π q) (R π t) ≤ ε / 2 :=
    le_of_tendsto (tendsto_const_nhds.dist (tendsto_R hπ t))
      (hev.mono fun n hn => (h q _ h1 h2 (lt_qn n t) hn).le)
  linarith
lemma R_rat {π : ℚ≥0 → E d} (hπ : π ∈ Good) (q : ℚ≥0) : R π q = π q := by
  refine tendsto_nhds_unique (tendsto_R hπ q) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n0, hn0⟩ := hπ.1 q k
  exact ⟨n0, fun n hn => (hn0 n hn).trans_lt hk⟩
lemma R_right {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) : ContinuousWithinAt (R π) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := R_rlim hπ t (half_pos hε)
  refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
  have hx' : t ≤ x := hx
  have hxt : x < t + δ := by
    rw [NNReal.dist_eq, abs_lt] at hxd
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith
  rcases eq_or_lt_of_le hx' with rfl | hlt
  · simp [hε]
  have hev : ∀ᶠ n in atTop, ((qn n x : ℚ≥0) : ℝ≥0) < t + δ :=
    (tendsto_nhdsWithin_iff.1 (tendsto_qn x)).1.eventually (gt_mem_nhds hxt)
  have : dist (R π x) (R π t) ≤ ε / 2 :=
    le_of_tendsto ((tendsto_R hπ x).dist tendsto_const_nhds)
      (hev.mono fun n hn => (h _ (hlt.trans (lt_qn n x)) hn).le)
  linarith
lemma exists_left_seq {t : ℝ≥0} (ht : 0 < t) :
    ∃ p : ℕ → ℚ≥0, (∀ n, (p n : ℝ≥0) < t) ∧ Tendsto (fun n => (p n : ℝ≥0)) atTop (𝓝 t) := by
  have h : ∀ n : ℕ, ∃ q : ℚ≥0, t - 1 / ((n : ℝ≥0) + 1) < (q : ℝ≥0) ∧ (q : ℝ≥0) < t := fun n =>
    exists_nnrat_btwn (tsub_lt_self ht (by positivity))
  choose p hp using h
  refine ⟨p, fun n => (hp n).2, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hp n).1
  have h2 := (hp n).2
  rw [NNReal.dist_eq, abs_le]
  have h2' : ((p n : ℝ≥0) : ℝ) < t := by exact_mod_cast h2
  have h1' : (t : ℝ) - 1 / ((n : ℝ) + 1) < ((p n : ℝ≥0) : ℝ) := by
    have := NNReal.coe_lt_coe.2 h1
    rw [NNReal.coe_sub_def] at this
    exact lt_of_le_of_lt (by simpa using le_max_left ((t : ℝ) - 1 / ((n : ℝ) + 1)) 0) this
  constructor <;> linarith
lemma ev_left {p : ℕ → ℚ≥0} {t : ℝ≥0} (hp2 : Tendsto (fun n => (p n : ℝ≥0)) atTop (𝓝 t))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∀ᶠ n in atTop, t < (p n : ℝ≥0) + δ := by
  rw [Metric.tendsto_atTop] at hp2
  obtain ⟨N, hN⟩ := hp2 δ hδ
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [NNReal.dist_eq, abs_lt] at this
  rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith
lemma R_left {π : ℚ≥0 → E d} (hπ : π ∈ Good) {t : ℝ≥0} (ht : 0 < t) :
    ∃ l, (∀ ε > 0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℚ≥0, (q : ℝ≥0) < t → t < (q : ℝ≥0) + δ →
      dist (π q) l < ε) ∧ Tendsto (R π) (𝓝[<] t) (𝓝 l) := by
  obtain ⟨p, hp1, hp2⟩ := exists_left_seq ht
  have hcs : CauchySeq (fun n => π (p n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := cauchy_left hπ (t := t) hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ev_left hp2 hδ)
    exact ⟨N, fun m hm n hn => h _ _ (hp1 m) (hN m hm) (hp1 n) (hN n hn)⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  have hL : ∀ ε > 0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℚ≥0, (q : ℝ≥0) < t → t < (q : ℝ≥0) + δ →
      dist (π q) l < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := cauchy_left hπ (t := t) (half_pos hε)
    refine ⟨δ, hδ, fun q h1 h2 => ?_⟩
    have : dist (π q) l ≤ ε / 2 :=
      le_of_tendsto (tendsto_const_nhds.dist hl)
        ((ev_left hp2 hδ).mono fun n hn => (h q _ h1 h2 (hp1 n) hn).le)
    linarith
  refine ⟨l, hL, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hL (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
  have hx' : x < t := hx
  have htx : t < x + δ := by
    rw [NNReal.dist_eq, abs_lt] at hxd
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith
  have hev : ∀ᶠ n in atTop, ((qn n x : ℚ≥0) : ℝ≥0) < t :=
    (tendsto_nhdsWithin_iff.1 (tendsto_qn x)).1.eventually (gt_mem_nhds hx')
  have : dist (R π x) l ≤ ε / 2 :=
    le_of_tendsto ((tendsto_R hπ x).dist tendsto_const_nhds)
      (hev.mono fun n hn => (h _ hn (htx.trans_le (by gcongr; exact (lt_qn n x).le))).le)
  linarith
lemma R_rcll {π : ℚ≥0 → E d} (hπ : π ∈ Good) :
    (∀ t, ContinuousWithinAt (R π) (Ici t) t) ∧ (∀ t, 0 < t → ∃ l, Tendsto (R π) (𝓝[<] t) (𝓝 l)) :=
  ⟨R_right hπ, fun t ht => by obtain ⟨l, -, hl⟩ := R_left hπ ht; exact ⟨l, hl⟩⟩
def samp (Y : ℝ≥0 → E d) : ℚ≥0 → E d := fun q => Y q
lemma R_samp {Y : ℝ≥0 → E d} (hr : ∀ t, ContinuousWithinAt Y (Ici t) t) : R (samp Y) = Y := by
  funext t
  have h : Tendsto (fun n => samp Y (qn n t)) atTop (𝓝 (Y t)) :=
    ((hr t).tendsto).comp (tendsto_nhdsWithin_mono_right Ioi_subset_Ici_self (tendsto_qn t))
  exact h.limUnder_eq
lemma samp_good {Y : ℝ≥0 → E d} (hr : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hl : ∀ t, 0 < t → ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l)) : samp Y ∈ Good := by
  refine ⟨fun q k => ?_, fun N k => ?_⟩
  · have h := ((hr q).tendsto).comp (tendsto_nhdsWithin_mono_right Ioi_subset_Ici_self (tendsto_qn q))
    rw [Metric.tendsto_atTop] at h
    obtain ⟨n0, hn0⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨n0, fun n hn => (hn0 n hn).le⟩
  · set ε : ℝ := 1 / ((k : ℝ) + 1) with hε_def
    have hε : 0 < ε := by positivity
    have hloc : ∀ t : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ (∀ x, t ≤ x → dist x t < δ → dist (Y x) (Y t) < ε / 2) ∧
        (0 < t → ∃ l, ∀ x, x < t → dist x t < δ → dist (Y x) l < ε / 2) := by
      intro t
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.1 (hr t) (ε / 2) (half_pos hε)
      by_cases ht : 0 < t
      · obtain ⟨l, hl'⟩ := hl t ht
        obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl' (ε / 2) (half_pos hε)
        exact ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx1 hx2 => h1 hx1 (hx2.trans_le (min_le_left _ _)),
          fun _ => ⟨l, fun x hx1 hx2 => h2 hx1 (hx2.trans_le (min_le_right _ _))⟩⟩
      · exact ⟨δ1, hδ1, fun x hx1 hx2 => h1 hx1 hx2, fun h => absurd h ht⟩
    choose δ hδ hR hL using hloc
    obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).elim_nhds_subcover
      (fun t => Metric.ball t (δ t)) (fun t _ => Metric.ball_mem_nhds t (hδ t))
    have hpiece : ∀ q : ℚ≥0, (q : ℝ≥0) < N → ∃ t ∈ T, dist (q : ℝ≥0) t < δ t := by
      intro q hq
      have := hT ⟨zero_le, hq.le⟩
      simpa using this
    refine ⟨2 * T.card + 1, ?_⟩
    rintro ⟨a, b, h1, h2, h3⟩
    have haN : ∀ i, (a i : ℝ≥0) < N := fun i =>
      (cast_lt_iff.2 (h1 i).1).trans (h1 i).2
    choose tt htT htd using fun i => hpiece (a i) (haN i)
    classical
    let f : Fin (2 * T.card + 1) → T × Bool := fun i => (⟨tt i, htT i⟩, decide ((a i : ℝ≥0) < tt i))
    have key : ∀ i j, i < j → f i = f j → False := by
      intro i j hij hf
      have ht : tt i = tt j := by
        have := congrArg (fun p => (p.1 : ℝ≥0)) hf; simpa [f] using this
      have hs : ((a i : ℝ≥0) < tt i ↔ (a j : ℝ≥0) < tt j) := by
        have := congrArg Prod.snd hf; simpa [f] using this
      have hbi : (a i : ℝ≥0) < b i := cast_lt_iff.2 (h1 i).1
      have hbj : (b i : ℝ≥0) < a j := cast_lt_iff.2 (h2 i j hij)
      have hdi := htd i
      have hdj := htd j
      rw [← ht] at hdj hs
      set t := tt i
      rw [NNReal.dist_eq, abs_lt] at hdi hdj
      have hbi' : ((a i : ℝ≥0) : ℝ) < (b i : ℝ≥0) := by exact_mod_cast hbi
      have hbj' : ((b i : ℝ≥0) : ℝ) < (a j : ℝ≥0) := by exact_mod_cast hbj
      by_cases hside : (a i : ℝ≥0) < t
      · have hjt : (a j : ℝ≥0) < t := hs.1 hside
        have hjt' : ((a j : ℝ≥0) : ℝ) < t := by exact_mod_cast hjt
        obtain ⟨l, hl⟩ := hL t (lt_of_le_of_lt zero_le hside)
        have e1 := hl _ hside (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
        have e2 := hl (b i) (by rw [← NNReal.coe_lt_coe]; linarith)
          (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
        have := dist_triangle_right (Y (a i)) (Y (b i)) l
        have h3i := h3 i
        simp only [samp] at h3i
        linarith
      · have hit : t ≤ (a i : ℝ≥0) := not_lt.1 hside
        have hit' : (t : ℝ) ≤ (a i : ℝ≥0) := by exact_mod_cast hit
        have e1 := hR t _ hit (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
        have e2 := hR t (b i) (by rw [← NNReal.coe_le_coe]; linarith)
          (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
        have := dist_triangle_right (Y (a i)) (Y (b i)) (Y t)
        have h3i := h3 i
        simp only [samp] at h3i
        linarith
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hf
    · exact key j i h hf.symm
lemma measurable_R : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => R p.2 p.1) := by
  have h := StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (p : ℝ≥0 × (ℚ≥0 → E d)) => p.2 (qn n p.1))
    (fun n => (measurable_eval_comp (qn n) (measurableSet_qn_eq n)).stronglyMeasurable)
  exact h.measurable
lemma measurable_R_apply (t : ℝ≥0) : Measurable (fun π : ℚ≥0 → E d => R π t) :=
  measurable_R.comp (measurable_const.prodMk measurable_id)
lemma measurable_samp {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Measurable (fun w => samp (fun t => X t w)) :=
  measurable_pi_lambda _ fun q => hX.comp (measurable_const.prodMk measurable_id)
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def Rcll (Y : ℝ≥0 → E d) : Prop :=
  (∀ t, ContinuousWithinAt Y (Ici t) t) ∧ (∀ t, 0 < t → ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
lemma rcll_R {π : ℚ≥0 → E d} (hπ : π ∈ Good) : Rcll (R π) := R_rcll hπ
lemma Rcll.good {Y : ℝ≥0 → E d} (h : Rcll Y) : samp Y ∈ Good := samp_good h.1 h.2
lemma Rcll.R_samp {Y : ℝ≥0 → E d} (h : Rcll Y) : R (samp Y) = Y := LevyJL.R_samp h.1
lemma rcll_min {Y : ℝ≥0 → E d} (h : Rcll Y) (t : ℝ≥0) : Rcll (fun u => Y (min u t)) := by
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · exact ContinuousWithinAt.comp (g := Y) (f := fun x => min x t) (h.1 (min u t))
      (continuous_id.min continuous_const).continuousWithinAt
      (fun x (hx : u ≤ x) => show min u t ≤ min x t from min_le_min_right _ hx)
  · rcases le_or_gt u t with hut | hut
    · obtain ⟨l, hl⟩ := h.2 u hu
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < u)
      rw [min_eq_left (hx.le.trans hut)]
    · refine ⟨Y t, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hut)] with x (hx : t < x)
      rw [min_eq_right hx.le]
lemma rcll_shift {Y : ℝ≥0 → E d} (h : Rcll Y) (t : ℝ≥0) : Rcll (fun u => Y (t + u)) := by
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · exact ContinuousWithinAt.comp (g := Y) (f := fun x => t + x) (h.1 (t + u))
      (continuous_const.add continuous_id).continuousWithinAt
      (fun x (hx : u ≤ x) => show t + u ≤ t + x from add_le_add le_rfl hx)
  · obtain ⟨l, hl⟩ := h.2 (t + u) (lt_of_lt_of_le hu le_add_self)
    refine ⟨l, Tendsto.comp (g := Y) (f := fun x => t + x) hl ?_⟩
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < u)
      exact add_lt_add_of_le_of_lt le_rfl hx
lemma continuous_tsub_right (t : ℝ≥0) : Continuous (fun x : ℝ≥0 => x - t) :=
  continuous_id.sub continuous_const
lemma rcll_glue {Y Z : ℝ≥0 → E d} (hY : Rcll Y) (hZ : Rcll Z) (t : ℝ≥0) :
    Rcll (fun u => if u < t then Y u else Z (u - t)) := by
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · rcases lt_or_ge u t with hut | hut
    · refine (hY.1 u).congr_of_eventuallyEq ?_ (by simp [hut])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hut)] with x (hx : x < t)
      simp [hx]
    · have hc : ContinuousWithinAt (fun x => Z (x - t)) (Ici u) u :=
        ContinuousWithinAt.comp (g := Z) (f := fun x => x - t) (hZ.1 (u - t))
          (continuous_tsub_right t).continuousWithinAt
          (fun x (hx : u ≤ x) => show u - t ≤ x - t from tsub_le_tsub_right hx t)
      refine hc.congr (fun x (hx : u ≤ x) => ?_) (by simp [not_lt.2 hut])
      simp [not_lt.2 (hut.trans hx)]
  · rcases le_or_gt u t with hut | hut
    · obtain ⟨l, hl⟩ := hY.2 u hu
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < u)
      simp [hx.trans_le hut]
    · obtain ⟨l, hl⟩ := hZ.2 (u - t) (tsub_pos_of_lt hut)
      refine ⟨l, (Tendsto.comp (g := Z) (f := fun x => x - t) hl ?_).congr' ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_tsub_right t).tendsto u).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hut)] with x
            (hx : x < u) (hx' : t < x)
          exact tsub_lt_tsub_right_of_le hx'.le hx
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hut)] with x (hx : t < x)
        simp [not_lt.2 hx.le]
noncomputable def st (t : ℝ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := samp (fun u => R π (min u t))
noncomputable def θ (t : ℝ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := samp (fun u => R π (t + u))
noncomputable def glue (t : ℝ≥0) (π ζ : ℚ≥0 → E d) : ℚ≥0 → E d :=
  samp (fun u => if u < t then R π u else R ζ (u - t))
section good
variable {π ζ : ℚ≥0 → E d} (hπ : π ∈ Good) (hζ : ζ ∈ Good)
include hπ
lemma st_good (t : ℝ≥0) : st t π ∈ Good := by unfold st; exact (rcll_min (rcll_R hπ) t).good
lemma R_st (t u : ℝ≥0) : R (st t π) u = R π (min u t) := by
  rw [st, (rcll_min (rcll_R hπ) t).R_samp]
lemma θ_good (t : ℝ≥0) : θ t π ∈ Good := by unfold θ; exact (rcll_shift (rcll_R hπ) t).good
lemma R_θ (t u : ℝ≥0) : R (θ t π) u = R π (t + u) := by
  rw [θ, (rcll_shift (rcll_R hπ) t).R_samp]
include hζ
lemma glue_good (t : ℝ≥0) : glue t π ζ ∈ Good := by
  unfold glue; exact (rcll_glue (rcll_R hπ) (rcll_R hζ) t).good
lemma R_glue (t u : ℝ≥0) : R (glue t π ζ) u = if u < t then R π u else R ζ (u - t) := by
  rw [glue, (rcll_glue (rcll_R hπ) (rcll_R hζ) t).R_samp]
end good
lemma st_eq_self {π : ℚ≥0 → E d} (hπ : π ∈ Good) {t : ℝ≥0} (q : ℚ≥0) (hq : (q : ℝ≥0) ≤ t) :
    st t π q = π q := by
  simp [st, samp, min_eq_left hq, R_rat hπ]
lemma measurable_st : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => st p.1 p.2) := by
  refine measurable_pi_lambda _ fun q => ?_
  show Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => R p.2 (min (q : ℝ≥0) p.1))
  have h : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => (min (q : ℝ≥0) p.1, p.2)) :=
    (measurable_const.min measurable_fst).prodMk measurable_snd
  have := (measurable_R (d := d)).comp h
  exact this
lemma measurable_θ : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => θ p.1 p.2) := by
  refine measurable_pi_lambda _ fun q => ?_
  show Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => R p.2 (p.1 + (q : ℝ≥0)))
  have h : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => (p.1 + (q : ℝ≥0), p.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have := (measurable_R (d := d)).comp h
  exact this
lemma measurable_glue :
    Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) × (ℚ≥0 → E d) => glue p.1 p.2.1 p.2.2) := by
  refine measurable_pi_lambda _ fun q => ?_
  show Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
    if (q : ℝ≥0) < p.1 then R p.2.1 q else R p.2.2 ((q : ℝ≥0) - p.1))
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ ?_
  · have h : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) × (ℚ≥0 → E d) => ((q : ℝ≥0), p.2.1)) :=
      measurable_const.prodMk (measurable_fst.comp measurable_snd)
    have := (measurable_R (d := d)).comp h
    exact this
  · have h : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) × (ℚ≥0 → E d) => ((q : ℝ≥0) - p.1, p.2.2)) :=
      (measurable_const.sub measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    have := (measurable_R (d := d)).comp h
    exact this
structure IsRule (ρ : (ℚ≥0 → E d) → ℝ≥0) : Prop where
  meas : Measurable ρ
  sg : ∀ π ∈ Good, ∀ π' ∈ Good, (∀ u ≤ ρ π, R π' u = R π u) → ρ π' = ρ π
namespace IsRule
variable {ρ : (ℚ≥0 → E d) → ℝ≥0} (hρ : IsRule ρ) {π : ℚ≥0 → E d} (hπ : π ∈ Good)
include hρ hπ
lemma st_eq {t : ℝ≥0} (h : ρ π ≤ t) : ρ (st t π) = ρ π :=
  hρ.sg π hπ _ (st_good hπ t) fun u hu => by rw [R_st hπ, min_eq_left (hu.trans h)]
lemma lt_iff (t : ℝ≥0) : ρ (st t π) < t ↔ ρ π < t := by
  constructor
  · intro h
    have := hρ.sg _ (st_good hπ t) π hπ fun u hu => by rw [R_st hπ, min_eq_left (hu.trans h.le)]
    rw [this]; exact h
  · intro h; rwa [hρ.st_eq hπ h.le]
lemma self : ρ (st (ρ π) π) = ρ π := hρ.st_eq hπ le_rfl
end IsRule
lemma isRule_const (c : ℝ≥0) : IsRule (fun _ : ℚ≥0 → E d => c) := ⟨measurable_const, fun _ _ _ _ _ => rfl⟩
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
section mp
variable {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}
lemma hist_general (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {s t : ℝ≥0} (hst : s ≤ t) {W : Ω → ℝ} (hW : StronglyMeasurable[Fil X s] W)
    {K : ℝ} (hK : ∀ w, |W w| ≤ K) :
    ∫ w, W w * mpInc f G X s t w ∂P = 0 := by
  have hint : Integrable (mpInc f G X s t) P := integrable_mpInc hX hf hG hfB hGC hst
  have hle := Fil_le hX s
  have : SigmaFinite (P.trim hle) := inferInstance
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[mpInc f G X s t | Fil X s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => ?_) aestronglyMeasurable_zero
    rw [setIntegral_mpInc hX hf hG hfB hGC hmp hst A hA]; simp
  have hWm : Measurable W := (hW.mono hle).measurable
  have hWi : Integrable (W * mpInc f G X s t) P := by
    refine Integrable.of_bound (hWm.mul (measurable_mpInc hX hf hG s t)).aestronglyMeasurable
      (K * (B + B + C * (t - s))) (ae_of_all _ fun w => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK w) (abs_mpInc_le hfB hGC hst w) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hK w))
  have h1 := condExp_mul_of_stronglyMeasurable_left hW hWi hint
  calc ∫ w, W w * mpInc f G X s t w ∂P
      = ∫ w, (P[W * mpInc f G X s t | Fil X s]) w ∂P := (integral_condExp hle).symm
    _ = ∫ w, (W * P[mpInc f G X s t | Fil X s]) w ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [h0] with w hw
        simp [← hw]
lemma ii_path (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (w : Ω) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) volume s t := by
  have h1 := measurable_path hX hG
  have h2 : Measurable (fun u : ℝ => (u, w)) := measurable_id.prodMk measurable_const
  have hm : Measurable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) := by
    have := h1.comp h2
    simpa only [Function.comp_def] using this
  rw [intervalIntegrable_iff]
  have hvol : volume (Set.uIoc s t) ≠ ⊤ := by
    rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded (M := C) hvol hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hGC _
lemma PI_add (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (s t u : ℝ≥0) (w : Ω) :
    PI G X s t w + PI G X t u w = PI G X s u w := by
  unfold PI
  exact intervalIntegral.integral_add_adjacent_intervals
    (ii_path hX hG hGC w _ _) (ii_path hX hG hGC w _ _)
lemma mpInc_add (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (s t u : ℝ≥0) (w : Ω) :
    mpInc f G X s t w + mpInc f G X t u w = mpInc f G X s u w := by
  unfold mpInc
  rw [← PI_add hX hG hGC s t u w]; ring
lemma mpInc_self (s : ℝ≥0) (w : Ω) : mpInc f G X s s w = 0 := by
  simp [mpInc, PI]
lemma continuous_PI0 (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (w : Ω) : Continuous (fun t : ℝ≥0 => PI G X 0 t w) := by
  unfold PI
  exact (intervalIntegral.continuous_primitive (ii_path hX hG hGC w) _).comp NNReal.continuous_coe
lemma mpInc_eq (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (s t : ℝ≥0) (w : Ω) :
    mpInc f G X s t w = f (X t w) - f (X s w) - (PI G X 0 t w - PI G X 0 s w) := by
  unfold mpInc
  rw [← PI_add hX hG hGC 0 s t w]; ring
lemma measurable_mpInc_var (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {C : ℝ} (hGC : ∀ z, |G z| ≤ C)
    {α β : Ω → ℝ≥0} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun w => mpInc f G X (α w) (β w) w) := by
  have hF : Measurable (Function.uncurry fun (t : ℝ≥0) (w : Ω) => PI G X 0 t w) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => continuous_PI0 hX hG hGC w)
      (fun t => measurable_PI hX hG 0 t)
  have e : (fun w => mpInc f G X (α w) (β w) w) = fun w =>
      f (X (β w) w) - f (X (α w) w) - (PI G X 0 (β w) w - PI G X 0 (α w) w) := by
    funext w; exact mpInc_eq hX hG hGC _ _ w
  rw [e]
  have hXβ : Measurable (fun w => X (β w) w) := hX.comp (hβ.prodMk measurable_id)
  have hXα : Measurable (fun w => X (α w) w) := hX.comp (hα.prodMk measurable_id)
  exact ((hf.measurable.comp hXβ).sub (hf.measurable.comp hXα)).sub
    ((hF.comp (hβ.prodMk measurable_id)).sub (hF.comp (hα.prodMk measurable_id)))
end mp
local notation "E" d => EuclideanSpace ℝ (Fin d)
noncomputable def Rp (t : ℝ≥0) (π : ℚ≥0 → E d) : E d := R π t
lemma measurable_Rp : Measurable (fun z : ℝ≥0 × (ℚ≥0 → E d) => Rp z.1 z.2) := measurable_R
lemma measurable_Rp_apply (t : ℝ≥0) : Measurable (Rp (d := d) t) := measurable_R_apply t
lemma measurable_st_Fil (t : ℝ≥0) : Measurable[Fil (Rp (d := d)) t] (st t) := by
  refine @measurable_pi_lambda _ _ _ (Fil (Rp (d := d)) t) _ (st t) fun q => ?_
  exact measurable_Fil (Rp (d := d)) (min_le_right (q : ℝ≥0) t)
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
noncomputable def tg (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n
lemma qn_eq_tg (n : ℕ) (t : ℝ≥0) : ((qn n t : ℚ≥0) : ℝ≥0) = tg n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1) := by
  rw [← NNReal.coe_inj, qn_coe]; simp [tg]
lemma le_iff_lt_tg (n k : ℕ) (t : ℝ≥0) : ⌊(t : ℝ) * 2 ^ n⌋₊ + 1 ≤ k ↔ t < tg n k := by
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), ← NNReal.coe_lt_coe]
  simp only [tg, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [lt_div_iff₀ (by positivity)]
lemma lt_iff_tg_le (n k : ℕ) (t : ℝ≥0) : k < ⌊(t : ℝ) * 2 ^ n⌋₊ + 1 ↔ tg n k ≤ t := by
  rw [Nat.lt_add_one_iff, Nat.le_floor_iff (by positivity), ← NNReal.coe_le_coe]
  simp only [tg, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
lemma measurable_qn (n : ℕ) : Measurable (fun t : ℝ≥0 => ((qn n t : ℚ≥0) : ℝ≥0)) := by
  have hf : Measurable (fun t : ℝ≥0 => ⌊(t : ℝ) * 2 ^ n⌋₊) :=
    (measurable_subtype_coe.mul_const _).nat_floor
  have e : (fun t : ℝ≥0 => ((qn n t : ℚ≥0) : ℝ≥0)) = (fun m : ℕ => tg n (m + 1)) ∘
      (fun t : ℝ≥0 => ⌊(t : ℝ) * 2 ^ n⌋₊) := by
    funext t; simp [qn_eq_tg]
  rw [e]; exact measurable_from_nat.comp hf
lemma tendsto_R_qn {π : ℚ≥0 → E d} (hπ : π ∈ Good) (t : ℝ≥0) :
    Tendsto (fun n => R π (qn n t)) atTop (𝓝 (R π t)) :=
  ((R_right hπ t).tendsto).comp (tendsto_nhdsWithin_mono_right Ioi_subset_Ici_self (tendsto_qn t))
lemma telescope (F : ℕ → ℕ → ℝ) (hadd : ∀ i j k, F i j + F j k = F i k) (K i j : ℕ) (hij : i ≤ j)
    (hjK : j ≤ K) :
    ∑ k ∈ Finset.range K, (if i ≤ k ∧ k < j then F k (k + 1) else 0) = F i j := by
  have hself : ∀ i, F i i = 0 := fun i => by have := hadd i i i; linarith
  induction j, hij using Nat.le_induction with
  | base =>
    rw [hself]; exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega)]
  | succ j hij ih =>
    have e : ∀ k, (if i ≤ k ∧ k < j + 1 then F k (k + 1) else 0) =
        (if i ≤ k ∧ k < j then F k (k + 1) else 0) + (if k = j then F j (j + 1) else 0) := by
      intro k
      by_cases h1 : k = j
      · subst h1; simp [hij]
      · by_cases h2 : i ≤ k ∧ k < j
        · rw [if_pos ⟨h2.1, by omega⟩, if_pos h2, if_neg h1]; ring
        · rw [if_neg (by omega), if_neg h2, if_neg h1]; ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ih (by omega),
      Finset.sum_ite_eq' (Finset.range K) j, if_pos (Finset.mem_range.2 (by omega)), hadd]
lemma clip_eq {K x : ℝ} (h : |x| ≤ K) : max (-K) (min K x) = x := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]
lemma abs_clip_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |max (-K) (min K x)| ≤ K := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)
theorem opt_stop {L : Measure (ℚ≥0 → E d)} [IsFiniteMeasure L] (hgood : ∀ᵐ π ∂L, π ∈ Good)
    {f : (E d) → ℝ} (hf : Continuous f) {G : ℝ≥0 × (E d) → ℝ} (hG : Measurable G) {B C : ℝ}
    (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C) (hmp : MPf L Rp f G)
    {ρ1 ρ2 : (ℚ≥0 → E d) → ℝ≥0} (h1 : IsRule ρ1) (h2 : IsRule ρ2) (h12 : ∀ π, ρ1 π ≤ ρ2 π)
    {T : ℝ≥0} (h2T : ∀ π, ρ2 π ≤ T)
    {Z : (ℚ≥0 → E d) → ℝ} (hZm : Measurable Z) {K : ℝ} (hZK : ∀ π, |Z π| ≤ K)
    (hZad : ∀ t : ℝ≥0, ∃ V : (ℚ≥0 → E d) → ℝ, Measurable V ∧
      ∀ π ∈ Good, ρ1 π < t → Z π = V (st t π)) :
    ∫ π, Z π * mpInc f G Rp (ρ1 π) (ρ2 π) π ∂L = 0 := by
  have hX := measurable_Rp (d := d)
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hZK (fun _ => 0))
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hfB 0)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hGC (0, 0))
  have hint : ∀ (α β : (ℚ≥0 → E d) → ℝ≥0) (W : (ℚ≥0 → E d) → ℝ), Measurable α → Measurable β →
      Measurable W → (∀ π, |W π| ≤ K) → (∀ π, α π ≤ β π) → (∀ π, β π ≤ T + 1) →
      Integrable (fun π => W π * mpInc f G Rp (α π) (β π) π) L := by
    intro α β W hα hβ hW hWK hαβ hβT
    refine Integrable.of_bound ((hW.mul (measurable_mpInc_var hX hf hG hGC hα hβ)).aestronglyMeasurable)
      (K * (B + B + C * (T + 1))) (ae_of_all _ fun π => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hWK π) ((abs_mpInc_le hfB hGC (hαβ π) π).trans ?_) (abs_nonneg _) hK0
    have : ((β π : ℝ≥0) : ℝ) - α π ≤ (T : ℝ) + 1 := by
      have := NNReal.coe_le_coe.2 (hβT π); push_cast at this; linarith [(α π).2]
    nlinarith
  have hstep : ∀ n : ℕ, ∫ π, Z π * mpInc f G Rp (qn n (ρ1 π)) (qn n (ρ2 π)) π ∂L = 0 := by
    intro n
    set Kn := ⌊(T : ℝ) * 2 ^ n⌋₊ + 1
    set ii : (ℚ≥0 → E d) → ℕ := fun π => ⌊(ρ1 π : ℝ) * 2 ^ n⌋₊ + 1
    set jj : (ℚ≥0 → E d) → ℕ := fun π => ⌊(ρ2 π : ℝ) * 2 ^ n⌋₊ + 1
    have hij : ∀ π, ii π ≤ jj π := fun π => by
      simp only [ii, jj]; gcongr; exact_mod_cast h12 π
    have hjK : ∀ π, jj π ≤ Kn := fun π => by
      simp only [jj, Kn]; gcongr; exact_mod_cast h2T π
    set inc : ℕ → (ℚ≥0 → E d) → ℝ := fun k π => mpInc f G Rp (tg n k) (tg n (k + 1)) π
    have hsum : ∀ π, mpInc f G Rp (qn n (ρ1 π)) (qn n (ρ2 π)) π =
        ∑ k ∈ Finset.range Kn, (if ii π ≤ k ∧ k < jj π then inc k π else 0) := by
      intro π
      rw [qn_eq_tg, qn_eq_tg]
      exact (telescope (fun a b => mpInc f G Rp (tg n a) (tg n b) π)
        (fun a b c => mpInc_add hX hG hGC _ _ _ π) Kn (ii π) (jj π) (hij π) (hjK π)).symm
    have hinc_m : ∀ k, Measurable (inc k) := fun k => measurable_mpInc hX hf hG _ _
    have hmeas_ii : ∀ k, MeasurableSet {π : ℚ≥0 → E d | ii π ≤ k ∧ k < jj π} := by
      intro k
      have e : {π : ℚ≥0 → E d | ii π ≤ k ∧ k < jj π} = {π | ρ1 π < tg n k} ∩ {π | tg n k ≤ ρ2 π} := by
        ext π; simp only [mem_ofPred_eq, mem_inter_iff, ii, jj, le_iff_lt_tg, lt_iff_tg_le]
      rw [e]
      exact (measurableSet_lt h1.meas measurable_const).inter (measurableSet_le measurable_const h2.meas)
    have hterm : ∀ k, ∫ π, Z π * (if ii π ≤ k ∧ k < jj π then inc k π else 0) ∂L = 0 := by
      intro k
      obtain ⟨V, hVm, hV⟩ := hZad (tg n k)
      set U : (ℚ≥0 → E d) → ℝ := fun π' =>
        if ρ1 π' < tg n k ∧ ¬ ρ2 π' < tg n k then max (-K) (min K (V π')) else 0
      have hUm : Measurable U := by
        refine Measurable.ite ((measurableSet_lt h1.meas measurable_const).inter
          (measurableSet_lt h2.meas measurable_const).compl) ?_ measurable_const
        exact measurable_const.max (measurable_const.min hVm)
      have hUK : ∀ π', |U π'| ≤ K := fun π' => by
        simp only [U]; split_ifs
        · exact abs_clip_le hK0 _
        · simpa using hK0
      have hae : (fun π => Z π * (if ii π ≤ k ∧ k < jj π then inc k π else 0)) =ᵐ[L]
          fun π => U (st (tg n k) π) * inc k π := by
        filter_upwards [hgood] with π hπ
        have c1 : ii π ≤ k ↔ ρ1 (st (tg n k) π) < tg n k := by
          rw [h1.lt_iff hπ]; exact le_iff_lt_tg n k _
        have c2 : k < jj π ↔ ¬ ρ2 (st (tg n k) π) < tg n k := by
          rw [h2.lt_iff hπ, not_lt]; exact lt_iff_tg_le n k _
        simp only [U]
        by_cases hc : ii π ≤ k ∧ k < jj π
        · rw [if_pos hc, if_pos ⟨c1.1 hc.1, c2.1 hc.2⟩, ← hV π hπ ((h1.lt_iff hπ _).1 (c1.1 hc.1)),
            clip_eq (hZK π)]
        · rw [if_neg hc, if_neg (fun h => hc ⟨c1.2 h.1, c2.2 h.2⟩)]; ring
      rw [integral_congr_ae hae]
      exact hist_general hX hf hG hfB hGC hmp (by simp [tg]; gcongr; simp)
        ((hUm.comp (measurable_st_Fil (tg n k))).stronglyMeasurable) (fun π => hUK _)
    simp_rw [hsum, Finset.mul_sum]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun k _ => hterm k
    · intro k _
      refine Integrable.of_bound ((hZm.mul (Measurable.ite (hmeas_ii k) (hinc_m k) measurable_const)
        ).aestronglyMeasurable) (K * (B + B + C * (tg n (k + 1) - tg n k))) (ae_of_all _ fun π => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hZK π) ?_ (abs_nonneg _) hK0
      split_ifs
      · exact abs_mpInc_le hfB hGC (by simp [tg]; gcongr; simp) π
      · have : (0:ℝ) ≤ ((tg n (k + 1) : ℝ≥0) : ℝ) - tg n k := by
          have : tg n k ≤ tg n (k + 1) := by simp [tg]; gcongr; simp
          have := NNReal.coe_le_coe.2 this; linarith
        simp; positivity
  have hqT : ∀ n π, qn n (ρ2 π) ≤ T + 1 := by
    intro n π
    rw [← NNReal.coe_le_coe]
    have := qn_le n (ρ2 π)
    have h2 : ((ρ2 π : ℝ≥0) : ℝ) ≤ T := by exact_mod_cast h2T π
    have h3 : (1 : ℝ) / 2 ^ n ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    push_cast; linarith
  have hqm : ∀ n (ρ : (ℚ≥0 → E d) → ℝ≥0), Measurable ρ →
      Measurable (fun π => ((qn n (ρ π) : ℚ≥0) : ℝ≥0)) := fun n ρ hρ => (measurable_qn n).comp hρ
  have hbd : ∀ n π, |mpInc f G Rp (qn n (ρ1 π)) (qn n (ρ2 π)) π| ≤ B + B + C * (T + 1) := by
    intro n π
    refine (abs_mpInc_le hfB hGC (qn_mono n (h12 π)) π).trans ?_
    have h3 := NNReal.coe_le_coe.2 (hqT n π)
    have h4 := (qn n (ρ1 π) : ℝ≥0).2
    push_cast at h3
    nlinarith
  have hlim := tendsto_integral_of_dominated_convergence (μ := L)
    (F := fun n π => Z π * mpInc f G Rp (qn n (ρ1 π)) (qn n (ρ2 π)) π)
    (f := fun π => Z π * mpInc f G Rp (ρ1 π) (ρ2 π) π)
    (fun _ => K * (B + B + C * (T + 1)))
    (fun n => (hZm.mul (measurable_mpInc_var hX hf hG hGC (hqm n ρ1 h1.meas)
      (hqm n ρ2 h2.meas))).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun π => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hZK π) (hbd n π) (abs_nonneg _) hK0)
    (by
      filter_upwards [hgood] with π hπ
      refine Tendsto.const_mul _ ?_
      simp_rw [mpInc_eq hX hG hGC]
      have hc := continuous_PI0 hX hG hGC π
      refine ((((hf.tendsto _).comp (tendsto_R_qn hπ _)).sub ((hf.tendsto _).comp
        (tendsto_R_qn hπ _))).sub (((hc.tendsto _).comp ?_).sub ((hc.tendsto _).comp ?_)))
      · exact (tendsto_qn _).mono_right nhdsWithin_le_nhds
      · exact (tendsto_qn _).mono_right nhdsWithin_le_nhds)
  simp only [hstep] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def Sig (s : ℝ≥0) : MeasurableSpace (ℚ≥0 → E d) :=
  ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ s), MeasurableSpace.comap (fun π : ℚ≥0 → E d => π q) inferInstance
lemma Sig_le (s : ℝ≥0) : Sig (d := d) s ≤ MeasurableSpace.pi :=
  iSup_le fun (q : ℚ≥0) => iSup_le fun _ => (measurable_pi_apply q).comap_le
lemma measurable_Sig_eval {s : ℝ≥0} {q : ℚ≥0} (hq : (q : ℝ≥0) ≤ s) :
    Measurable[Sig s] (fun π : ℚ≥0 → E d => π q) := fun A hA =>
  le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ s) =>
    MeasurableSpace.comap (fun π : ℚ≥0 → E d => π q) inferInstance) q hq _ ⟨A, hA, rfl⟩
noncomputable def bs (d : ℕ) : ℕ → Set (E d) :=
  (((TopologicalSpace.countable_countableBasis (E d)).insert univ).exists_eq_range
    (insert_nonempty _ _)).choose
lemma range_bs : range (bs d) = insert univ (TopologicalSpace.countableBasis (E d)) :=
  ((((TopologicalSpace.countable_countableBasis (E d)).insert univ).exists_eq_range
    (insert_nonempty _ _)).choose_spec).symm
lemma isOpen_bs (j : ℕ) : IsOpen (bs d j) := by
  have : bs d j ∈ range (bs d) := ⟨j, rfl⟩
  rw [range_bs] at this
  rcases this with h | h
  · rw [h]; exact isOpen_univ
  · exact TopologicalSpace.isOpen_of_mem_countableBasis h
lemma borel_eq_bs : (inferInstance : MeasurableSpace (E d)) = MeasurableSpace.generateFrom (range (bs d)) := by
  rw [BorelSpace.measurable_eq (α := E d)]
  refine borel_eq_generateFrom_of_subbasis ?_
  rw [range_bs, generateFrom_insert_univ]
  exact (TopologicalSpace.isBasis_countableBasis (E d)).eq_generateFrom
abbrev CI := Σ n : ℕ, (Fin n → ℚ≥0) × (Fin n → ℕ)
def cylr (c : CI) : Set (ℚ≥0 → E d) := {π | ∀ i, π (c.2.1 i) ∈ bs d (c.2.2 i)}
lemma measurableSet_cyl (c : CI) : MeasurableSet (cylr (d := d) c) := by
  have : cylr (d := d) c = ⋂ i, (fun π : ℚ≥0 → E d => π (c.2.1 i)) ⁻¹' bs d (c.2.2 i) := by
    ext π; simp [cylr]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (isOpen_bs _).measurableSet
def cylS (s : ℝ≥0) : Set (Set (ℚ≥0 → E d)) :=
  {A | ∃ c : CI, (∀ i, ((c.2.1 i : ℚ≥0) : ℝ≥0) ≤ s) ∧ A = cylr c}
lemma isPiSystem_cylS (s : ℝ≥0) : IsPiSystem (cylS (d := d) s) := by
  rintro A ⟨⟨n, q, j⟩, hq, rfl⟩ B ⟨⟨m, q', j'⟩, hq', rfl⟩ -
  refine ⟨⟨n + m, Fin.append q q', Fin.append j j'⟩, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hq i
    · simpa using hq' i
  · ext π
    simp only [cylr, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using h1 i
      · simpa using h2 i
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i), fun i => by simpa using h (Fin.natAdd n i)⟩
lemma Sig_eq_generateFrom (s : ℝ≥0) : Sig (d := d) s = MeasurableSpace.generateFrom (cylS s) := by
  apply le_antisymm
  · refine iSup₂_le fun q hq => ?_
    rw [borel_eq_bs, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨U, ⟨j, rfl⟩, rfl⟩
    refine ⟨⟨1, fun _ => q, fun _ => j⟩, fun _ => hq, ?_⟩
    ext π; simp [cylr]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨n, q, j⟩, hq, rfl⟩
    have : cylr (d := d) ⟨n, q, j⟩ = ⋂ i, (fun π : ℚ≥0 → E d => π (q i)) ⁻¹' bs d (j i) := by
      ext π; simp [cylr]
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_Sig_eval (hq i) (isOpen_bs _).measurableSet
section abstract
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
lemma setIntegral_zero_of_piSystem {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {C : Set (Set Ω)}
    (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) {g : Ω → ℝ}
    (hg : Integrable g P) (htot : ∫ w, g w ∂P = 0) (hC : ∀ A ∈ C, ∫ w in A, g w ∂P = 0) :
    ∀ A, MeasurableSet[m] A → ∫ w in A, g w ∂P = 0 := by
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ w in A, g w ∂P = 0)
    hgen hpi (by simp) (fun A hA => hC A hA) ?_ ?_ A hA
  · intro B hB hB0
    rw [setIntegral_compl (hm _ hB) hg, htot, hB0, sub_zero]
  · intro F hdisj hFm hF0
    rw [integral_iUnion (fun i => hm _ (hFm i)) hdisj hg.integrableOn]
    simp [hF0]
lemma integral_mul_zero_of_setIntegral {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {g : Ω → ℝ}
    (hg : Integrable g P) (h : ∀ A, MeasurableSet[m] A → ∫ w in A, g w ∂P = 0)
    {W : Ω → ℝ} (hW : StronglyMeasurable[m] W) {K : ℝ} (hK : ∀ w, |W w| ≤ K) :
    ∫ w, W w * g w ∂P = 0 := by
  have : SigmaFinite (P.trim hm) := inferInstance
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[g | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hg (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => ?_) aestronglyMeasurable_zero
    rw [h A hA]; simp
  have hWm : Measurable[mΩ] W := (hW.mono hm).measurable
  have hWi : Integrable (W * g) P := by
    refine Integrable.mono' (hg.norm.const_mul K) ((hWm.aestronglyMeasurable (μ := P)).mul hg.1)
      (ae_of_all _ fun w => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK w) (abs_nonneg _)
  have h1 := condExp_mul_of_stronglyMeasurable_left hW hWi hg
  calc ∫ w, W w * g w ∂P
      = ∫ w, (P[W * g | m]) w ∂P := (integral_condExp hm).symm
    _ = ∫ w, (W * P[g | m]) w ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [h0] with w hw
        simp [← hw]
end abstract
lemma qn_succ_le (n : ℕ) (t : ℝ≥0) : ((qn (n + 1) t : ℚ≥0) : ℝ≥0) ≤ ((qn n t : ℚ≥0) : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, qn_coe, qn_coe, pow_succ]
  set x : ℝ := (t : ℝ) * 2 ^ n
  have hx : 0 ≤ x := by positivity
  have e : (t : ℝ) * (2 ^ n * 2) = 2 * x := by simp only [x]; ring
  rw [e]
  have h1 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * ⌊x⌋₊ + 1 := by
    have h2 : 2 * x < 2 * ⌊x⌋₊ + 2 := by have := Nat.lt_floor_add_one x; linarith
    have h3 : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; linarith
    have : ⌊2 * x⌋₊ ≤ 2 * ⌊x⌋₊ + 1 := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n]
lemma qn_anti {n m : ℕ} (h : n ≤ m) (t : ℝ≥0) : ((qn m t : ℚ≥0) : ℝ≥0) ≤ ((qn n t : ℚ≥0) : ℝ≥0) := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (qn_succ_le m t).trans ih
section mpc
variable {L : Measure (ℚ≥0 → E d)} [IsFiniteMeasure L] {f : (E d) → ℝ} {Gf : ℝ≥0 × (E d) → ℝ}
def MPc1 (L : Measure (ℚ≥0 → E d)) (f : (E d) → ℝ) (Gf : ℝ≥0 × (E d) → ℝ) : Prop :=
  ∀ (s t : ℚ≥0) (c : CI), s ≤ t → (∀ i, c.2.1 i ≤ s) →
    ∫ π, (cylr c).indicator 1 π * mpInc f Gf Rp (s : ℝ≥0) (t : ℝ≥0) π ∂L = 0
lemma tendsto_mpInc_qn (hG : Measurable Gf) {C : ℝ} (hGC : ∀ z, |Gf z| ≤ C) (hf : Continuous f)
    {π : ℚ≥0 → E d} (hπ : π ∈ Good) (s t : ℝ≥0) :
    Tendsto (fun n => mpInc f Gf Rp (qn n s) (qn n t) π) atTop (𝓝 (mpInc f Gf Rp s t π)) := by
  have hX := measurable_Rp (d := d)
  simp_rw [mpInc_eq hX hG hGC]
  have hc := continuous_PI0 hX hG hGC π
  exact (((hf.tendsto _).comp (tendsto_R_qn hπ _)).sub ((hf.tendsto _).comp
    (tendsto_R_qn hπ _))).sub (((hc.tendsto _).comp ((tendsto_qn _).mono_right nhdsWithin_le_nhds)).sub
    ((hc.tendsto _).comp ((tendsto_qn _).mono_right nhdsWithin_le_nhds)))
lemma mpc1_of_mpf (hgood : ∀ᵐ π ∂L, π ∈ Good) (hf : Continuous f) (hG : Measurable Gf) {B C : ℝ}
    (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |Gf z| ≤ C) (hmp : MPf L Rp f Gf) : MPc1 L f Gf := by
  intro s t c hst hc
  have hX := measurable_Rp (d := d)
  set A : Set (ℚ≥0 → E d) := {π | ∀ i, Rp (c.2.1 i : ℝ≥0) π ∈ bs d (c.2.2 i)}
  have hA : MeasurableSet[Fil Rp (s : ℝ≥0)] A := by
    have : A = ⋂ i, Rp (c.2.1 i : ℝ≥0) ⁻¹' bs d (c.2.2 i) := by ext π; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Fil _ (by exact_mod_cast hc i)
      (isOpen_bs _).measurableSet
  have hae : (fun π => (cylr c).indicator 1 π * mpInc f Gf Rp (s : ℝ≥0) (t : ℝ≥0) π) =ᵐ[L]
      A.indicator (fun π => mpInc f Gf Rp (s : ℝ≥0) (t : ℝ≥0) π) := by
    filter_upwards [hgood] with π hπ
    have : π ∈ cylr c ↔ π ∈ A := by simp [cylr, A, Rp, R_rat hπ]
    by_cases h : π ∈ A
    · rw [indicator_of_mem (this.2 h), indicator_of_mem h]; simp
    · rw [indicator_of_notMem (fun h' => h (this.1 h')), indicator_of_notMem h]; simp
  rw [integral_congr_ae hae, integral_indicator (Fil_le hX _ _ hA)]
  exact setIntegral_mpInc hX hf hG hfB hGC hmp (by exact_mod_cast hst) A hA
lemma mpf_of_mpc1 (hgood : ∀ᵐ π ∂L, π ∈ Good) (hf : Continuous f) (hG : Measurable Gf) {B C : ℝ}
    (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |Gf z| ≤ C) (h : MPc1 L f Gf) : MPf L Rp f Gf := by
  have hX := measurable_Rp (d := d)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hfB 0)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hGC (0, 0))
  have h1 : ∀ s t : ℚ≥0, s ≤ t → ∀ A, MeasurableSet[Sig (s : ℝ≥0)] A →
      ∫ π in A, mpInc f Gf Rp (s : ℝ≥0) (t : ℝ≥0) π ∂L = 0 := by
    intro s t hst
    have hint := integrable_mpInc (P := L) hX hf hG hfB hGC (show (s : ℝ≥0) ≤ t by exact_mod_cast hst)
    have hcyl : ∀ c : CI, (∀ i, c.2.1 i ≤ s) →
        ∫ π in cylr c, mpInc f Gf Rp (s : ℝ≥0) (t : ℝ≥0) π ∂L = 0 := by
      intro c hc
      rw [← integral_indicator (measurableSet_cyl c), ← h s t c hst hc]
      congr 1; funext π
      by_cases hπ : π ∈ cylr c
      · simp [indicator_of_mem hπ]
      · simp [indicator_of_notMem hπ]
    refine setIntegral_zero_of_piSystem (Sig_le _) (Sig_eq_generateFrom _) (isPiSystem_cylS _) hint ?_ ?_
    · have := hcyl ⟨0, Fin.elim0, Fin.elim0⟩ (fun i => i.elim0)
      have e : cylr (d := d) ⟨0, Fin.elim0, Fin.elim0⟩ = univ := by ext π; simp [cylr]
      rwa [e, setIntegral_univ] at this
    · rintro _ ⟨c, hc, rfl⟩
      exact hcyl c fun i => by exact_mod_cast hc i
  intro s t hst n r hr hh
  set W : (ℚ≥0 → E d) → ℝ := fun π => ∏ i, hh i (Rp (r i) π)
  have hWK : ∀ π, |W π| ≤ ∏ i, ‖hh i‖ := fun π => by
    simp only [W, Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      fun i _ => (Real.norm_eq_abs _).symm ▸ (hh i).norm_coe_le_norm _
  have hWm : Measurable W := Finset.measurable_prod _ fun i _ =>
    (hh i).continuous.measurable.comp (measurable_Rp_apply _)
  have hstep : ∀ m : ℕ, ∫ π, W π * mpInc f Gf Rp (qn m s) (qn m t) π ∂L = 0 := by
    intro m
    set Wm : (ℚ≥0 → E d) → ℝ := fun π => ∏ i, hh i (limUnder atTop (fun k => π (qn (k + m) (r i))))
    have hWmS : StronglyMeasurable[Sig ((qn m s : ℚ≥0) : ℝ≥0)] Wm := by
      have hlim : ∀ i, StronglyMeasurable[Sig ((qn m s : ℚ≥0) : ℝ≥0)]
          (fun π : ℚ≥0 → E d => limUnder atTop (fun k => π (qn (k + m) (r i)))) := by
        intro i
        let _ : MeasurableSpace (ℚ≥0 → E d) := Sig ((qn m s : ℚ≥0) : ℝ≥0)
        refine StronglyMeasurable.limUnder fun k => ?_
        refine Measurable.stronglyMeasurable (measurable_Sig_eval ?_)
        exact (qn_mono _ (hr i)).trans (qn_anti (by omega) s)
      let _ : MeasurableSpace (ℚ≥0 → E d) := Sig ((qn m s : ℚ≥0) : ℝ≥0)
      refine Measurable.stronglyMeasurable ?_
      exact Finset.measurable_prod _ fun i _ => (hh i).continuous.measurable.comp (hlim i).measurable
    have hae : (fun π => W π * mpInc f Gf Rp (qn m s) (qn m t) π) =ᵐ[L]
        fun π => Wm π * mpInc f Gf Rp (qn m s) (qn m t) π := by
      filter_upwards [hgood] with π hπ
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      exact (((tendsto_R hπ (r i)).comp (tendsto_add_atTop_nat m)).limUnder_eq).symm
    rw [integral_congr_ae hae]
    refine integral_mul_zero_of_setIntegral (K := ∏ i, ‖hh i‖) (Sig_le _)
      (integrable_mpInc hX hf hG hfB hGC (qn_mono m hst)) ?_ hWmS (fun π => ?_)
    · intro A hA
      exact h1 (qn m s) (qn m t) (by exact_mod_cast qn_mono m hst) A hA
    · simp only [Wm, Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        fun i _ => (Real.norm_eq_abs _).symm ▸ (hh i).norm_coe_le_norm _
  have hlim := tendsto_integral_of_dominated_convergence (μ := L)
    (F := fun m π => W π * mpInc f Gf Rp (qn m s) (qn m t) π)
    (f := fun π => W π * mpInc f Gf Rp s t π)
    (fun _ => (∏ i, ‖hh i‖) * (B + B + C * (t + 1)))
    (fun m => (hWm.mul (measurable_mpInc hX hf hG _ _)).aestronglyMeasurable)
    (integrable_const _)
    (fun m => ae_of_all _ fun π => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hWK π) ((abs_mpInc_le hfB hGC (qn_mono m hst) π).trans ?_) (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have h3 := qn_le m t
      have h4 := ((qn m s : ℚ≥0) : ℝ≥0).2
      have h5 : (1 : ℝ) / 2 ^ m ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      nlinarith)
    (by
      filter_upwards [hgood] with π hπ
      exact (tendsto_mpInc_qn hG hGC hf hπ s t).const_mul _)
  simp only [hstep] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← this]
  congr 1; funext π
  simp only [W, mpInc, PI, Rp]
  ring
end mpc
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff
namespace LevyJL
variable {d : ℕ}
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)
lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity
noncomputable abbrev eb (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
noncomputable def p2 (u : EuclideanSpace ℝ (Fin d) → ℝ) (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y w) x v
structure C2Bnd (u : EuclideanSpace ℝ (Fin d) → ℝ) (A0 A1 A2 : ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  b0 : ∀ x, |u x| ≤ A0
  b1 : ∀ x, ‖fderiv ℝ u x‖ ≤ A1
  b2 : ∀ x i j, |p2 u x (eb i) (eb j)| ≤ A2
  a2 : 0 ≤ A2
lemma diff_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ u :=
  hu.differentiable (by norm_num)
lemma diff1_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
lemma diffw_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun y => fderiv ℝ u y w) :=
  fun y => ((diff1_of_c2 hu) y).clm_apply (differentiableAt_const w)
lemma vec_expand (v : EuclideanSpace ℝ (Fin d)) : v = ∑ i, v i • eb i := by
  ext k; simp [eb, Pi.single_apply]
lemma d2_expand {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 u x v w = ∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j) := by
  have hw : (fun y => fderiv ℝ u y w) = fun y => ∑ j, w j * fderiv ℝ u y (eb j) := by
    ext y
    conv_lhs => rw [vec_expand w]
    simp [map_sum, map_smul]
  have h1 : fderiv ℝ (fun y => ∑ j, w j * fderiv ℝ u y (eb j)) x =
      ∑ j, w j • fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x := by
    rw [fderiv_fun_sum (fun j _ => ((diffw_of_c2 hu (eb j)) x).const_mul (w j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul ((diffw_of_c2 hu (eb j)) x)]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x v =
      ∑ i, v i * fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb i) := by
    intro j
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  unfold p2
  rw [hw, h1]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ d * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = _ := by simp
namespace C2Bnd
variable {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}
lemma diff (h : C2Bnd u A0 A1 A2) : Differentiable ℝ u := diff_of_c2 h.cd
lemma A0_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A0 := (abs_nonneg _).trans (h.b0 0)
lemma A1_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A1 := (norm_nonneg _).trans (h.b1 0)
lemma p2_bound (h : C2Bnd u A0 A1 A2) (x v w : EuclideanSpace ℝ (Fin d)) :
    |p2 u x v w| ≤ (d : ℝ) ^ 2 * A2 * ‖v‖ * ‖w‖ := by
  rw [d2_expand h.cd]
  have hA2 : ∀ i j, 0 ≤ A2 := fun i j => (abs_nonneg _).trans (h.b2 0 i j)
  calc |∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j)| ≤ ∑ i, ∑ j, |v i| * |w j| * A2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h.b2 x i j) (by positivity)
    _ = (∑ i, |v i|) * (∑ j, |w j|) * A2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (d * ‖v‖) * (d * ‖w‖) * A2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        · have := hA2 ⟨0, hd⟩ ⟨0, hd⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_le v) (sum_abs_le w)
            (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)) this
    _ = _ := by ring
lemma A2'_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ (d : ℝ) ^ 2 * A2 := by
  have := h.a2; positivity
lemma taylor (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2 := by
  set K := (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2
  have hK : 0 ≤ K := mul_nonneg h.A2'_nonneg (sq_nonneg _)
  have du := h.diff
  have dq := diffw_of_c2 h.cd y
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • y) y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y)) (fderiv ℝ u (x + s • y) y) s :=
    fun s => (du (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • y) y) (p2 u (x + s • y) y y) s :=
    fun s => by
      have := (dq (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hb : ∀ s : ℝ, ‖p2 u (x + s • y) y y‖ ≤ K := fun s => by
    rw [Real.norm_eq_abs]; have := h.p2_bound (x + s • y) y y
    calc _ ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ * ‖y‖ := this
      _ = K := by ring
  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + s • y) y - fderiv ℝ u (x + (0 : ℝ) • y) y‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hψ1 s).hasDerivWithinAt)
      (fun s _ => hb s)
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y)
      (fderiv ℝ u (x + s • y) y - fderiv ℝ u x y) s := fun s => by
    have := (hψ s).fun_sub ((hasDerivAt_id s).mul_const (fderiv ℝ u x y))
    simpa using this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y) (C := K)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Set.Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero] at this
      calc _ ≤ K * s := this
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2.le hK
        _ = K := mul_one K) 1 (by simp)
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |u (x + y) - fderiv ℝ u x y - u x| := by ring_nf
    _ ≤ K := step2
lemma jump_bound (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hr := norm_nonneg y
  unfold wt
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have hw0 : 0 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    have t2 : |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| ≤ A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith)) hw0
    calc _ ≤ |u (x + y) - u x - fderiv ℝ u x y| + |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| :=
          abs_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * A2 * (2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) + A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
          gcongr
          exact t1.trans (mul_le_mul_of_nonneg_left hw hA2)
      _ ≤ _ := by nlinarith
  · have hw : (1 : ℝ) / 2 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |u (x + y)| + |u x| + |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| := by
          have := abs_sub (u (x + y) - u x) (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
          have := abs_sub (u (x + y)) (u x)
          linarith
      _ ≤ A0 + A0 + A1 := by gcongr <;> [exact h.b0 _; exact h.b0 _]
      _ ≤ _ := by nlinarith
end C2Bnd
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff
namespace LevyJL
variable {d : ℕ}
lemma C2Bnd_of_cs {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A0 A1 A2, C2Bnd f A0 A1 A2 := by
  obtain ⟨B0, hB0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hij : ∀ i j : Fin d, ∃ B, ∀ x, ‖p2 f x (eb i) (eb j)‖ ≤ B := fun i j => by
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc : Continuous (fun x => p2 f x (eb i) (eb j)) :=
      (hq.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => p2 f x (eb i) (eb j)) :=
      (hfc.fderiv_apply (𝕜 := ℝ) (eb j)).fderiv_apply (𝕜 := ℝ) (eb i)
    exact hs.exists_bound_of_continuous hc
  choose B hB using hij
  refine ⟨B0, B1, ∑ i, ∑ j, max (B i j) 0, ⟨hf.of_le (by norm_cast), fun x => ?_, fun x => hB1 x,
    fun x i j => ?_, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _⟩⟩
  · rw [← Real.norm_eq_abs]; exact hB0 x
  · rw [← Real.norm_eq_abs]
    refine (hB i j x).trans ((le_max_left _ (0:ℝ)).trans ?_)
    calc max (B i j) 0 ≤ ∑ j', max (B i j') 0 :=
          Finset.single_le_sum (f := fun j' => max (B i j') 0) (fun j' _ => le_max_right _ _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', max (B i' j') 0 := Finset.single_le_sum (f := fun i' => ∑ j', max (B i' j') 0)
          (fun i' _ => Finset.sum_nonneg fun j' _ => le_max_right _ _) (Finset.mem_univ i)
noncomputable def Lop
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  EthierKurtz.levyTypeOperator a b ν f z.1 z.2
noncomputable def jint (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)
lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2
section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
lemma Lop_bound_C2 {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd f A0 A1 A2) :
    ∀ z, |Lop a b ν f z| ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hA1 := h.A1_nonneg
  have hA2 := h.a2
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hCj : 0 ≤ Cj := by have := h.A0_nonneg; positivity
  intro z
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have hjump : |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| ≤ Cj * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite (z.1, z.2)).const_mul Cj)
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; have := h.jump_bound z.2 y; unfold wt at this; exact this
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hCj
      have := hMν (z.1, z.2); rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hdiff : |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
      ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((coord_le _ i j).trans (hM _).1) (h.b2 z.2 i j) (abs_nonneg _) hM0
  have hdrift : |fderiv ℝ f z.2 (b (z.1, z.2))| ≤ A1 * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z.2).le_opNorm _).trans (mul_le_mul (h.b1 _) (hM _).2 (norm_nonneg _) hA1)
  calc _ ≤ |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
        + |fderiv ℝ f z.2 (b (z.1, z.2))|
        + |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| := by
          refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
lemma Lop_bound (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |Lop a b ν f z| ≤ C := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs hf hfc
  have hb := Lop_bound_C2 (a := a) (b := b) hM hfinite hMν h
  exact ⟨_, (abs_nonneg _).trans (hb (0, 0)), hb⟩
noncomputable def wk (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞))
lemma wk_apply (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    wk ν z s = ENNReal.ofReal (∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) := by
  rw [wk, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hfinite z).integrableOn
    (ae_of_all _ fun y => by positivity)]
  rfl
lemma measurable_Lop (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (Lop a b ν f) := by
  let κ : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨wk ν, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [wk_apply hfinite _ hs]
      exact ENNReal.measurable_ofReal.comp (hsetwise s hs).1⟩
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨ENNReal.ofReal Mν, ENNReal.ofReal_lt_top, fun z => by
    show wk ν z Set.univ ≤ _
    rw [wk_apply hfinite z MeasurableSet.univ]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMν z))⟩⟩
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set φ : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => jint f p.1.2 p.2 / wt p.2
  have hφ : StronglyMeasurable φ := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.div ?_ ?_
    · unfold jint
      refine Continuous.measurable ?_
      refine ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).sub ?_
      refine Continuous.div ?_ (by fun_prop) (fun p => by positivity)
      exact (hD1.comp (by fun_prop)).clm_apply (by fun_prop)
    · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
  have hJ : Measurable (fun z => ∫ y, φ (z, y) ∂(κ z)) :=
    (hφ.integral_kernel_prod_right').measurable
  have hJeq : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), ∫ y, φ (z, y) ∂(κ z) =
      ∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2)) := by
    intro z
    show ∫ y, φ (z, y) ∂(wk ν z) = _
    rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [φ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [jint]
    · have : wt y ≠ 0 := by unfold wt; positivity
      unfold jint
      field_simp
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp ((hD1.measurable.comp measurable_snd).prodMk hb)
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, φ (z, y) ∂(κ z) := by
    funext z
    rw [hJeq]; rfl
  rw [e]
  refine ((measurable_const.mul ?_).add hDb).add hJ
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (hcoord i j).mul (hD2 _ _)
end
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def Reg (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) : Prop :=
  Measurable a ∧ Measurable b ∧ (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) ∧
    (∀ z, Integrable (fun y : E d => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) ∧
    (∀ Γ : Set (E d), MeasurableSet Γ →
      Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
section reg
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
lemma Reg.shift (h : Reg a b ν) (s : ℝ≥0) :
    Reg (fun z => a (z.1 + s, z.2)) (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) := by
  obtain ⟨ha, hb, ⟨M, hM⟩, hi, hs⟩ := h
  have hm : Measurable (fun z : ℝ≥0 × (E d) => (z.1 + s, z.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  refine ⟨ha.comp hm, hb.comp hm, ⟨M, fun z => hM _⟩, fun z => hi _, fun Γ hΓ => ?_⟩
  obtain ⟨h1, M', hM'⟩ := hs Γ hΓ
  exact ⟨h1.comp hm, M', fun z => hM' _⟩
lemma Reg.meas (h : Reg a b ν) {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) : Measurable (Lop a b ν f) :=
  measurable_Lop h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hf
lemma Reg.bound (h : Reg a b ν) {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |Lop a b ν f z| ≤ C :=
  Lop_bound h.2.2.1 h.2.2.2.1 h.2.2.2.2 hf hfc
end reg
lemma solves_iff {Ω : Type*} [MeasurableSpace Ω]
    {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
    {ν : ℝ≥0 × (E d) → Measure (E d)} {μ : Measure (E d)} {P : Measure Ω}
    {X : ℝ≥0 → Ω → E d} :
    EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X ↔
      Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) ∧ P.map (X 0) = μ ∧
        ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf P X f (Lop a b ν f) :=
  Iff.rfl
lemma bound_of_cs {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  exact ⟨B, fun x => by rw [← Real.norm_eq_abs]; exact hB x⟩
abbrev JY (d : ℕ) := ℝ × (Fin d → ℝ) × (Fin d → Fin d → ℝ)
noncomputable def jet (f : (E d) → ℝ) (x : E d) : JY d :=
  (f x, fun i => fderiv ℝ f x (eb i), fun i j => p2 f x (eb i) (eb j))
lemma continuous_jet {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (jet f) := by
  refine hf.continuous.prodMk ((continuous_pi fun i => ?_).prodMk
    (continuous_pi fun i => continuous_pi fun j => ?_))
  · exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  · have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hq.continuous_fderiv (by simp)).clm_apply continuous_const
def CS (d N : ℕ) : Set ((E d) → ℝ) := {f | ContDiff ℝ ∞ f ∧ ∀ x : E d, (N : ℝ) ≤ ‖x‖ → f x = 0}
lemma fderiv_out {N : ℝ} {f : (E d) → ℝ} (hf : ∀ x : E d, N ≤ ‖x‖ → f x = 0) {x : E d}
    (hx : N < ‖x‖) : fderiv ℝ f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf y (le_of_lt hy)
  rw [this.fderiv_eq]; simp
lemma jet_out {N : ℕ} {f : (E d) → ℝ} (hf : f ∈ CS d N) {x : E d} (hx : (N : ℝ) < ‖x‖) :
    jet f x = 0 := by
  have h0 : f x = 0 := hf.2 x hx.le
  have h1 : fderiv ℝ f x = 0 := fderiv_out hf.2 hx
  have h2 : ∀ w, fderiv ℝ (fun y => fderiv ℝ f y w) x = 0 := by
    intro w
    have : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      rw [fderiv_out hf.2 hy]; rfl
    rw [this.fderiv_eq]; simp
  simp only [jet, p2, h0, h1, h2]
  rfl
lemma cs_mem_CS {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ N : ℕ, f ∈ CS d N := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, hf, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hxt => ?_
  have := hR hxt
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith
lemma CS_cs {N : ℕ} {f : (E d) → ℝ} (hf : f ∈ CS d N) : ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  refine ⟨hf.1, HasCompactSupport.intro (isCompact_closedBall (0 : E d) N) fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hf.2 x hx.le
abbrev KB (d N : ℕ) := Metric.closedBall (0 : E d) ((N : ℝ) + 1)
instance (N : ℕ) : CompactSpace (KB d N) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
open Classical in
noncomputable def jetC (N : ℕ) (f : (E d) → ℝ) : C(KB d N, JY d) :=
  if h : ContDiff ℝ ∞ f then ⟨fun x => jet f x, (continuous_jet h).comp continuous_subtype_val⟩ else 0
lemma jetC_apply {N : ℕ} {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (x : KB d N) :
    jetC N f x = jet f x := by
  simp [jetC, hf]
lemma exists_FN (N : ℕ) : ∃ F : Set ((E d) → ℝ), F.Countable ∧ F ⊆ CS d N ∧
    ∀ f ∈ CS d N, ∀ ε > 0, ∃ g ∈ F, dist (jetC N f) (jetC N g) < ε := by
  have hsep : TopologicalSpace.IsSeparable (jetC (d := d) N '' CS d N) :=
    TopologicalSpace.IsSeparable.mono (TopologicalSpace.isSeparable_univ_iff.2 inferInstance)
      (subset_univ _)
  obtain ⟨t, hts, htc, hst⟩ := hsep.exists_countable_dense_subset
  have hpre : ∀ g ∈ t, ∃ f ∈ CS d N, jetC N f = g := fun g hg => hts hg
  choose! φ hφ hφe using hpre
  refine ⟨φ '' t, htc.image _, fun f ⟨g, hg, hgf⟩ => hgf ▸ hφ g hg, fun f hf ε hε => ?_⟩
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 (hst ⟨f, hf, rfl⟩) ε hε
  exact ⟨φ g, ⟨g, hg, rfl⟩, by rw [hφe g hg]; exact hd⟩
noncomputable def FN (d N : ℕ) : Set ((E d) → ℝ) := (exists_FN (d := d) N).choose
lemma FS_countable : (insert (0 : (E d) → ℝ) (⋃ N, FN d N)).Countable :=
  (countable_iUnion fun N => (exists_FN (d := d) N).choose_spec.1).insert _
noncomputable def fs (d : ℕ) : ℕ → ((E d) → ℝ) :=
  (FS_countable (d := d)).exists_eq_range (insert_nonempty _ _) |>.choose
lemma range_fs : range (fs d) = insert (0 : (E d) → ℝ) (⋃ N, FN d N) :=
  ((FS_countable (d := d)).exists_eq_range (insert_nonempty _ _)).choose_spec.symm
lemma fs_cs (k : ℕ) : ContDiff ℝ ∞ (fs d k) ∧ HasCompactSupport (fs d k) := by
  have : fs d k ∈ range (fs d) := ⟨k, rfl⟩
  rw [range_fs] at this
  rcases this with h | h
  · rw [h]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · obtain ⟨N, hN⟩ := mem_iUnion.1 h
    exact CS_cs ((exists_FN (d := d) N).choose_spec.2.1 hN)
lemma abs_le_of_dist {x y : JY d} {ε : ℝ} (h : dist x y < ε) :
    |x.1 - y.1| ≤ ε ∧ (∀ i, |x.2.1 i - y.2.1 i| ≤ ε) ∧ ∀ i j, |x.2.2 i j - y.2.2 i j| ≤ ε := by
  have h1 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h21 : dist x.2.1 y.2.1 ≤ dist x.2 y.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h22 : dist x.2.2 y.2.2 ≤ dist x.2 y.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [← Real.dist_eq]; linarith
  · rw [← Real.dist_eq]; linarith [dist_le_pi_dist x.2.1 y.2.1 i]
  · rw [← Real.dist_eq]
    linarith [dist_le_pi_dist x.2.2 y.2.2 i, dist_le_pi_dist (x.2.2 i) (y.2.2 i) j]
def JClose (f g : (E d) → ℝ) (ε : ℝ) : Prop :=
  ∀ x, |f x - g x| ≤ ε ∧ (∀ i, |fderiv ℝ f x (eb i) - fderiv ℝ g x (eb i)| ≤ ε) ∧
    ∀ i j, |p2 f x (eb i) (eb j) - p2 g x (eb i) (eb j)| ≤ ε
lemma fs_approx {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {ε : ℝ}
    (hε : 0 < ε) : ∃ k, JClose f (fs d k) ε := by
  obtain ⟨N, hN⟩ := cs_mem_CS hf hfc
  obtain ⟨g, hg, hd⟩ := (exists_FN (d := d) N).choose_spec.2.2 f hN ε hε
  have hgN : g ∈ CS d N := (exists_FN (d := d) N).choose_spec.2.1 hg
  have : g ∈ range (fs d) := by rw [range_fs]; exact mem_insert_of_mem _ (mem_iUnion.2 ⟨N, hg⟩)
  obtain ⟨k, rfl⟩ := this
  refine ⟨k, fun x => ?_⟩
  rcases le_or_gt ‖x‖ ((N : ℝ) + 1) with hx | hx
  · have hxK : x ∈ KB d N := by rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    have h1 := (ContinuousMap.dist_apply_le_dist (f := jetC N f) (g := jetC N (fs d k)) ⟨x, hxK⟩)
    rw [jetC_apply hf, jetC_apply hgN.1] at h1
    exact abs_le_of_dist (lt_of_le_of_lt h1 hd)
  · have hx' : (N : ℝ) < ‖x‖ := by linarith
    have e1 := jet_out hN hx'
    have e2 := jet_out hgN hx'
    simp only [jet, Prod.ext_iff, funext_iff] at e1 e2
    refine ⟨?_, fun i => ?_, fun i j => ?_⟩
    · rw [e1.1, e2.1]; simp [hε.le]
    · rw [e1.2.1 i, e2.2.1 i]; simp [hε.le]
    · rw [e1.2.2 i j, e2.2.2 i j]; simp [hε.le]
lemma opNorm_le_sum (L : (E d) →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i, |L (eb i)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  conv_lhs => rw [vec_expand v]
  rw [map_sum, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
lemma fderiv_sub' {f g : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E d) :
    fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x :=
  fderiv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
lemma p2_sub {f g : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v w : E d) :
    p2 (f - g) x v w = p2 f x v w - p2 g x v w := by
  unfold p2
  have e : (fun y => fderiv ℝ (f - g) y w) = (fun y => fderiv ℝ f y w) - (fun y => fderiv ℝ g y w) := by
    funext y; rw [fderiv_sub' hf hg]; rfl
  rw [e, fderiv_sub ((diffw_of_c2 (hf.of_le (by norm_cast))) w x)
    ((diffw_of_c2 (hg.of_le (by norm_cast))) w x)]
  rfl
lemma C2Bnd_sub {f g : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : JClose f g ε) : C2Bnd (f - g) ε (d * ε) ε := by
  refine ⟨(hf.sub hg).of_le (by norm_cast), fun x => (h x).1, fun x => ?_, fun x i j => ?_, hε⟩
  · rw [fderiv_sub' hf hg]
    refine (opNorm_le_sum _).trans ?_
    calc ∑ i, |(fderiv ℝ f x - fderiv ℝ g x) (eb i)| ≤ ∑ _i : Fin d, ε :=
          Finset.sum_le_sum fun i _ => (h x).2.1 i
      _ = d * ε := by simp
  · rw [p2_sub hf hg]; exact (h x).2.2 i j
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
lemma integrable_jint (hreg : Reg a b ν) {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (z : ℝ≥0 × E d) :
    Integrable (fun y => f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) (ν z) := by
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs hf hfc
  refine Integrable.mono' ((hreg.2.2.2.1 z).const_mul (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)))
    ?_ (ae_of_all _ fun y => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
    exact Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)
  · rw [Real.norm_eq_abs]; have := h.jump_bound z.2 y; unfold wt at this; exact this
lemma Lop_sub (hreg : Reg a b ν) {f g : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (z : ℝ≥0 × E d) :
    Lop a b ν f z - Lop a b ν g z = Lop a b ν (f - g) z := by
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have hint := integral_sub (integrable_jint hreg hf hfc z) (integrable_jint hreg hg hgc z)
  have e1 : ∀ v w, fderiv ℝ (fun y => fderiv ℝ (f - g) y w) z.2 v =
      fderiv ℝ (fun y => fderiv ℝ f y w) z.2 v - fderiv ℝ (fun y => fderiv ℝ g y w) z.2 v :=
    fun v w => p2_sub hf hg z.2 v w
  have e2 : (fun y => (f - g) (z.2 + y) - (f - g) z.2 - fderiv ℝ (f - g) z.2 y / (1 + ‖y‖ ^ 2)) =
      fun y => (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) -
        (g (z.2 + y) - g z.2 - fderiv ℝ g z.2 y / (1 + ‖y‖ ^ 2)) := by
    funext y; rw [fderiv_sub' hf hg]; simp only [Pi.sub_apply, sub_apply]; ring
  simp only [e1]
  rw [show (fun y => (f - g) (z.2 + y) - (f - g) z.2 - fderiv ℝ (f - g) z.2 y / (1 + ‖y‖ ^ 2)) =
    _ from e2, hint, fderiv_sub' hf hg]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_apply]
  ring
lemma Lop_close (hreg : Reg a b ν) : ∃ K0, 0 ≤ K0 ∧ ∀ {f g : (E d) → ℝ}, ContDiff ℝ ∞ f →
    HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g → ∀ {ε : ℝ}, 0 ≤ ε →
    JClose f g ε → ∀ z, |Lop a b ν f z - Lop a b ν g z| ≤ ε * K0 := by
  obtain ⟨M, hM⟩ := hreg.2.2.1
  obtain ⟨-, Mν, hMν⟩ := hreg.2.2.2.2 univ MeasurableSet.univ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  refine ⟨(1 / 2) * ((d : ℝ) * d * M) + d * M + (4 + 3 * d + 2 * (d : ℝ) ^ 2) * Mν, by positivity,
    fun hf hfc hg hgc ε hε h z => ?_⟩
  rw [Lop_sub hreg hf hfc hg hgc]
  have := Lop_bound_C2 (a := a) (b := b) hM hreg.2.2.2.1 hMν (C2Bnd_sub hf hg hε h) z
  refine this.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
section dense
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E d}
lemma eq_zero_of_le_eps {x C : ℝ} (hC : 0 ≤ C) (h : ∀ ε > 0, |x| ≤ ε * C) : x = 0 := by
  by_contra hx
  have hp : 0 < |x| := abs_pos.2 hx
  have := h (|x| / (2 * (C + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith
lemma abs_prod_le {n : ℕ} (h : Fin n → BoundedContinuousFunction (E d) ℝ) (r : Fin n → ℝ≥0) (w : Ω) :
    |∏ i, h i (X (r i) w)| ≤ ∏ i, ‖h i‖ := by
  rw [← Real.norm_eq_abs]
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun i _ => norm_nonneg _)
    fun i _ => (h i).norm_coe_le_norm _)
theorem mpf_dense (hreg : Reg a b ν) (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hk : ∀ k, MPf P X (fs d k) (Lop a b ν (fs d k))) {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : MPf P X f (Lop a b ν f) := by
  intro s t hst n r hr h
  obtain ⟨K0, hK0, hK⟩ := Lop_close hreg
  set H := ∏ i, ‖h i‖
  have hH : 0 ≤ H := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
  have hpm : ∀ g : (E d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Integrable (fun w => (g (X t w) - g (X s w) - PI (Lop a b ν g) X s t w) *
        ∏ i, h i (X (r i) w)) P := by
    intro g hg hgc
    obtain ⟨B, hB⟩ := bound_of_cs hg hgc
    obtain ⟨C, -, hC⟩ := hreg.bound hg hgc
    have hm := measurable_mpInc hX hg.continuous (hreg.meas hg) s t
    refine Integrable.of_bound ((hm.mul (Finset.measurable_prod _ fun i _ =>
      (h i).continuous.measurable.comp (measurable_eval' hX (r i)))).aestronglyMeasurable)
      ((B + B + C * (t - s)) * H) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_mpInc_le (X := X) hB hC hst w) (abs_prod_le h r w) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_mpInc_le (X := X) hB hC hst w))
  refine eq_zero_of_le_eps (C := ((2 + K0 * ((t : ℝ) - s)) * H) * P.real univ) (by positivity)
    fun ε hε => ?_
  obtain ⟨k, hkε⟩ := fs_approx hf hfc hε
  obtain ⟨hk1, hk2⟩ := fs_cs (d := d) k
  have h0 := hk k s t hst n r hr h
  rw [← sub_zero (∫ w, _ ∂P), ← h0, ← integral_sub (hpm f hf hfc) (hpm _ hk1 hk2), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε * ((2 + K0 * ((t : ℝ) - s)) * H))
    (ae_of_all _ fun w => ?_)).trans (le_of_eq (by ring))
  obtain ⟨Cf, -, hCf⟩ := hreg.bound hf hfc
  obtain ⟨Ck, -, hCk⟩ := hreg.bound hk1 hk2
  have hPI : PI (Lop a b ν f) X s t w - PI (Lop a b ν (fs d k)) X s t w =
      PI (fun z => Lop a b ν f z - Lop a b ν (fs d k) z) X s t w := by
    unfold PI
    exact (intervalIntegral.integral_sub (ii_path hX (hreg.meas hf) hCf w _ _)
      (ii_path hX (hreg.meas hk1) hCk w _ _)).symm
  have hPIb := abs_PI_le (fun z => Lop a b ν f z - Lop a b ν (fs d k) z) X
    (hK hf hfc hk1 hk2 hε.le hkε) hst w
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, show ε * ((2 + K0 * ((t : ℝ) - s)) * H) =
    (ε * (2 + K0 * ((t : ℝ) - s))) * H by ring]
  refine mul_le_mul ?_ (abs_prod_le h r w) (abs_nonneg _) (by positivity)
  have e : f (X t w) - f (X s w) - PI (Lop a b ν f) X s t w -
      (fs d k (X t w) - fs d k (X s w) - PI (Lop a b ν (fs d k)) X s t w) =
      (f (X t w) - fs d k (X t w)) - (f (X s w) - fs d k (X s w)) -
        (PI (Lop a b ν f) X s t w - PI (Lop a b ν (fs d k)) X s t w) := by ring
  rw [e, hPI]
  have a1 := (hkε (X t w)).1
  have a2 := (hkε (X s w)).1
  have := abs_sub (f (X t w) - fs d k (X t w) - (f (X s w) - fs d k (X s w)))
    (PI (fun z => Lop a b ν f z - Lop a b ν (fs d k) z) X s t w)
  have := abs_sub (f (X t w) - fs d k (X t w)) (f (X s w) - fs d k (X s w))
  have : ε * K0 * ((t : ℝ) - s) = ε * (K0 * ((t : ℝ) - s)) := by ring
  nlinarith
end dense
section sample
variable {L : Measure (ℚ≥0 → E d)} [IsFiniteMeasure L]
def MPc (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) (L : Measure (ℚ≥0 → E d)) : Prop :=
  ∀ k, MPc1 L (fs d k) (Lop a b ν (fs d k))
theorem mpf_of_mpc (hreg : Reg a b ν) (hgood : ∀ᵐ π ∂L, π ∈ Good) (h : MPc a b ν L)
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : MPf L Rp f (Lop a b ν f) := by
  refine mpf_dense hreg measurable_Rp (fun k => ?_) hf hfc
  obtain ⟨hk1, hk2⟩ := fs_cs (d := d) k
  obtain ⟨B, hB⟩ := bound_of_cs hk1 hk2
  obtain ⟨C, -, hC⟩ := hreg.bound hk1 hk2
  exact mpf_of_mpc1 hgood hk1.continuous (hreg.meas hk1) hB hC (h k)
theorem mpc_of_mpf (hreg : Reg a b ν) (hgood : ∀ᵐ π ∂L, π ∈ Good)
    (h : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L Rp f (Lop a b ν f)) :
    MPc a b ν L := by
  intro k
  obtain ⟨hk1, hk2⟩ := fs_cs (d := d) k
  obtain ⟨B, hB⟩ := bound_of_cs hk1 hk2
  obtain ⟨C, -, hC⟩ := hreg.bound hk1 hk2
  exact mpc1_of_mpf hgood hk1.continuous (hreg.meas hk1) hB hC (h _ hk1 hk2)
end sample
end LevyJL
end


