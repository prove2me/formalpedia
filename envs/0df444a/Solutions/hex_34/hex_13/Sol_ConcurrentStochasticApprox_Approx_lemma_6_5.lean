-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T01:26:40.152338+00:00
-- url     : https://prove2.me/submissions/a6c60af4-e548-4982-bd90-6ebe1f26e2a4

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
import Definitions.hex_5c.hex_c7.Def_ConcurrentStochasticApprox_Approx_PowerSeries
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx

namespace S62
section

section MG
variable {mA mB : ℕ}

def pay (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) (x : Fin mB → ℝ) : ℝ :=
  ∑ a, ∑ b, y a * x b * M a b

lemma pay_lin_x (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) :
    (fun x : Fin mB → ℝ => pay M y x) =
      ⇑(∑ b, (∑ a, y a * M a b) • (LinearMap.proj b : (Fin mB → ℝ) →ₗ[ℝ] ℝ)) := by
  ext x
  simp only [pay, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pay_lin_y (M : Fin mA → Fin mB → ℝ) (x : Fin mB → ℝ) :
    (fun y : Fin mA → ℝ => pay M y x) =
      ⇑(∑ a, (∑ b, x b * M a b) • (LinearMap.proj a : (Fin mA → ℝ) →ₗ[ℝ] ℝ)) := by
  ext y
  simp only [pay, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma pay_cont (M : Fin mA → Fin mB → ℝ) : Continuous (fun p : (Fin mB → ℝ) × (Fin mA → ℝ) => pay M p.2 p.1) := by
  unfold pay; fun_prop

lemma pay_single_x (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) (b : Fin mB) :
    pay M y (Pi.single b 1) = ∑ a, y a * M a b := by
  unfold pay
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Pi.single_apply]

lemma pay_single_y (M : Fin mA → Fin mB → ℝ) (x : Fin mB → ℝ) (a : Fin mA) :
    pay M (Pi.single a 1) x = ∑ b, x b * M a b := by
  unfold pay
  simp [Pi.single_apply]

lemma single_mem {k : ℕ} (i : Fin k) : (Pi.single i 1 : Fin k → ℝ) ∈ stdSimplex ℝ (Fin k) :=
  ⟨fun j => by by_cases h : j = i <;> simp [Pi.single_apply, h], by simp⟩

lemma matrix_game (M : Fin mA → Fin mB → ℝ) (hA : 0 < mA) (hB : 0 < mB) :
    ∃ v : ℝ, (∃ σ : Dist mA, ∀ b, v ≤ ∑ a, σ.1 a * M a b) ∧
      (∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * M a b ≤ v) := by
  have hXne : (stdSimplex ℝ (Fin mB)).Nonempty := ⟨_, single_mem ⟨0, hB⟩⟩
  have hYne : (stdSimplex ℝ (Fin mA)).Nonempty := ⟨_, single_mem ⟨0, hA⟩⟩
  have key := Sion.exists_isSaddlePointOn' (E := Fin mB → ℝ) (F := Fin mA → ℝ) (β := ℝ)
    (X := stdSimplex ℝ (Fin mB)) (Y := stdSimplex ℝ (Fin mA)) (f := fun x y => pay M y x)
    (ne_X := hXne) (cX := convex_stdSimplex ℝ (Fin mB)) (kX := isCompact_stdSimplex ℝ (Fin mB))
    (hfy := fun y _ => ?_) (hfy' := fun y _ => ?_) (cY := convex_stdSimplex ℝ (Fin mA)) (ne_Y := hYne)
    (kY := isCompact_stdSimplex ℝ (Fin mA)) (hfx := fun x _ => ?_) (hfx' := fun x _ => ?_)
  · obtain ⟨xs, hxs, ys, hys, hsad⟩ := key
    refine ⟨pay M ys xs, ⟨⟨ys, hys⟩, fun b => ?_⟩, ⟨⟨xs, hxs⟩, fun a => ?_⟩⟩
    · have := hsad _ (single_mem b) ys hys
      beta_reduce at this; rwa [pay_single_x] at this
    · have := hsad xs hxs _ (single_mem a)
      beta_reduce at this; rwa [pay_single_y] at this
  · have : Continuous (fun x : Fin mB → ℝ => pay M y x) := by unfold pay; fun_prop
    exact this.lowerSemicontinuous.lowerSemicontinuousOn _
  · rw [pay_lin_x M y]
    exact (LinearMap.convexOn _ (convex_stdSimplex ℝ (Fin mB))).quasiconvexOn
  · have : Continuous (fun y : Fin mA → ℝ => pay M y x) := by unfold pay; fun_prop
    exact this.upperSemicontinuous.upperSemicontinuousOn _
  · rw [pay_lin_y M x]
    exact (LinearMap.concaveOn _ (convex_stdSimplex ℝ (Fin mA))).quasiconcaveOn

end MG

section RD

lemma round_dist {k : ℕ} (hk : 0 < k) (μ : Dist k) (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / (k : ℝ)) :
    ∃ μ' : Dist k, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin k → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, μ.1 i * g i - k * p ≤ ∑ i, μ'.1 i * g i := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨a0, _, ha0⟩ := Finset.exists_max_image Finset.univ μ.1 hne
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmax : 1 / (k : ℝ) ≤ μ.1 a0 := by
    rw [div_le_iff₀ hkpos]
    calc (1 : ℝ) = ∑ i, μ.1 i := μ.2.2.symm
      _ ≤ ∑ _i : Fin k, μ.1 a0 := Finset.sum_le_sum fun i _ => ha0 i (Finset.mem_univ _)
      _ = μ.1 a0 * k := by simp [mul_comm]
  set c : Fin k → ℝ := fun i => if μ.1 i < p then μ.1 i else 0 with hc
  set R : ℝ := ∑ i, c i with hR
  have hc0 : ∀ i, 0 ≤ c i := fun i => by simp only [hc]; split_ifs <;> [exact μ.2.1 i; exact le_rfl]
  have hcp : ∀ i, c i ≤ p := fun i => by
    simp only [hc]; split_ifs with h <;> [exact h.le; exact hp0.le]
  have hRk : R ≤ k * p := by
    calc R ≤ ∑ _i : Fin k, p := Finset.sum_le_sum fun i _ => hcp i
      _ = k * p := by simp
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => hc0 i
  have ha0c : c a0 = 0 := by
    simp only [hc]; rw [if_neg]; push Not; exact hp.trans hmax
  let f : Fin k → ℝ := fun i => μ.1 i - c i + (if i = a0 then R else 0)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    have : 0 ≤ μ.1 i - c i := by
      simp only [hc]; split_ifs <;> simp [μ.2.1 i]
    have h2 : 0 ≤ (if i = a0 then R else 0) := by split_ifs <;> simp [hR0]
    exact add_nonneg this h2
  have hfs : ∑ i, f i = 1 := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, μ.2.2]
    rw [← hR]; ring
  refine ⟨⟨f, hf0, hfs⟩, fun i hi => ?_, fun g hg => ?_⟩
  · show p ≤ f i
    by_cases h : i = a0
    · subst h
      have : f i = μ.1 i - c i + R := by simp [f]
      rw [this, ha0c]; linarith [hp.trans hmax]
    · have : f i = μ.1 i - c i := by simp [f, h]
      by_contra hlt
      push_neg at hlt
      have hi' : f i ≠ 0 := hi
      rw [this] at hlt hi'
      by_cases hh : μ.1 i < p
      · have : c i = μ.1 i := by simp [hc, hh]
        rw [this] at hi'; simp at hi'
      · have : c i = 0 := by simp [hc, hh]
        rw [this] at hlt; linarith [not_lt.mp hh]
  · show _ ≤ ∑ i, f i * g i
    have h1 : ∑ i, f i * g i = ∑ i, (μ.1 i * g i - c i * g i) + R * g a0 := by
      simp only [f, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      simp [ite_mul]
    rw [h1, Finset.sum_sub_distrib]
    have h2 : ∑ i, c i * g i ≤ R := Finset.sum_le_sum fun i _ => by
      calc c i * g i ≤ c i * 1 := mul_le_mul_of_nonneg_left (hg i).2 (hc0 i)
        _ = c i := mul_one _
    have h3 : 0 ≤ R * g a0 := mul_nonneg hR0 (hg a0).1
    linarith

end RD
section S1
variable {n mA mB : ℕ}

lemma stepKernel_fst (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n mA mB) (s' : Fin n) :
    stepKernel G σ τ t y {w | w.1 = s'} =
      ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s') := by
  have h1 : stepKernel G σ τ t y =
      (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  have hm : MeasurableSet {z : Stage n mA mB | z.1 = s'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [h1, stepPMF, PMF.toMeasure_bind_apply _ _ _ hm]
  have key : ∀ s'' : Fin n,
      ((σ (histOf y) s'').toPMF.bind fun a => (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).toMeasure
        {z | z.1 = s'} = if s'' = s' then 1 else 0 := by
    intro s''
    have hsup : ∀ w ∈ ((σ (histOf y) s'').toPMF.bind fun a =>
        (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).support, w.1 = s'' := by
      intro w hw
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
      obtain ⟨a, _, b, _, rfl⟩ := hw
      rfl
    by_cases h : s'' = s'
    · rw [if_pos h]
      refine (PMF.toMeasure_apply_eq_one_iff _ hm).mpr ?_
      intro w hw; simp [hsup w hw, h]
    · rw [if_neg h]
      refine (PMF.toMeasure_apply_eq_zero_iff _ hm).mpr ?_
      rw [Set.disjoint_left]
      intro w hw hw'; exact h ((hsup w hw).symm.trans hw')
  simp_rw [key]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq]
  simp [Dist.toPMF, PMF.ofFintype_apply]

end S1

instance playMeasure_prob' {n mA mB : ℕ} (G : CSG n mA mB) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) : IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

section S1b
variable {n mA mB : ℕ}

lemma prod_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB)) (hA : MeasurableSet A) :
    playMeasure G σ τ s {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} =
      ∫⁻ y, stepKernel G σ τ t y (Prod.mk y ⁻¹' A)
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t)) := by
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n mA mB)
    (μ₀ := (initPMF σ τ s).toMeasure) (κ := stepKernel G σ τ) (a := t)
  have hg : Measurable (fun x : Play n mA mB =>
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1))) := by fun_prop
  have hT' : playMeasure G σ τ s = Kernel.trajMeasure (initPMF σ τ s).toMeasure (stepKernel G σ τ) := rfl
  rw [← hT'] at hlem
  show playMeasure G σ τ s (_ ⁻¹' A) = _
  rw [← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]

lemma joint_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (z : Stage n mA mB) (s' : Fin n) :
    playMeasure G σ τ s {ω | ω t = z ∧ (ω (t + 1)).1 = s'} =
      ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s') * playMeasure G σ τ s {ω | ω t = z} := by
  set A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB) :=
    {p | p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z ∧ p.2.1 = s'} with hAdef
  have hA : MeasurableSet A := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB |
        p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
      measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} := by
    ext ω; simp [hAdef, Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) := by fun_prop
  have hB : MeasurableSet {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have e2 : {ω : Play n mA mB | ω t = z} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) ⁻¹'
        {y | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} := by
    ext ω; simp [Preorder.frestrictLe]
  rw [e, prod_step G σ τ s t A hA, e2, ← Measure.map_apply hf hB]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n mA mB,
      stepKernel G σ τ t y (Prod.mk y ⁻¹' A) =
      {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z}.indicator
        (fun _ => ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s')) y := by
    intro y
    by_cases h : y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z
    · have : Prod.mk y ⁻¹' A = {w | w.1 = s'} := by ext w; simp [hAdef, h]
      rw [this, stepKernel_fst, Set.indicator_of_mem (by exact h)]
      rw [h]
    · have : Prod.mk y ⁻¹' A = ∅ := by ext w; simp [hAdef, h]
      rw [this, Set.indicator_of_notMem (by exact h)]; simp
  simp_rw [h2]
  rw [lintegral_indicator hB, setLIntegral_const]

lemma bad_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Stage n mA mB)) (hW : ∀ y, stepKernel G σ τ t y W = 0) :
    playMeasure G σ τ s {ω | ω (t + 1) ∈ W} = 0 := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W} :=
    hWm.preimage measurable_snd
  have e : {ω : Play n mA mB | ω (t + 1) ∈ W} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
        {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W}} := rfl
  rw [e, prod_step G σ τ s t _ hA]
  simp [hW]

lemma init_marg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (W : Set (Stage n mA mB)) :
    playMeasure G σ τ s {ω | ω 0 ∈ W} = (initPMF σ τ s).toMeasure W := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  unfold playMeasure Kernel.trajMeasure
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) := by fun_prop
  have e : {ω : Play n mA mB | ω 0 ∈ W} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) ⁻¹'
        {y | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} := by
    ext ω; simp [Preorder.frestrictLe]
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n mA mB | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} :=
    hWm.preimage (measurable_pi_apply _)
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_apply (by fun_prop) hm2]
  congr 1

end S1b

section S2
variable {n mA mB : ℕ}

lemma meas_stage (t : ℕ) : Measurable (fun ω : Play n mA mB => ω t) := by fun_prop

lemma integrable_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    Integrable (fun ω : Play n mA mB => φ (ω t)) (playMeasure G σ τ s) := by
  have h : Integrable φ ((playMeasure G σ τ s).map (fun ω : Play n mA mB => ω t)) := Integrable.of_finite
  exact (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
    (meas_stage t).aemeasurable).mp h

lemma E_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ τ s) =
      ∑ z, φ z * (playMeasure G σ τ s {ω | ω t = z}).toReal := by
  set P := playMeasure G σ τ s with hP
  have : ∫ ω, φ (ω t) ∂P = ∫ x, φ x ∂(P.map (fun a : Play n mA mB => a t)) := by
    rw [integral_map (meas_stage t).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [this, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.real, Measure.map_apply (meas_stage t) (measurableSet_singleton _), smul_eq_mul, mul_comm]
  rfl

lemma E_succ (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) (t : ℕ) :
    ∫ ω, u (ω (t + 1)).1 ∂(playMeasure G σ τ s) =
      ∫ ω, (∑ s', (G.δ (ω t).1 (ω t).2.1 (ω t).2.2).1 s' * u s') ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have hs : Measurable (fun a : Play n mA mB => (a (t + 1)).1) := by fun_prop
  have h1 : ∫ ω, u (ω (t + 1)).1 ∂P = ∫ x, u x ∂(P.map (fun a : Play n mA mB => (a (t + 1)).1)) := by
    rw [integral_map hs.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [h1, integral_fintype (Integrable.of_finite)]
  have h3 : ∀ s' : Fin n, (P.map (fun a : Play n mA mB => (a (t + 1)).1)).real {s'} =
      ∑ z : Stage n mA mB, (G.δ z.1 z.2.1 z.2.2).1 s' * (P {ω | ω t = z}).toReal := by
    intro s'
    rw [Measure.real, Measure.map_apply hs (measurableSet_singleton _)]
    have e : (fun a : Play n mA mB => (a (t + 1)).1) ⁻¹' {s'} =
        ⋃ z ∈ (Finset.univ : Finset (Stage n mA mB)), {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} := by
      ext ω; simp
    rw [e, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hP, joint_gen, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((G.δ z.1 z.2.1 z.2.2).2.1 s')]
      · intro z _
        exact ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    · intro z _ z' _ hzz
      refine Set.disjoint_left.mpr fun ω h h' => hzz (h.1.symm.trans h'.1)
    · intro z _
      exact (measurableSet_eq_fun (meas_stage t) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  simp_rw [smul_eq_mul, h3]
  rw [E_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') t]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s' _ => by ring

end S2

section S3
variable {n mA mB : ℕ}

/-- one-step defect of `u` at stage `z` -/
def Dst (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (z : Stage n mA mB) : ℝ :=
  (1 - lam) * r z.1 z.2.1 z.2.2 + lam * (∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') - u z.1

lemma E_init (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) :
    ∫ ω, u (ω 0).1 ∂(playMeasure G σ τ s) = u s := by
  set P := playMeasure G σ τ s with hP
  have h0 : P {ω | ω 0 ∈ {z : Stage n mA mB | z.1 ≠ s}} = 0 := by
    rw [hP, init_marg]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [initPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, _, b, _, rfl⟩ := hw
    exact hw' rfl
  have hae : ∀ᵐ ω ∂P, (ω 0).1 = s := by
    rw [ae_iff]; simpa using h0
  rw [integral_congr_ae (g := fun _ => u s) (hae.mono fun ω h => by simp [h])]
  simp

lemma ident (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ N * u (ω N).1) ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have iS : ∀ M : ℕ, Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range M, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) P := fun M =>
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : ∀ M : ℕ, Integrable (fun ω : Play n mA mB => u (ω M).1) P := fun M =>
    integrable_stage G σ τ s (fun z => u z.1) M
  induction N with
  | zero => simpa using E_init G σ τ s u
  | succ N ih =>
    have iD : Integrable (fun ω : Play n mA mB => Dst G r lam u (ω N)) P := integrable_stage G σ τ s _ N
    have iDU : Integrable (fun ω : Play n mA mB => ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') P :=
      integrable_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') N
    have e : ∀ ω : Play n mA mB, (∑ t ∈ Finset.range (N + 1), (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ (N + 1) * u (ω (N + 1)).1) =
        (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N * u (ω N).1)
        + lam ^ N * Dst G r lam u (ω N) +
        lam ^ (N + 1) * (u (ω (N + 1)).1 - ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') := by
      intro ω; rw [Finset.sum_range_succ]; simp only [Dst]; ring
    simp_rw [e]
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_sub (iU _) iDU,
      E_succ, ih, Finset.sum_range_succ]
    · ring
    · exact (iS N).add ((iU N).const_mul _)
    · exact iD.const_mul _
    · exact ((iS N).add ((iU N).const_mul _)).add (iD.const_mul _)
    · exact ((iU _).sub iDU).const_mul _

end S3


section SPA
variable {n mA mB : ℕ}
lemma stepPMF_apply (H : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (h : List (Stage n mA mB)) (cur : Stage n mA mB) (z : Stage n mA mB) :
    stepPMF H σ τ h cur z =
      ENNReal.ofReal ((H.δ cur.1 cur.2.1 cur.2.2).1 z.1) *
        (ENNReal.ofReal ((σ h z.1).1 z.2.1) * ENNReal.ofReal ((τ h z.1).1 z.2.2)) := by
  obtain ⟨s', a, b⟩ := z
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply, Dist.toPMF, PMF.ofFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · simp
    · intro a' _ ha'
      simp [Finset.sum_eq_zero, Ne.symm ha']
    · simp
  · intro s'' _ hs''
    simp [hs'', Ne.symm hs'']
  · simp


end SPA

section ST
variable {n mA mB : ℕ}

lemma step_marg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Stage n mA mB)) :
    playMeasure G σ τ s {ω | ω (t + 1) ∈ W} =
      ∫⁻ y, stepKernel G σ τ t y W
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t)) := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W} :=
    hWm.preimage measurable_snd
  have e : {ω : Play n mA mB | ω (t + 1) ∈ W} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
        {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W}} := rfl
  rw [e, prod_step G σ τ s t _ hA]
  rfl

lemma initPMF_apply (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) (z : Stage n mA mB) :
    initPMF σ τ s z = if z.1 = s then
      ENNReal.ofReal ((σ [] s).1 z.2.1) * ENNReal.ofReal ((τ [] s).1 z.2.2) else 0 := by
  obtain ⟨s', a, b⟩ := z
  simp only [initPMF, PMF.bind_apply, PMF.map_apply, Dist.toPMF, PMF.ofFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h : s' = s <;> simp [h]
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  · intro a' _ ha'
    simp [Finset.sum_eq_zero, Ne.symm ha']
  · simp

/-- law of the stage at time `t` when Player 1 is stationary: the `a`-coordinate factors out. -/
lemma law_fact1 (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Strategy₂ n mA mB) (s0 : Fin n) (t : ℕ) :
    ∃ Q : Fin n → Fin mB → ℝ, ∀ s a b,
      (playMeasure G (σ.toStrategy mB) τ s0 {ω | ω t = (s, a, b)}).toReal = (σ s).1 a * Q s b := by
  cases t with
  | zero =>
    refine ⟨fun s b => if s = s0 then (τ [] s0).1 b else 0, fun s a b => ?_⟩
    have := init_marg G (σ.toStrategy mB) τ s0 {(s, a, b)}
    have e : {ω : Play n mA mB | ω 0 = (s, a, b)} = {ω | ω 0 ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by
      ext ω; simp
    rw [e, this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), initPMF_apply]
    by_cases h : s = s0
    · simp [h, Stationary₁.toStrategy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((σ s0).2.1 a),
        ENNReal.toReal_ofReal ((τ [] s0).2.1 b)]
    · simp [h]
  | succ t =>
    set μ := (playMeasure G (σ.toStrategy mB) τ s0).map
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) with hμ
    refine ⟨fun s b => (∫⁻ y, ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((τ (histOf y) s).1 b) ∂μ).toReal, fun s a b => ?_⟩
    have e : {ω : Play n mA mB | ω (t + 1) = (s, a, b)} =
        {ω | ω (t + 1) ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by ext ω; simp
    rw [e, step_marg]
    have h2 : ∀ y, stepKernel G (σ.toStrategy mB) τ t y {(s, a, b)} =
        ENNReal.ofReal ((σ s).1 a) * (ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((τ (histOf y) s).1 b)) := by
      intro y
      have h1 : stepKernel G (σ.toStrategy mB) τ t y =
        (stepPMF G (σ.toStrategy mB) τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
      rw [h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
      simp only [Stationary₁.toStrategy]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((σ s).2.1 a)]

lemma law_fact2 (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Stationary₂ n mB) (s0 : Fin n) (t : ℕ) :
    ∃ Q : Fin n → Fin mA → ℝ, ∀ s a b,
      (playMeasure G σ (τ.toStrategy mA) s0 {ω | ω t = (s, a, b)}).toReal = (τ s).1 b * Q s a := by
  cases t with
  | zero =>
    refine ⟨fun s a => if s = s0 then (σ [] s0).1 a else 0, fun s a b => ?_⟩
    have := init_marg G σ (τ.toStrategy mA) s0 {(s, a, b)}
    have e : {ω : Play n mA mB | ω 0 = (s, a, b)} = {ω | ω 0 ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by
      ext ω; simp
    rw [e, this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), initPMF_apply]
    by_cases h : s = s0
    · simp [h, Stationary₂.toStrategy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((τ s0).2.1 b),
        ENNReal.toReal_ofReal ((σ [] s0).2.1 a), mul_comm]
    · simp [h]
  | succ t =>
    set μ := (playMeasure G σ (τ.toStrategy mA) s0).map
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) with hμ
    refine ⟨fun s a => (∫⁻ y, ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((σ (histOf y) s).1 a) ∂μ).toReal, fun s a b => ?_⟩
    have e : {ω : Play n mA mB | ω (t + 1) = (s, a, b)} =
        {ω | ω (t + 1) ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by ext ω; simp
    rw [e, step_marg]
    have h2 : ∀ y, stepKernel G σ (τ.toStrategy mA) t y {(s, a, b)} =
        ENNReal.ofReal ((τ s).1 b) * (ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((σ (histOf y) s).1 a)) := by
      intro y
      have h1 : stepKernel G σ (τ.toStrategy mA) t y =
        (stepPMF G σ (τ.toStrategy mA) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
      rw [h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
      simp only [Stationary₂.toStrategy]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((τ s).2.1 b)]

lemma E_stat1 (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Strategy₂ n mA mB) (s0 : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G (σ.toStrategy mB) τ s0) =
      ∫ ω, (∑ a, (σ (ω t).1).1 a * φ ((ω t).1, a, (ω t).2.2)) ∂(playMeasure G (σ.toStrategy mB) τ s0) := by
  obtain ⟨Q, hQ⟩ := law_fact1 G σ τ s0 t
  rw [E_stage G _ τ s0 (fun z => φ z) t,
    E_stage G _ τ s0 (fun z => ∑ a, (σ z.1).1 a * φ (z.1, a, z.2.2)) t]
  simp only [Fintype.sum_prod_type, hQ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∑ a', (∑ a, (σ s).1 a * φ (s, a, b)) * ((σ s).1 a' * Q s b) =
      (∑ a, (σ s).1 a * φ (s, a, b)) * Q s b := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, (σ s).2.2, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma E_stat2 (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Stationary₂ n mB) (s0 : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ (τ.toStrategy mA) s0) =
      ∫ ω, (∑ b, (τ (ω t).1).1 b * φ ((ω t).1, (ω t).2.1, b)) ∂(playMeasure G σ (τ.toStrategy mA) s0) := by
  obtain ⟨Q, hQ⟩ := law_fact2 G σ τ s0 t
  rw [E_stage G σ _ s0 (fun z => φ z) t,
    E_stage G σ _ s0 (fun z => ∑ b, (τ z.1).1 b * φ (z.1, z.2.1, b)) t]
  simp only [Fintype.sum_prod_type, hQ]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ b', (∑ b, (τ s).1 b * φ (s, a, b)) * ((τ s).1 b' * Q s a) =
      (∑ b, (τ s).1 b * φ (s, a, b)) * Q s a := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, (τ s).2.2, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

end ST
section S4
variable {n mA mB : ℕ}

lemma disc_bounds (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (ω : Play n mA mB) (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 ≤ discObj r lam ω ∧
    discObj r lam ω ≤ ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N := by
  set f : ℕ → ℝ := fun t => lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (pow_nonneg h0 t) (hr _ _ _).1
  have hfl : ∀ t, f t ≤ lam ^ t := fun t => mul_le_of_le_one_right (pow_nonneg h0 t) (hr _ _ _).2
  have hg : Summable (fun t : ℕ => lam ^ t) := summable_geometric_of_lt_one h0 h1
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hfl hg
  have hsum := hs.sum_add_tsum_nat_add N
  have ht0 : 0 ≤ ∑' i, f (i + N) := tsum_nonneg fun i => hf0 _
  have hsN : Summable (fun i : ℕ => f (i + N)) := (summable_nat_add_iff N).mpr hs
  have ht1 : ∑' i, f (i + N) ≤ lam ^ N / (1 - lam) := by
    have : ∑' i : ℕ, lam ^ (i + N) = lam ^ N / (1 - lam) := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; field_simp
    rw [← this]
    exact Summable.tsum_le_tsum (fun i => hfl _) hsN ((summable_nat_add_iff N).mpr hg)
  have hd : discObj r lam ω = (1 - lam) * ∑' t, f t := rfl
  have hps : ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 =
      (1 - lam) * ∑ t ∈ Finset.range N, f t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; simp only [hf]; ring
  have h1' : 0 < 1 - lam := by linarith
  rw [hps, hd, ← hsum]
  constructor
  · nlinarith
  · have : (1 - lam) * ∑' i, f (i + N) ≤ lam ^ N := by
      calc (1 - lam) * ∑' i, f (i + N) ≤ (1 - lam) * (lam ^ N / (1 - lam)) :=
            mul_le_mul_of_nonneg_left ht1 h1'.le
        _ = lam ^ N := by field_simp
    nlinarith

lemma disc_integrable (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Integrable (discObj r lam) (playMeasure G σ τ s) := by
  have hm : Measurable (discObj r lam) := by
    refine measurable_of_tendsto_metrizable (f := fun N ω => ∑ t ∈ Finset.range N,
      (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (fun N => ?_) ?_
    · refine Finset.measurable_sum _ fun t _ => ?_
      exact (Measurable.of_discrete (f := fun z : Stage n mA mB => (1 - lam) * lam ^ t * r z.1 z.2.1 z.2.2)).comp
        (meas_stage t)
    · rw [tendsto_pi_nhds]
      intro ω
      have hl : Filter.Tendsto (fun N : ℕ => lam ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => discObj r lam ω - lam ^ N)
        (h := fun _ => discObj r lam ω) ?_ tendsto_const_nhds (fun N => ?_) (fun N => ?_)
      · simpa using (tendsto_const_nhds (x := discObj r lam ω)).sub hl
      · linarith [(disc_bounds r hr lam h0 h1 ω N).2]
      · exact (disc_bounds r hr lam h0 h1 ω N).1
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  have := disc_bounds r hr lam h0 h1 ω 0
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero] at this
  have hn : 0 ≤ discObj r lam ω := this.1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]; linarith [this.2]

end S4

section S5
variable {n mA mB : ℕ}

lemma ps_split (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
        ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)
      - lam ^ N * ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := by
  have h := ident G σ τ s r lam u N
  have iS : Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : Integrable (fun ω : Play n mA mB => u (ω N).1) (playMeasure G σ τ s) :=
    integrable_stage G σ τ s (fun z => u z.1) N
  rw [integral_add iS (iU.const_mul _), integral_const_mul] at h
  linarith

lemma upper_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu0 : ∀ s, 0 ≤ u s) (hD : ∀ t, ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0) :
    expect G σ τ s (discObj r lam) ≤ u s := by
  have key : ∀ N : ℕ, expect G σ τ s (discObj r lam) ≤ u s + lam ^ N := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : expect G σ τ s (discObj r lam) ≤
        ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N)
          ∂(playMeasure G σ τ s) :=
      integral_mono (disc_integrable G σ τ s r hr lam h0 h1) (iS.add (integrable_const _))
        fun ω => (disc_bounds r hr lam h0 h1 ω N).2
    rw [integral_add iS (integrable_const _), ps_split G σ τ s r lam u N] at hle
    have hu1 : (playMeasure G σ τ s).real Set.univ = 1 := by simp
    simp only [integral_const, hu1, smul_eq_mul, one_mul] at hle
    have h2 : 0 ≤ ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := integral_nonneg fun ω => hu0 _
    have h3 : ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0 :=
      Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 t) (hD t)
    nlinarith [mul_nonneg (pow_nonneg h0 N) h2]
  refine ge_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s + lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).add (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

lemma lower_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu1 : ∀ s, u s ≤ 1) (hD : ∀ t, 0 ≤ ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)) :
    u s ≤ expect G σ τ s (discObj r lam) := by
  have key : ∀ N : ℕ, u s - lam ^ N ≤ expect G σ τ s (discObj r lam) := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
          ∂(playMeasure G σ τ s) ≤ expect G σ τ s (discObj r lam) :=
      integral_mono iS (disc_integrable G σ τ s r hr lam h0 h1) fun ω => (disc_bounds r hr lam h0 h1 ω N).1
    rw [ps_split G σ τ s r lam u N] at hle
    have h2 : ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ 1 := by
      calc ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ ∫ ω, (1 : ℝ) ∂(playMeasure G σ τ s) :=
            integral_mono (integrable_stage G σ τ s (fun z => u z.1) N) (integrable_const _) fun ω => hu1 _
        _ = 1 := by simp
    have h3 : 0 ≤ ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg h0 t) (hD t)
    nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 N)]
  refine le_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s - lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

end S5




section S6
variable {n : ℕ}
lemma dsum_le {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (M : ℝ) (h : ∀ i, ρ i ≤ M) : ∑ i, μ.1 i * ρ i ≤ M := by
  calc ∑ i, μ.1 i * ρ i ≤ ∑ i, μ.1 i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = M := by rw [← Finset.sum_mul, μ.2.2, one_mul]

lemma dsum_ge {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (m : ℝ) (h : ∀ i, m ≤ ρ i) : m ≤ ∑ i, μ.1 i * ρ i := by
  calc m = ∑ i, μ.1 i * m := by rw [← Finset.sum_mul, μ.2.2, one_mul]
    _ ≤ ∑ i, μ.1 i * ρ i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)

lemma dsum_dist {k : ℕ} (μ : Dist k) (ρ ρ' : Fin k → ℝ) (d : ℝ) (h : ∀ i, |ρ i - ρ' i| ≤ d) :
    |∑ i, μ.1 i * ρ i - ∑ i, μ.1 i * ρ' i| ≤ d := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (μ.1 i * ρ i - μ.1 i * ρ' i)| ≤ ∑ i, |μ.1 i * ρ i - μ.1 i * ρ' i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, μ.1 i * d := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (μ.2.1 i)]
        exact mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = d := by rw [← Finset.sum_mul, μ.2.2, one_mul]

/-- abstract Banach fixed point with `[0,1]` range -/
lemma fix_exists (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) (hN : 0 < n) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (hd : ∀ ρ ρ' s, |Ψ ρ s - Ψ ρ' s| ≤ lam * dist ρ ρ')
    (hle : ∀ ρ M s, (∀ s', ρ s' ≤ M) → Ψ ρ s ≤ (1 - lam) + lam * M)
    (hge : ∀ ρ m s, (∀ s', m ≤ ρ s') → lam * m ≤ Ψ ρ s) :
    ∃ u : Fin n → ℝ, Ψ u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  have : Nonempty (Fin n → ℝ) := ⟨fun _ => 0⟩
  have hK : ((Real.toNNReal lam : NNReal) : ℝ) = lam := Real.coe_toNNReal _ h0
  have hc : ContractingWith (Real.toNNReal lam) Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hK]; simpa using h1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [hK]
    refine (dist_pi_le_iff (by positivity)).mpr fun s => ?_
    rw [Real.dist_eq]; exact hd x y s
  refine ⟨ContractingWith.fixedPoint Ψ hc, ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc, ?_⟩
  set u := ContractingWith.fixedPoint Ψ hc
  have hfix : Ψ u = u := ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc
  have : Nonempty (Fin n) := ⟨⟨0, hN⟩⟩
  obtain ⟨smax, _, hmax⟩ := Finset.exists_max_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨smin, _, hmin⟩ := Finset.exists_min_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hM : u smax ≤ 1 := by
    have := hle u (u smax) smax fun s' => hmax s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  have hm : 0 ≤ u smin := by
    have := hge u (u smin) smin fun s' => hmin s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  intro s
  exact ⟨le_trans hm (hmin s (Finset.mem_univ _)), le_trans (hmax s (Finset.mem_univ _)) hM⟩

end S6

section SH
variable {n mA mB : ℕ}

def mval (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) : ℝ :=
  Classical.choose (matrix_game M hA hB)

lemma mval_spec (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) :
    (∃ σ : Dist mA, ∀ b, mval hA hB M ≤ ∑ a, σ.1 a * M a b) ∧
      (∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * M a b ≤ mval hA hB M) :=
  Classical.choose_spec (matrix_game M hA hB)

lemma guar_le (M : Fin mA → Fin mB → ℝ) (σ : Dist mA) (τ : Dist mB) (x y : ℝ)
    (hσ : ∀ b, x ≤ ∑ a, σ.1 a * M a b) (hτ : ∀ a, ∑ b, τ.1 b * M a b ≤ y) : x ≤ y := by
  have h1 : x ≤ ∑ b, τ.1 b * ∑ a, σ.1 a * M a b := by
    calc x = ∑ b, τ.1 b * x := by rw [← Finset.sum_mul, τ.2.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hσ b) (τ.2.1 b)
  have h2 : ∑ b, τ.1 b * ∑ a, σ.1 a * M a b = ∑ a, σ.1 a * ∑ b, τ.1 b * M a b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, σ.1 a * ∑ b, τ.1 b * M a b ≤ y := dsum_le σ _ y hτ
  linarith

lemma mval_lip (hA : 0 < mA) (hB : 0 < mB) (M M' : Fin mA → Fin mB → ℝ) (d : ℝ)
    (h : ∀ a b, |M a b - M' a b| ≤ d) : mval hA hB M ≤ mval hA hB M' + d := by
  obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec hA hB M
  obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec hA hB M'
  refine guar_le M' σ τ (mval hA hB M - d) _ (fun b => ?_) hτ |> fun h' => by linarith
  have := dsum_dist σ (fun a => M a b) (fun a => M' a b) d (fun a => h a b)
  have h2 := (abs_le.mp this).2
  linarith [hσ b]

lemma mval_le_const (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) (c : ℝ)
    (h : ∀ a b, M a b ≤ c) : mval hA hB M ≤ c := by
  obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec hA hB M
  refine le_trans (hσ ⟨0, hB⟩) (dsum_le σ _ c fun a => h a _)

lemma mval_ge_const (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) (c : ℝ)
    (h : ∀ a b, c ≤ M a b) : c ≤ mval hA hB M := by
  obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec hA hB M
  refine le_trans (dsum_ge τ _ c fun b => h ⟨0, hA⟩ b) (hτ ⟨0, hA⟩)

/-- the Shapley matrix at `s` for the vector `ρ` -/
def Mρ (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (ρ : Fin n → ℝ) (s : Fin n) :
    Fin mA → Fin mB → ℝ :=
  fun a b => (1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ s'

theorem shapley_fix (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ u : Fin n → ℝ, (∀ s, 0 ≤ u s ∧ u s ≤ 1) ∧
      (∃ σ : Stationary₁ n mA, ∀ s b, u s ≤ ∑ a, (σ s).1 a * Mρ G r lam u s a b) ∧
      (∃ τ : Stationary₂ n mB, ∀ s a, ∑ b, (τ s).1 b * Mρ G r lam u s a b ≤ u s) := by
  set Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun ρ s => mval G.hA G.hB (Mρ G r lam ρ s) with hΨ
  have hL : ∀ ρ ρ' s, |Ψ ρ s - Ψ ρ' s| ≤ lam * dist ρ ρ' := by
    intro ρ ρ' s
    have hd : ∀ a b, |Mρ G r lam ρ s a b - Mρ G r lam ρ' s a b| ≤ lam * dist ρ ρ' := by
      intro a b
      simp only [Mρ]
      have := dsum_dist (G.δ s a b) ρ ρ' (dist ρ ρ') (fun i => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist ρ ρ' i)
      have e : (1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ s' -
          ((1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ' s') =
          lam * (∑ s', (G.δ s a b).1 s' * ρ s' - ∑ s', (G.δ s a b).1 s' * ρ' s') := by ring
      rw [e, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left this h0
    rw [abs_le]
    constructor
    · have := mval_lip G.hA G.hB (Mρ G r lam ρ' s) (Mρ G r lam ρ s) (lam * dist ρ ρ')
        (fun a b => by rw [abs_sub_comm]; exact hd a b)
      simp only [hΨ]; linarith
    · have := mval_lip G.hA G.hB (Mρ G r lam ρ s) (Mρ G r lam ρ' s) (lam * dist ρ ρ') hd
      simp only [hΨ]; linarith
  have hU : ∀ ρ M s, (∀ s', ρ s' ≤ M) → Ψ ρ s ≤ (1 - lam) + lam * M := by
    intro ρ M s hM
    refine mval_le_const G.hA G.hB _ _ fun a b => ?_
    simp only [Mρ]
    have := dsum_le (G.δ s a b) ρ M hM
    have := (hr s a b).2
    nlinarith
  have hD : ∀ ρ m s, (∀ s', m ≤ ρ s') → lam * m ≤ Ψ ρ s := by
    intro ρ m s hm
    refine mval_ge_const G.hA G.hB _ _ fun a b => ?_
    simp only [Mρ]
    have := dsum_ge (G.δ s a b) ρ m hm
    have := (hr s a b).1
    nlinarith
  obtain ⟨u, hu, hu01⟩ := fix_exists Ψ G.hN lam h0 h1 hL hU hD
  refine ⟨u, hu01, ?_, ?_⟩
  · have : ∀ s, ∃ σ : Dist mA, ∀ b, u s ≤ ∑ a, σ.1 a * Mρ G r lam u s a b := fun s => by
      obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec G.hA G.hB (Mρ G r lam u s)
      refine ⟨σ, fun b => ?_⟩
      have := hσ b
      have e : mval G.hA G.hB (Mρ G r lam u s) = u s := congrFun hu s
      rwa [e] at this
    choose σ hσ using this
    exact ⟨σ, hσ⟩
  · have : ∀ s, ∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * Mρ G r lam u s a b ≤ u s := fun s => by
      obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec G.hA G.hB (Mρ G r lam u s)
      refine ⟨τ, fun a => ?_⟩
      have := hτ a
      have e : mval G.hA G.hB (Mρ G r lam u s) = u s := congrFun hu s
      rwa [e] at this
    choose τ hτ using this
    exact ⟨τ, hτ⟩

end SH

section MAIN
variable {n mA mB : ℕ}

lemma expect_mem (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 ≤ expect G σ τ s (discObj r lam) ∧ expect G σ τ s (discObj r lam) ≤ 1 := by
  have hb : ∀ ω, 0 ≤ discObj r lam ω ∧ discObj r lam ω ≤ 1 := fun ω => by
    have := disc_bounds r hr lam h0 h1 ω 0
    simpa using this
  refine ⟨integral_nonneg fun ω => (hb ω).1, ?_⟩
  calc expect G σ τ s (discObj r lam) ≤ ∫ ω, (1 : ℝ) ∂(playMeasure G σ τ s) :=
        integral_mono (disc_integrable G σ τ s r hr lam h0 h1) (integrable_const _) fun ω => (hb ω).2
    _ = 1 := by simp

lemma Dst_sub (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (c : ℝ)
    (z : Stage n mA mB) :
    Dst G r lam (fun s => u s - c) z = Mρ G r lam u z.1 z.2.1 z.2.2 - u z.1 + (1 - lam) * c := by
  simp only [Dst, Mρ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (G.δ z.1 z.2.1 z.2.2).2.2]
  ring

lemma Dst_add (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (c : ℝ)
    (z : Stage n mA mB) :
    Dst G r lam (fun s => u s + c) z = Mρ G r lam u z.1 z.2.1 z.2.2 - u z.1 - (1 - lam) * c := by
  simp only [Dst, Mρ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (G.δ z.1 z.2.1 z.2.2).2.2]
  ring

lemma lowerS (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu1 : ∀ s, u s ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (σ : Stationary₁ n mA)
    (hσ : ∀ s b, u s - (1 - lam) * c ≤ ∑ a, (σ s).1 a * Mρ G r lam u s a b)
    (τ : Strategy₂ n mA mB) (s0 : Fin n) :
    u s0 - c ≤ expect G (σ.toStrategy mB) τ s0 (discObj r lam) := by
  refine lower_bound G (σ.toStrategy mB) τ s0 r hr lam h0 h1 (fun s => u s - c)
    (fun s => by linarith [hu1 s]) (fun t => ?_)
  rw [E_stat1 G σ τ s0 (Dst G r lam (fun s => u s - c)) t]
  refine integral_nonneg fun ω => ?_
  show (0 : ℝ) ≤ _
  simp only [Dst_sub]
  have e : ∑ a, (σ (ω t).1).1 a * (Mρ G r lam u (ω t).1 a (ω t).2.2 - u (ω t).1 + (1 - lam) * c) =
      ∑ a, (σ (ω t).1).1 a * Mρ G r lam u (ω t).1 a (ω t).2.2 - u (ω t).1 + (1 - lam) * c := by
    have hs := (σ (ω t).1).2.2
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    ring
  rw [e]
  linarith [hσ (ω t).1 (ω t).2.2]

lemma upperS (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu0 : ∀ s, 0 ≤ u s) (c : ℝ) (hc : 0 ≤ c)
    (τ : Stationary₂ n mB)
    (hτ : ∀ s a, ∑ b, (τ s).1 b * Mρ G r lam u s a b ≤ u s + (1 - lam) * c)
    (σ : Strategy₁ n mA mB) (s0 : Fin n) :
    expect G σ (τ.toStrategy mA) s0 (discObj r lam) ≤ u s0 + c := by
  refine upper_bound G σ (τ.toStrategy mA) s0 r hr lam h0 h1 (fun s => u s + c)
    (fun s => by linarith [hu0 s]) (fun t => ?_)
  rw [E_stat2 G σ τ s0 (Dst G r lam (fun s => u s + c)) t]
  refine integral_nonpos fun ω => ?_
  show _ ≤ (0 : ℝ)
  simp only [Dst_add]
  have e : ∑ b, (τ (ω t).1).1 b * (Mρ G r lam u (ω t).1 (ω t).2.1 b - u (ω t).1 - (1 - lam) * c) =
      ∑ b, (τ (ω t).1).1 b * Mρ G r lam u (ω t).1 (ω t).2.1 b - u (ω t).1 - (1 - lam) * c := by
    have hs := (τ (ω t).1).2.2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    ring
  rw [e]
  linarith [hτ (ω t).1 (ω t).2.1]

lemma Mρ_mem (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (s : Fin n) (a : Fin mA) (b : Fin mB) :
    0 ≤ Mρ G r lam u s a b ∧ Mρ G r lam u s a b ≤ 1 := by
  simp only [Mρ]
  have h2 := dsum_le (G.δ s a b) u 1 (fun i => (hu i).2)
  have h3 := dsum_ge (G.δ s a b) u 0 (fun i => (hu i).1)
  have := hr s a b
  constructor <;> nlinarith [this.1, this.2]

lemma dsum_one_sub {k : ℕ} (μ : Dist k) (M : Fin k → ℝ) :
    ∑ i, μ.1 i * (1 - M i) = 1 - ∑ i, μ.1 i * M i := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, μ.2.2]

theorem main {n mA mB : ℕ} (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (σ : Stationary₁ n mA) (τ : Stationary₂ n mB),
      IsEpsOptimal₁ G (discObj r lam) ε (σ.toStrategy mB) ∧
      IsEpsOptimal₂ G (discObj r lam) ε (τ.toStrategy mA) ∧
      (∀ s a, (σ s).1 a ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (σ s).1 a) ∧
      (∀ s b, (τ s).1 b ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (τ s).1 b) ∧
      patienceStat σ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) ∧
      patienceStat τ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) := by
  obtain ⟨u, hu01, ⟨σ0, hσ0⟩, ⟨τ0, hτ0⟩⟩ := shapley_fix G r hr lam hlam0 hlam1
  have hmA : (0 : ℝ) < mA := by exact_mod_cast G.hA
  have hmB : (0 : ℝ) < mB := by exact_mod_cast G.hB
  set m : ℕ := max mA mB with hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hmA (by exact_mod_cast le_max_left mA mB)
  have hmAm : (mA : ℝ) ≤ m := by exact_mod_cast le_max_left mA mB
  have hmBm : (mB : ℝ) ≤ m := by exact_mod_cast le_max_right mA mB
  have h1l : 0 < 1 - lam := by linarith
  set p : ℝ := (1 - lam) * ε / (2 * (m : ℝ)) with hp
  have hp0 : 0 < p := by positivity
  have hpm : (m : ℝ) * p = (1 - lam) * ε / 2 := by
    rw [hp]; field_simp
  have hpA : p ≤ 1 / (mA : ℝ) := by
    rw [le_div_iff₀ hmA]
    nlinarith [mul_nonneg h1l.le hε0.le, mul_le_mul_of_nonneg_left hmAm hp0.le, mul_pos h1l hε0]
  have hpB : p ≤ 1 / (mB : ℝ) := by
    rw [le_div_iff₀ hmB]
    nlinarith [mul_nonneg h1l.le hε0.le, mul_le_mul_of_nonneg_left hmBm hp0.le, mul_pos h1l hε0]
  have hc0 : 0 ≤ ε / 2 := by positivity
  -- rounded strategies
  have hσr : ∀ s, ∃ μ' : Dist mA, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin mA → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, (σ0 s).1 i * g i - mA * p ≤ ∑ i, μ'.1 i * g i := fun s =>
    round_dist G.hA (σ0 s) p hp0 hpA
  have hτr : ∀ s, ∃ μ' : Dist mB, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin mB → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, (τ0 s).1 i * g i - mB * p ≤ ∑ i, μ'.1 i * g i := fun s =>
    round_dist G.hB (τ0 s) p hp0 hpB
  choose σ' hσ'1 hσ'2 using hσr
  choose τ' hτ'1 hτ'2 using hτr
  have hMm := Mρ_mem G r hr lam hlam0 hlam1 u hu01
  have hσ'c : ∀ s b, u s - (1 - lam) * (ε / 2) ≤ ∑ a, (σ' s).1 a * Mρ G r lam u s a b := by
    intro s b
    have := hσ'2 s (fun a => Mρ G r lam u s a b) (fun a => hMm s a b)
    have h2 : (mA : ℝ) * p ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right hmAm hp0.le
    have h3 := hσ0 s b
    nlinarith
  have hτ'c : ∀ s a, ∑ b, (τ' s).1 b * Mρ G r lam u s a b ≤ u s + (1 - lam) * (ε / 2) := by
    intro s a
    have := hτ'2 s (fun b => 1 - Mρ G r lam u s a b) (fun b => by
      have := hMm s a b; constructor <;> linarith [this.1, this.2])
    rw [dsum_one_sub, dsum_one_sub] at this
    have h2 : (mB : ℝ) * p ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right hmBm hp0.le
    have h3 := hτ0 s a
    nlinarith
  have hu1 : ∀ s, u s ≤ 1 := fun s => (hu01 s).2
  have hu0 : ∀ s, 0 ≤ u s := fun s => (hu01 s).1
  -- value equals u
  have hlow0 : ∀ τ s0, u s0 ≤ expect G (σ0.toStrategy mB) τ s0 (discObj r lam) := fun τ s0 => by
    have := lowerS G r hr lam hlam0 hlam1 u hu1 0 le_rfl σ0 (fun s b => by simpa using hσ0 s b) τ s0
    simpa using this
  have hup0 : ∀ σ s0, expect G σ (τ0.toStrategy mA) s0 (discObj r lam) ≤ u s0 := fun σ s0 => by
    have := upperS G r hr lam hlam0 hlam1 u hu0 0 le_rfl τ0 (fun s a => by simpa using hτ0 s a) σ s0
    simpa using this
  have hne1 : Nonempty (Strategy₁ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hA⟩⟩
  have hne2 : Nonempty (Strategy₂ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hB⟩⟩
  have hval : ∀ s, value G (discObj r lam) s = u s := by
    intro s
    have hbdd : ∀ σ : Strategy₁ n mA mB, BddBelow (Set.range fun τ : Strategy₂ n mA mB =>
        expect G σ τ s (discObj r lam)) := fun σ =>
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact (expect_mem G σ τ s r hr lam hlam0 hlam1).1⟩
    apply le_antisymm
    · refine Real.iSup_le (fun σ => ?_) (hu0 s)
      exact (ciInf_le (hbdd σ) (τ0.toStrategy mA)).trans (hup0 σ s)
    · have h1 : u s ≤ ⨅ τ : Strategy₂ n mA mB, expect G (σ0.toStrategy mB) τ s (discObj r lam) :=
        le_ciInf fun τ => hlow0 τ s
      refine h1.trans (le_ciSup (f := fun σ : Strategy₁ n mA mB =>
        ⨅ τ : Strategy₂ n mA mB, expect G σ τ s (discObj r lam)) ⟨1, ?_⟩ (σ0.toStrategy mB))
      rintro _ ⟨σ, rfl⟩
      exact (ciInf_le (hbdd σ) (τ0.toStrategy mA)).trans
        (expect_mem G σ _ s r hr lam hlam0 hlam1).2
  refine ⟨σ', τ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [hval s]
    refine le_ciInf fun τ => ?_
    have := lowerS G r hr lam hlam0 hlam1 u hu1 (ε / 2) hc0 σ' hσ'c τ s
    linarith
  · intro s
    rw [hval s]
    refine Real.iSup_le (fun σ => ?_) (by linarith [hu0 s])
    have := upperS G r hr lam hlam0 hlam1 u hu0 (ε / 2) hc0 τ' hτ'c σ s
    linarith
  · intro s a ha; exact hσ'1 s a ha
  · intro s b hb; exact hτ'1 s b hb
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨s, rfl⟩
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < (σ' s).1 i := hi
    exact one_div_le_one_div_of_le hp0 (hσ'1 s i hpos.ne')
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨s, rfl⟩
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < (τ' s).1 i := hi
    exact one_div_le_one_div_of_le hp0 (hτ'1 s i hpos.ne')

end MAIN
end

end S62

namespace S63
section

/-- transition matrix -/
def mcMat {n : ℕ} (C : CSG n 1 1) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (C.δ a 0 0).1 b

lemma mcMat_pow_nonneg {n : ℕ} (C : CSG n 1 1) (t : ℕ) (i j : Fin n) : 0 ≤ (mcMat C ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) ((C.δ k 0 0).2.1 j)

lemma toPMF_dirac0 : (Dist.dirac (0 : Fin 1)).toPMF = PMF.pure 0 := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [Dist.toPMF, Dist.dirac]

lemma stepPMF_triv {n : ℕ} (C : CSG n 1 1) (h : List (Stage n 1 1)) (cur : Stage n 1 1) :
    stepPMF C (trivial₁ n 1) (trivial₂ n 1) h cur =
      (C.δ cur.1 cur.2.1 cur.2.2).toPMF.map (fun s' => (s', (0 : Fin 1), (0 : Fin 1))) := by
  simp only [stepPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]; rfl

lemma step_triv {n : ℕ} (C : CSG n 1 1) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n 1 1) (s' : Fin n) :
    stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y {z | z.1 = s'} =
      ENNReal.ofReal ((C.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 0 0).1 s') := by
  have h1 : stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y =
      (stepPMF C (trivial₁ n 1) (trivial₂ n 1) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  rw [h1, stepPMF_triv]
  have hm : MeasurableSet {z : Stage n 1 1 | z.1 = s'} := by
    exact measurableSet_eq_fun measurable_fst measurable_const
  rw [PMF.toMeasure_map_apply _ _ _ (by fun_prop) hm]
  have : (fun s'' : Fin n => ((s'', (0 : Fin 1), (0 : Fin 1)) : Stage n 1 1)) ⁻¹' {z | z.1 = s'} = {s'} := by
    ext x; simp
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have e1 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 = 0 := Subsingleton.elim _ _
  have e2 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 = 0 := Subsingleton.elim _ _
  simp [Dist.toPMF, e1, e2]

lemma initPMF_triv {n : ℕ} (s : Fin n) :
    initPMF (trivial₁ n 1) (trivial₂ n 1) s = PMF.pure (s, (0 : Fin 1), (0 : Fin 1)) := by
  simp [initPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_map, PMF.pure_bind]

lemma marg_zero {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω 0).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ 0) s s') := by
  unfold playMeasure Kernel.trajMeasure
  have hm : MeasurableSet {ω : Play n 1 1 | (ω 0).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply 0)) measurable_const
  have e : {ω : Play n 1 1 | (ω 0).1 = s'} =
      (Preorder.frestrictLe 0) ⁻¹' {y | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) 0) := by fun_prop
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n 1 1 | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply _)) measurable_const
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_apply (by fun_prop) hm2, initPMF_triv, PMF.toMeasure_pure]
  rw [Measure.dirac_apply' _ (hm2.preimage (MeasurableEquiv.measurable _))]
  by_cases h : s = s'
  · subst h; simp [Set.indicator, MeasurableEquiv.piUnique]
  · simp [Set.indicator, MeasurableEquiv.piUnique, h]

lemma joint_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) (U : Finset (Fin n)) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      ∑ s'' ∈ U, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  set T := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hT
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n 1 1)
    (μ₀ := (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure)
    (κ := stepKernel C (trivial₁ n 1) (trivial₂ n 1)) (a := t)
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t) := by fun_prop
  have hg : Measurable (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) := by fun_prop
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U} :=
      (Set.toFinite (U : Set (Fin n))).measurableSet.preimage (by fun_prop)
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n 1 1 | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) ⁻¹'
        {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hT' : T = Kernel.trajMeasure (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure
      (stepKernel C (trivial₁ n 1) (trivial₂ n 1)) := rfl
  rw [← hT'] at hlem
  rw [e, ← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n 1 1,
      stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y (Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'}) =
      (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro y
    by_cases h : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = {z | z.1 = s'} := by
        ext z; simp [h]
      rw [this, step_triv]; simp [h]
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = ∅ := by
        ext z; simp [h]
      rw [this]; simp [h]
  rw [lintegral_congr h2]
  rw [lintegral_map (by fun_prop) hf]
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have h4 : ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        ((Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t a ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1) ∂T
      = ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) ((a t).1) ∂T := rfl
  rw [h4, ← lintegral_map (f := fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) (by fun_prop) hs,
    lintegral_fintype]
  have h5 : ∀ s'' : Fin n, (Measure.map (fun a : Play n 1 1 => (a t).1) T) {s''} = T {ω | (ω t).1 = s''} :=
    fun s'' => by rw [Measure.map_apply hs (measurableSet_singleton _)]; rfl
  simp_rw [h5, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma marg_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω (t + 1)).1 = s'} =
      ∑ s'' : Fin n, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  rw [← joint_succ C s s' t Finset.univ]
  congr 1; ext ω; simp

end

section
lemma marg {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ t) s s') := by
  induction t generalizing s' with
  | zero => exact marg_zero C s s'
  | succ t ih =>
    rw [marg_succ]
    simp_rw [ih]
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mcMat_pow_nonneg C t s k) (show 0 ≤ mcMat C k s' from (C.δ k 0 0).2.1 s'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (mcMat_pow_nonneg C t s k), mul_comm]
    rfl
end

section

instance dist1_subsingleton : Subsingleton (Dist 1) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have ha := a.2.2
  have hb := b.2.2
  simp at ha hb
  rw [ha, hb]

lemma value_triv {n : ℕ} (C : CSG n 1 1) (φ : Play n 1 1 → ℝ) (s : Fin n) :
    value C φ s = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
  have e : ∀ σ τ, expect C σ τ s φ = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
    intro σ τ
    rw [Subsingleton.elim σ (trivial₁ n 1), Subsingleton.elim τ (trivial₂ n 1)]
  haveI : Nonempty (Strategy₁ n 1 1) := ⟨trivial₁ n 1⟩
  haveI : Nonempty (Strategy₂ n 1 1) := ⟨trivial₂ n 1⟩
  simp only [value, e, ciInf_const, ciSup_const]

end

section
section abs
variable {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (lam : ℝ)
  (hlam : 0 ≤ lam ∧ lam < 1)

lemma abs_cast_cast (s s' : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.castAdd 2 s') = lam * mcMat C s s' := by
  simp [mcMat, absChain, absRow]

lemma abs_cast_top (s : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.natAdd n 0) = (1 - lam) * r s := by
  simp [mcMat, absChain, absRow]

lemma abs_cast_bot (s : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.natAdd n 1) = (1 - lam) * (1 - r s) := by
  simp [mcMat, absChain, absRow]

lemma abs_nat_row (j : Fin 2) (k : Fin (n + 2)) :
    mcMat (absChain C r hr lam hlam) (Fin.natAdd n j) k = if k = Fin.natAdd n j then 1 else 0 := by
  simp [mcMat, absChain, Dist.dirac]

lemma abs_pow_cast_cast (t : ℕ) (s s' : Fin n) :
    (mcMat (absChain C r hr lam hlam) ^ t) (Fin.castAdd 2 s) (Fin.castAdd 2 s') =
      lam ^ t * (mcMat C ^ t) s s' := by
  induction t generalizing s' with
  | zero => simp [Matrix.one_apply, Fin.castAdd_inj]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_add, pow_succ (mcMat C), Matrix.mul_apply, Finset.mul_sum]
    have h0 : ∀ j : Fin 2, mcMat (absChain C r hr lam hlam) (Fin.natAdd n j) (Fin.castAdd 2 s') = 0 := by
      intro j; rw [abs_nat_row]; have := s'.isLt; simp [Fin.ext_iff]; omega
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, ih, abs_cast_cast]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma abs_pow_cast_top (t : ℕ) (s : Fin n) :
    (mcMat (absChain C r hr lam hlam) ^ (t + 1)) (Fin.castAdd 2 s) (Fin.natAdd n 0) =
      (mcMat (absChain C r hr lam hlam) ^ t) (Fin.castAdd 2 s) (Fin.natAdd n 0) +
        lam ^ t * (1 - lam) * ∑ k, (mcMat C ^ t) s k * r k := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [abs_pow_cast_cast, abs_cast_top, abs_nat_row]
  simp [Fin.ext_iff, Finset.mul_sum, add_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma abs_pow_row_sum (t : ℕ) (s : Fin n) :
    ∑ s', (mcMat C ^ t) s s' = 1 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ j, mcMat C k j = 1 := fun k => (C.δ k 0 0).2.2
    simp [this, ih]
end abs
end

section

instance playMeasure_prob {n : ℕ} (G : CSG n 1 1) (σ : Strategy₁ n 1 1) (τ : Strategy₂ n 1 1) (s : Fin n) :
    IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

lemma measSet {m : ℕ} (t : ℕ) (U : Set (Fin m)) :
    MeasurableSet {ω : Play m 1 1 | (ω t).1 ∈ U} :=
  (Set.toFinite U).measurableSet.preimage (by fun_prop)

lemma abs_nat_absorbing {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (j : Fin 2) :
    IsAbsorbingState (absChain C r hr lam hlam) (Fin.natAdd n j) := by
  have := abs_nat_row C r hr lam hlam j (Fin.natAdd n j)
  simp only [mcMat, Matrix.of_apply, if_true] at this
  exact this

lemma abs_absorbing {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    IsAbsorbingMC (absChain C r hr lam hlam) := by
  intro s
  set A := absChain C r hr lam hlam with hA
  set E : Set (Play (n + 2) 1 1) := {ω | ∃ t, IsAbsorbingState A (ω t).1} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 ∈ {x | IsAbsorbingState A x}} := by
      ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  refine Fin.addCases (fun s0 => ?_) (fun j => ?_) s
  · rw [← prob_compl_eq_zero_iff hEm]
    have hle : ∀ t : ℕ, playMeasure A (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s0) Eᶜ
        ≤ ENNReal.ofReal (lam ^ t) := by
      intro t
      have hsub : Eᶜ ⊆ ⋃ s' : Fin n, {ω : Play (n + 2) 1 1 | (ω t).1 = Fin.castAdd 2 s'} := by
        intro ω hω
        have h1 : ¬ IsAbsorbingState A (ω t).1 := fun h => hω ⟨t, h⟩
        have hc : ∀ x : Fin (n + 2), ¬ IsAbsorbingState A x → ∃ s', x = Fin.castAdd 2 s' := by
          intro x
          refine Fin.addCases (fun s' => fun _ => ⟨s', rfl⟩) (fun j => fun h1 => ?_) x
          exact absurd (abs_nat_absorbing C r hr lam hlam j) h1
        obtain ⟨s', hs'⟩ := hc _ h1
        exact Set.mem_iUnion.2 ⟨s', hs'⟩
      refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
      have hm : ∀ s' : Fin n, playMeasure A (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s0)
          {ω : Play (n + 2) 1 1 | (ω t).1 = Fin.castAdd 2 s'} =
          ENNReal.ofReal (lam ^ t * (mcMat C ^ t) s0 s') := by
        intro s'; rw [marg A _ t _, abs_pow_cast_cast]
      simp only [hm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hlam.1 t) (mcMat_pow_nonneg C t s0 k)),
        ← Finset.mul_sum, abs_pow_row_sum, mul_one]
    refine le_antisymm ?_ bot_le
    exact ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1 hlam.2)
      |>.congr' (Filter.Eventually.of_forall fun _ => rfl) |> fun h => by simpa using h) hle
  · refine le_antisymm prob_le_one ?_
    have h0 := marg A (Fin.natAdd n j) 0 (Fin.natAdd n j)
    have h1 : (mcMat A ^ 0) (Fin.natAdd n j) (Fin.natAdd n j) = 1 := by simp
    rw [h1, ENNReal.ofReal_one] at h0
    rw [← h0]
    refine measure_mono ?_
    intro ω hω
    exact ⟨0, by simp only [Set.mem_ofPred_eq] at hω; rw [hω]; exact abs_nat_absorbing C r hr lam hlam j⟩

end

section

lemma E1 {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (g : Fin n → ℝ) :
    ∫ ω, g (ω t).1 ∂(playMeasure C (trivial₁ n 1) (trivial₂ n 1) s) =
      ∑ k, (mcMat C ^ t) s k * g k := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have : ∫ ω, g (ω t).1 ∂P = ∫ x, g x ∂(P.map (fun a : Play n 1 1 => (a t).1)) := by
    rw [integral_map hs.aemeasurable (by exact (Measurable.of_discrete).aestronglyMeasurable)]
  rw [this, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.real, Measure.map_apply hs (measurableSet_singleton _)]
  have h1 : (fun a : Play n 1 1 => (a t).1) ⁻¹' {k} = {ω | (ω t).1 = k} := rfl
  rw [h1, hP, marg, ENNReal.toReal_ofReal (mcMat_pow_nonneg C t s k), smul_eq_mul]

lemma disc_expect {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (s : Fin n) :
    expect C (trivial₁ n 1) (trivial₂ n 1) s (discObj (mcReward r) lam) =
      (1 - lam) * ∑' t : ℕ, lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hm : ∀ t : ℕ, Measurable (fun ω : Play n 1 1 => lam ^ t * r (ω t).1) := fun t => by fun_prop
  have hb : ∀ t : ℕ, ∀ ω : Play n 1 1, ‖lam ^ t * r (ω t).1‖ ≤ lam ^ t := by
    intro t ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1 t) (hr _).1)]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) (hr _).2
  have hint : ∀ t : ℕ, Integrable (fun ω : Play n 1 1 => lam ^ t * r (ω t).1) P := fun t =>
    Integrable.of_bound (hm t).aestronglyMeasurable (lam ^ t) (Filter.Eventually.of_forall (hb t))
  have hE : ∀ t : ℕ, ∫ ω, lam ^ t * r (ω t).1 ∂P = lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
    intro t; rw [integral_const_mul, E1]
  have hn : ∀ t : ℕ, ∫ ω, ‖lam ^ t * r (ω t).1‖ ∂P = lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
    intro t
    rw [← hE t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1 t) (hr _).1)
  have hsum : Summable fun t : ℕ => ∫ ω, ‖lam ^ t * r (ω t).1‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun t => integral_nonneg fun ω => norm_nonneg _) (fun t => ?_)
      (summable_geometric_of_lt_one hlam.1 hlam.2)
    rw [hn t]
    have h1 : ∑ k, (mcMat C ^ t) s k * r k ≤ 1 := by
      calc ∑ k, (mcMat C ^ t) s k * r k ≤ ∑ k, (mcMat C ^ t) s k * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr k).2 (mcMat_pow_nonneg C t s k)
        _ = 1 := by simp [abs_pow_row_sum]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) h1
  show ∫ ω, (1 - lam) * ∑' t : ℕ, lam ^ t * r (ω t).1 ∂P = _
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hE]


variable {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (lam : ℝ)
  (hlam : 0 ≤ lam ∧ lam < 1)

lemma abs_top_marg (s : Fin n) (t : ℕ) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
      {ω | (ω t).1 = absTop n} =
    ENNReal.ofReal (∑ k ∈ Finset.range t, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) := by
  rw [marg]
  congr 1
  induction t with
  | zero => have := s.isLt; simp [absTop, Fin.ext_iff, Matrix.one_apply]; omega
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact abs_pow_cast_top C r hr lam hlam t s

lemma abs_top_absorb (t : ℕ) (s : Fin (n + 2)) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) s
      {ω | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} = 0 := by
  have hsub : {ω : Play (n + 2) 1 1 | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} ⊆
      ⋃ s' : {x : Fin (n + 2) // x ≠ absTop n},
        {ω : Play (n + 2) 1 1 | (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2))) ∧ (ω (t + 1)).1 = s'.1} := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨⟨(ω (t + 1)).1, hω.2⟩, ⟨by simpa using hω.1, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun s' => ?_)
  rw [joint_succ]
  simp only [Finset.sum_singleton]
  have : ((absChain C r hr lam hlam).δ (absTop n) 0 0).1 s'.1 = 0 := by
    have h := abs_nat_row C r hr lam hlam 0 s'.1
    simp only [mcMat, Matrix.of_apply] at h
    have h3 : s'.1 ≠ Fin.natAdd n 0 := s'.2
    show ((absChain C r hr lam hlam).δ (Fin.natAdd n 0) 0 0).1 s'.1 = 0
    rw [h]
    simp [h3]
  rw [this, ENNReal.ofReal_zero, zero_mul]


include hr hlam

lemma bterm_nonneg (s : Fin n) (k : ℕ) :
    0 ≤ lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j :=
  mul_nonneg (mul_nonneg (pow_nonneg hlam.1 k) (by linarith [hlam.2]))
    (Finset.sum_nonneg fun j _ => mul_nonneg (mcMat_pow_nonneg C k s j) (hr j).1)

lemma bterm_le (s : Fin n) (k : ℕ) :
    lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j ≤ lam ^ k * (1 - lam) := by
  have h1 : ∑ j, (mcMat C ^ k) s j * r j ≤ 1 := by
    calc ∑ j, (mcMat C ^ k) s j * r j ≤ ∑ j, (mcMat C ^ k) s j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j).2 (mcMat_pow_nonneg C k s j)
      _ = 1 := by simp [abs_pow_row_sum]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hlam.1 k) (by linarith [hlam.2])) h1

lemma bterm_summable (s : Fin n) :
    Summable fun k : ℕ => lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j :=
  Summable.of_nonneg_of_le (bterm_nonneg C r hr lam hlam s) (bterm_le C r hr lam hlam s)
    ((summable_geometric_of_lt_one hlam.1 hlam.2).mul_right _)

lemma reach_prob (s : Fin n) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
      {ω | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} =
    ENNReal.ofReal (∑' k : ℕ, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) := by
  set P := playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
    with hP
  set A : ℕ → Set (Play (n + 2) 1 1) := fun t => {ω | (ω t).1 = absTop n} with hA
  set G : Set (Play (n + 2) 1 1) := {ω | ∀ t, (ω t).1 = absTop n → (ω (t + 1)).1 = absTop n} with hG
  have hAm : ∀ t, MeasurableSet (A t) := fun t => by
    have := measSet (m := n + 2) t {absTop n}
    simpa [hA] using this
  have hGc : P Gᶜ = 0 := by
    have : Gᶜ ⊆ ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} := by
      intro ω hω
      simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, h1, h2⟩ := hω
      exact Set.mem_iUnion.2 ⟨t, h1, h2⟩
    exact measure_mono_null this (measure_iUnion_null fun t => abs_top_absorb C r hr lam hlam t _)
  have hE : {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} = ⋃ t, A t := by
    ext ω; simp [hA]
  have hmono : Monotone fun t => A t ∩ G := by
    refine monotone_nat_of_le_succ fun t ω hω => ⟨?_, hω.2⟩
    exact hω.2 t hω.1
  have hupper : P (⋃ t, A t) ≤ ⨆ t, P (A t) := by
    calc P (⋃ t, A t) ≤ P ((⋃ t, A t ∩ G) ∪ Gᶜ) := by
          refine measure_mono fun ω hω => ?_
          by_cases h : ω ∈ G
          · left; obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
            exact Set.mem_iUnion.2 ⟨t, ht, h⟩
          · right; exact h
      _ ≤ P (⋃ t, A t ∩ G) + P Gᶜ := measure_union_le _ _
      _ = ⨆ t, P (A t ∩ G) := by rw [hGc, add_zero]; exact hmono.measure_iUnion
      _ ≤ ⨆ t, P (A t) := iSup_mono fun t => measure_mono Set.inter_subset_left
  have hlower : ⨆ t, P (A t) ≤ P (⋃ t, A t) := iSup_le fun t => measure_mono (Set.subset_iUnion A t)
  have hAt : ∀ t, P (A t) = ENNReal.ofReal (∑ k ∈ Finset.range t, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) :=
    fun t => abs_top_marg C r hr lam hlam s t
  have hEq : P (⋃ t, A t) = ⨆ t, P (A t) := le_antisymm hupper hlower
  rw [hE, hEq]
  simp_rw [hAt]
  rw [ENNReal.ofReal_tsum_of_nonneg (bterm_nonneg C r hr lam hlam s) (bterm_summable C r hr lam hlam s),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => bterm_nonneg C r hr lam hlam s k]


lemma reach_value (s : Fin n) :
    reachValue (absChain C r hr lam hlam) {absTop n} (Fin.castAdd 2 s) =
      ∑' k : ℕ, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j := by
  unfold reachValue
  rw [value_triv]
  unfold expect
  set P := playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
    with hP
  have hEm : MeasurableSet {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} := by
    have : {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} =
        ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 ∈ (({absTop n} : Finset (Fin (n + 2))) : Set (Fin (n + 2)))} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  have hf : reachObj ({absTop n} : Finset (Fin (n + 2))) =
      Set.indicator {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} 1 := by
    funext ω
    unfold reachObj
    by_cases h : ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} from h)]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} from h)]
  rw [hf, integral_indicator_one hEm, Measure.real, hP, reach_prob C r hr lam hlam s,
    ENNReal.toReal_ofReal (tsum_nonneg (bterm_nonneg C r hr lam hlam s))]

end


theorem main {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ)
    (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    IsAbsorbingMC (absChain C r hr lam hlam) ∧
    ∀ s : Fin n, discValue C (mcReward r) lam s =
      reachValue (absChain C r hr lam hlam)
        {absTop n} (Fin.castAdd 2 s) := by
  refine ⟨abs_absorbing C r hr lam hlam, fun s => ?_⟩
  rw [reach_value C r hr lam hlam s]
  unfold discValue
  rw [value_triv, disc_expect C r hr lam hlam s,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  ring

end S63

namespace S64
namespace CSA64

variable {k : ℕ}

lemma mat_pow_nonneg {P : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, 0 ≤ P i j) (t : ℕ) (i j : Fin k) :
    0 ≤ (P ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (h l j)

/-- maximum principle -/
lemma max_principle (P : Matrix (Fin k) (Fin k) ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (Bd : Fin k → Prop) (w : Fin k → ℝ) (M : ℝ)
    (hb : ∀ s, Bd s → w s ≤ M)
    (hh : ∀ s, ¬ Bd s → w s = ∑ j, P s j * w j)
    (hr : ∀ s, ¬ Bd s → ∃ n b, Bd b ∧ 0 < (P ^ n) s b) : ∀ s, w s ≤ M := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨s1, hs1⟩ := hcon
  obtain ⟨s0, -, hmax⟩ := Finset.exists_max_image Finset.univ w ⟨s1, Finset.mem_univ _⟩
  have hm : M < w s0 := lt_of_lt_of_le hs1 (hmax s1 (Finset.mem_univ _))
  have key : ∀ n s, 0 < (P ^ n) s0 s → w s = w s0 := by
    intro n
    induction n with
    | zero =>
      intro s hs'
      simp [Matrix.one_apply] at hs'
      by_cases h : s0 = s
      · rw [h]
      · simp [h] at hs'
    | succ n ih =>
      intro s hs'
      rw [pow_succ, Matrix.mul_apply] at hs'
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < (P ^ n) s0 j * P j s := by
        by_contra hne
        push_neg at hne
        have := Finset.sum_nonpos (fun j hj => hne j hj)
        linarith
      have hpj : 0 < (P ^ n) s0 j := by
        by_contra h0
        push_neg at h0
        have : (P ^ n) s0 j * P j s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (hP j s)
        linarith
      have hps : 0 < P j s := by
        by_contra h0
        push_neg at h0
        have : (P ^ n) s0 j * P j s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hP n s0 j) h0
        linarith
      have hwj := ih j hpj
      have hnb : ¬ Bd j := fun hb' => by have := hb j hb'; linarith
      have hharm := hh j hnb
      have hz : ∑ l, P j l * (w s0 - w l) = 0 := by
        have : ∑ l, P j l * (w s0 - w l) = w s0 * ∑ l, P j l - ∑ l, P j l * w l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [this, hs j, ← hharm, hwj]; ring
      have hnn : ∀ l ∈ Finset.univ, 0 ≤ P j l * (w s0 - w l) :=
        fun l _ => mul_nonneg (hP j l) (by linarith [hmax l (Finset.mem_univ _)])
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz s (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
  have hnb0 : ¬ Bd s0 := fun hb' => by have := hb s0 hb'; linarith
  obtain ⟨n, b, hbb, hpos⟩ := hr s0 hnb0
  have := key n b hpos
  have := hb b hbb
  linarith


lemma id_lemma (i : Fin k) (ρ r A B : Fin k → ℝ) (hρ : ∑ j, ρ j = 1)
    (hr : ∀ j, r j = A j + B j * r i) (hri : r i = ∑ j, ρ j * r j) :
    r i * ∑ j ∈ Finset.univ.erase i, ρ j * (1 - B j) = ∑ j ∈ Finset.univ.erase i, ρ j * A j := by
  have h1 : ∑ j, ρ j * r j = ρ i * r i + ∑ j ∈ Finset.univ.erase i, ρ j * r j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ∑ j, ρ j = ρ i + ∑ j ∈ Finset.univ.erase i, ρ j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h3 : ∑ j ∈ Finset.univ.erase i, ρ j * r j =
      ∑ j ∈ Finset.univ.erase i, ρ j * A j + r i * ∑ j ∈ Finset.univ.erase i, ρ j * B j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hr j]; ring
  have h4 : ∑ j ∈ Finset.univ.erase i, ρ j * (1 - B j) =
      ∑ j ∈ Finset.univ.erase i, ρ j - ∑ j ∈ Finset.univ.erase i, ρ j * B j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  have : r i = ρ i * r i + (∑ j ∈ Finset.univ.erase i, ρ j * A j +
      r i * ∑ j ∈ Finset.univ.erase i, ρ j * B j) := by
    rw [← h3, ← h1, ← hri]
  have hsum : ∑ j ∈ Finset.univ.erase i, ρ j = 1 - ρ i := by linarith
  rw [hsum]
  nlinarith [this]

lemma row_lemma (P Q : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k → ℝ) (i : Fin k) (lam : ℝ)
    (hlam : 1 ≤ lam)
    (hP0 : ∀ a b, 0 ≤ P a b) (hP1 : ∀ a, ∑ b, P a b = 1)
    (hQ0 : ∀ a b, 0 ≤ Q a b) (hQ1 : ∀ a, ∑ b, Q a b = 1)
    (hrow : ∀ s, s ≠ i → ∀ j, Q s j = P s j)
    (hup : ∀ j, j ≠ i → Q i j ≤ lam * P i j) (hdn : ∀ j, j ≠ i → P i j ≤ lam * Q i j)
    (hp : ∀ s, p s = ∑ j, P s j * p j) (hq : ∀ s, q s = ∑ j, Q s j * q j)
    (hp0 : ∀ s, 0 ≤ p s) (hq0 : ∀ s, 0 ≤ q s)
    (hbd : ∀ a, P a a = 1 → p a = q a)
    (habs : ∀ s, ∃ n a, P a a = 1 ∧ 0 < (P ^ n) s a) :
    (∀ s, q s ≤ lam ^ 2 * p s) ∧ (∀ s, p s ≤ lam ^ 2 * q s) := by
  have hl0 : 0 < lam := by linarith
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  -- max principle packaged
  have mp : ∀ (v : Fin k → ℝ) (M : ℝ), (∀ s, (s = i ∨ P s s = 1) → v s ≤ M) →
      (∀ s, s ≠ i → v s = ∑ j, P s j * v j) → ∀ s, v s ≤ M := by
    intro v M hb hh
    refine max_principle P hP0 hP1 (fun s => s = i ∨ P s s = 1) v M hb ?_ ?_
    · intro s hs
      exact hh s (fun h => hs (Or.inl h))
    · intro s _
      obtain ⟨n, a, ha, hpos⟩ := habs s
      exact ⟨n, a, Or.inr ha, hpos⟩
  set w : Fin k → ℝ := fun s => q s - p s with hw
  set d := q i - p i with hd
  have hwh : ∀ s, s ≠ i → w s = ∑ j, P s j * w j := by
    intro s hsi
    have h1 := hq s
    have h2 := hp s
    simp_rw [hrow s hsi] at h1
    have : w s = ∑ j, P s j * q j - ∑ j, P s j * p j := by
      simp only [hw]; linarith
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hw]; ring
  have hwabs : ∀ a, P a a = 1 → w a = 0 := fun a ha => by simp only [hw]; linarith [hbd a ha]
  by_cases hd0 : d = 0
  · have hwi : w i = 0 := by simp only [hw]; exact hd0
    have h1 : ∀ s, w s ≤ 0 := mp w 0 (fun s hs => by
      rcases hs with h | h
      · rw [h, hwi]
      · rw [hwabs s h]) hwh
    have h2 : ∀ s, -w s ≤ 0 := mp (fun s => -w s) 0 (fun s hs => by
      rcases hs with h | h
      · rw [h, hwi]; simp
      · rw [hwabs s h]; simp) (fun s hs => by
        rw [hwh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring)
    have heq : ∀ s, q s = p s := fun s => by
      have := h1 s; have := h2 s; simp only [hw] at *; linarith
    constructor
    · intro s; rw [heq s]; nlinarith [hp0 s]
    · intro s; rw [heq s]; nlinarith [hp0 s]
  · have hiabs : ¬ P i i = 1 := fun h => hd0 (by have := hbd i h; simp only [hd]; linarith)
    set B : Fin k → ℝ := fun s => w s / d with hB
    have hBi : B i = 1 := by simp only [hB, hw]; exact div_self hd0
    have hBabs : ∀ a, P a a = 1 → B a = 0 := fun a ha => by simp only [hB]; rw [hwabs a ha]; simp
    have hBh : ∀ s, s ≠ i → B s = ∑ j, P s j * B j := by
      intro s hs
      simp only [hB]
      rw [hwh s hs, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB1 : ∀ s, B s ≤ 1 := mp B 1 (fun s hs => by
      rcases hs with h | h
      · rw [h, hBi]
      · rw [hBabs s h]; norm_num) hBh
    have hB0 : ∀ s, 0 ≤ B s := fun s => by
      have := mp (fun s => - B s) 0 (fun s hs => by
        rcases hs with h | h
        · rw [h, hBi]; norm_num
        · rw [hBabs s h]; simp) (fun s hs => by
        rw [hBh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring) s
      linarith
    set A : Fin k → ℝ := fun s => p s - p i * B s with hA
    have hAh : ∀ s, s ≠ i → A s = ∑ j, P s j * A j := by
      intro s hs
      simp only [hA]
      have : ∑ j, P s j * (p j - p i * B j) = ∑ j, P s j * p j - p i * ∑ j, P s j * B j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, ← hp s, ← hBh s hs]
    have hA0 : ∀ s, 0 ≤ A s := fun s => by
      have := mp (fun s => - A s) 0 (fun s hs => by
        rcases hs with h | h
        · rw [h]; simp only [hA, hBi]; norm_num
        · simp only [hA]; rw [hBabs s h]; linarith [hp0 s]) (fun s hs => by
        rw [hAh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring) s
      linarith
    have hpj : ∀ j, p j = A j + B j * p i := fun j => by simp only [hA]; ring
    have hqj : ∀ j, q j = A j + B j * q i := fun j => by
      have : w j = B j * d := by simp only [hB]; field_simp
      simp only [hw, hd, hA] at this ⊢
      linarith
    set Dn := ∑ j ∈ Finset.univ.erase i, P i j * (1 - B j) with hDn
    set Dn' := ∑ j ∈ Finset.univ.erase i, Q i j * (1 - B j) with hDn'
    set Nm := ∑ j ∈ Finset.univ.erase i, P i j * A j with hNm
    set Nm' := ∑ j ∈ Finset.univ.erase i, Q i j * A j with hNm'
    have eP : p i * Dn = Nm := id_lemma i (P i) p A B (hP1 i) hpj (hp i)
    have eQ : q i * Dn' = Nm' := id_lemma i (Q i) q A B (hQ1 i) hqj (hq i)
    have hDn0 : 0 ≤ Dn := Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (by linarith [hB1 j])
    have hDnpos : 0 < Dn := by
      rcases hDn0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hharm : B i = ∑ j, P i j * B j := by
          have h1 : ∑ j, P i j * B j = P i i * B i + ∑ j ∈ Finset.univ.erase i, P i j * B j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          have h2 : ∑ j, P i j = P i i + ∑ j ∈ Finset.univ.erase i, P i j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          have h4 : ∑ j ∈ Finset.univ.erase i, P i j * (1 - B j) =
              ∑ j ∈ Finset.univ.erase i, P i j - ∑ j ∈ Finset.univ.erase i, P i j * B j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have := hP1 i
          rw [h1, hBi]
          have h5 : Dn = 0 := h.symm
          rw [hDn] at h5
          linarith
        have := max_principle P hP0 hP1 (fun s => P s s = 1) B 0 (fun s hs => by rw [hBabs s hs])
          (fun s hs => by
            by_cases hsi : s = i
            · rw [hsi]; exact hharm
            · exact hBh s hsi)
          (fun s _ => habs s) i
        rw [hBi] at this
        linarith
    have hD1 : Dn ≤ lam * Dn' := by
      rw [hDn', Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have h1b : 0 ≤ 1 - B j := by linarith [hB1 j]
        calc P i j * (1 - B j) ≤ (lam * Q i j) * (1 - B j) := mul_le_mul_of_nonneg_right (hdn j hji) h1b
          _ = lam * (Q i j * (1 - B j)) := by ring
    have hD2 : Dn' ≤ lam * Dn := by
      rw [hDn, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have h1b : 0 ≤ 1 - B j := by linarith [hB1 j]
        calc Q i j * (1 - B j) ≤ (lam * P i j) * (1 - B j) := mul_le_mul_of_nonneg_right (hup j hji) h1b
          _ = lam * (P i j * (1 - B j)) := by ring
    have hN1 : Nm' ≤ lam * Nm := by
      rw [hNm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        calc Q i j * A j ≤ (lam * P i j) * A j := mul_le_mul_of_nonneg_right (hup j hji) (hA0 j)
          _ = lam * (P i j * A j) := by ring
    have hN2 : Nm ≤ lam * Nm' := by
      rw [hNm', Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        calc P i j * A j ≤ (lam * Q i j) * A j := mul_le_mul_of_nonneg_right (hdn j hji) (hA0 j)
          _ = lam * (Q i j * A j) := by ring
    have hDn'pos : 0 < Dn' := by
      by_contra h
      push_neg at h
      have : lam * Dn' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le h
      linarith
    have hqi : q i ≤ lam ^ 2 * p i := by
      have e1 : q i * Dn' ≤ lam ^ 2 * p i * Dn' := by
        calc q i * Dn' = Nm' := eQ
          _ ≤ lam * Nm := hN1
          _ = lam * (p i * Dn) := by rw [eP]
          _ ≤ lam * (p i * (lam * Dn')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 (hp0 i)) hl0.le
          _ = lam ^ 2 * p i * Dn' := by ring
      exact le_of_mul_le_mul_right e1 hDn'pos
    have hpi : p i ≤ lam ^ 2 * q i := by
      have e1 : p i * Dn ≤ lam ^ 2 * q i * Dn := by
        calc p i * Dn = Nm := eP
          _ ≤ lam * Nm' := hN2
          _ = lam * (q i * Dn') := by rw [eQ]
          _ ≤ lam * (q i * (lam * Dn)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 (hq0 i)) hl0.le
          _ = lam ^ 2 * q i * Dn := by ring
      exact le_of_mul_le_mul_right e1 hDnpos
    constructor
    · intro s
      have hBp : B s * p i ≤ p s := by simp only [hA] at hA0; linarith [hA0 s]
      have := hqj s
      have h2 : B s * q i ≤ B s * (lam ^ 2 * p i) := mul_le_mul_of_nonneg_left hqi (hB0 s)
      have h3 : 0 ≤ (lam ^ 2 - 1) * (p s - B s * p i) := mul_nonneg (by linarith) (by linarith)
      simp only [hA] at this
      nlinarith
    · intro s
      have hBq : B s * q i ≤ q s := by
        have := hA0 s
        have h := hqj s
        linarith
      have := hpj s
      have h2 : B s * p i ≤ B s * (lam ^ 2 * q i) := mul_le_mul_of_nonneg_left hpi (hB0 s)
      have h3 : 0 ≤ (lam ^ 2 - 1) * (q s - B s * q i) := mul_nonneg (by linarith) (by linarith)
      have hAs := hA0 s
      have h := hqj s
      nlinarith


section pvsec
variable (H : Matrix (Fin k) (Fin k) ℝ) (top : Fin k)

/-- absorption value as sup of the top column of powers -/
noncomputable def pv (s : Fin k) : ℝ := ⨆ t : ℕ, (H ^ t) s top

variable {H top}

lemma pow_row_sum (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (t : ℕ) (s : Fin k) :
    ∑ j, (H ^ t) s j = 1 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have : ∑ j, (H ^ (t + 1)) s j = ∑ l, (H ^ t) s l * ∑ j, H l j := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    simp_rw [hH1, mul_one]
    exact ih

lemma pow_le_one' (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (t : ℕ) (s j : Fin k) :
    (H ^ t) s j ≤ 1 := by
  have := pow_row_sum hH0 hH1 t s
  calc (H ^ t) s j ≤ ∑ l, (H ^ t) s l :=
        Finset.single_le_sum (f := fun l => (H ^ t) s l) (fun l _ => mat_pow_nonneg hH0 t s l)
          (Finset.mem_univ j)
    _ = 1 := this

lemma pow_top_mono (hH0 : ∀ i j, 0 ≤ H i j) (hT : H top top = 1) (t : ℕ) (s : Fin k) :
    (H ^ t) s top ≤ (H ^ (t + 1)) s top := by
  rw [pow_succ, Matrix.mul_apply]
  calc (H ^ t) s top = (H ^ t) s top * H top top := by rw [hT, mul_one]
    _ ≤ ∑ l, (H ^ t) s l * H l top :=
        Finset.single_le_sum (f := fun l => (H ^ t) s l * H l top)
          (fun l _ => mul_nonneg (mat_pow_nonneg hH0 t s l) (hH0 l top)) (Finset.mem_univ top)

lemma pv_tendsto (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (hT : H top top = 1)
    (s : Fin k) :
    Filter.Tendsto (fun t : ℕ => (H ^ t) s top) Filter.atTop (nhds (pv H top s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => pow_top_mono hH0 hT t s)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact pow_le_one' hH0 hH1 t s top⟩

lemma pv_nonneg (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (s : Fin k) :
    0 ≤ pv H top s :=
  le_ciSup_of_le ⟨1, by rintro _ ⟨t, rfl⟩; exact pow_le_one' hH0 hH1 t s top⟩ 0
    (mat_pow_nonneg hH0 0 s top)

lemma pv_le_one (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (s : Fin k) :
    pv H top s ≤ 1 :=
  ciSup_le fun t => pow_le_one' hH0 hH1 t s top

lemma pv_harm (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (hT : H top top = 1)
    (s : Fin k) : pv H top s = ∑ j, H s j * pv H top j := by
  have h1 := (pv_tendsto hH0 hH1 hT s).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun t : ℕ => ∑ j, H s j * (H ^ t) j top) Filter.atTop
      (nhds (∑ j, H s j * pv H top j)) :=
    tendsto_finset_sum _ fun j _ => (pv_tendsto hH0 hH1 hT j).const_mul _
  have h3 : ((fun t : ℕ => (H ^ t) s top) ∘ fun n : ℕ => n + 1) =
      fun t : ℕ => ∑ j, H s j * (H ^ t) j top := by
    funext t; simp only [Function.comp, pow_succ', Matrix.mul_apply]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

end pvsec


lemma row_one_off {H : Matrix (Fin k) (Fin k) ℝ} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) (l : Fin k) (hl : l ≠ a) : H a l = 0 := by
  have h1 : ∑ j, H a j = H a a + ∑ j ∈ Finset.univ.erase a, H a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have h2 := hH1 a
  have h3 : ∑ j ∈ Finset.univ.erase a, H a j = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hH0 a j)).1 h3 l
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
  exact this

lemma pow_abs {H : Matrix (Fin k) (Fin k) ℝ} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) (t : ℕ) (j : Fin k) :
    (H ^ t) a j = (1 : Matrix (Fin k) (Fin k) ℝ) a j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [ha, one_mul, ih]
    · intro l _ hl
      rw [row_one_off hH0 hH1 ha l hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h

lemma pv_abs {H : Matrix (Fin k) (Fin k) ℝ} {top : Fin k} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) :
    pv H top a = if a = top then 1 else 0 := by
  unfold pv
  simp_rw [pow_abs hH0 hH1 ha]
  rw [ciSup_const]
  simp [Matrix.one_apply]

lemma supp_pow {P Q : Matrix (Fin k) (Fin k) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j) (n : ℕ) (s j : Fin k) :
    0 < (P ^ n) s j ↔ 0 < (Q ^ n) s j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_pos_iff_of_nonneg (fun l _ => mul_nonneg (mat_pow_nonneg hP0 n s l) (hP0 l j)),
      Finset.sum_pos_iff_of_nonneg (fun l _ => mul_nonneg (mat_pow_nonneg hQ0 n s l) (hQ0 l j))]
    constructor
    · rintro ⟨l, hl, hpos⟩
      refine ⟨l, hl, ?_⟩
      have h1 : 0 < (P ^ n) s l := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonpos_of_nonneg h0 (hP0 l j); linarith
      have h2 : 0 < P l j := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hP0 n s l) h0; linarith
      exact mul_pos ((ih l).1 h1) ((hs l j).1 h2)
    · rintro ⟨l, hl, hpos⟩
      refine ⟨l, hl, ?_⟩
      have h1 : 0 < (Q ^ n) s l := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonpos_of_nonneg h0 (hQ0 l j); linarith
      have h2 : 0 < Q l j := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hQ0 n s l) h0; linarith
      exact mul_pos ((ih l).2 h1) ((hs l j).2 h2)

lemma abs_transfer {P Q : Matrix (Fin k) (Fin k) ℝ} (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j) {a : Fin k}
    (ha : P a a = 1) : Q a a = 1 := by
  have h1 : ∑ j, Q a j = Q a a + ∑ j ∈ Finset.univ.erase a, Q a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have h3 : ∑ j ∈ Finset.univ.erase a, Q a j = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hla : l ≠ a := Finset.ne_of_mem_erase hl
    have h0 : P a l = 0 := row_one_off hP0 hP1 ha l hla
    by_contra hne
    have : 0 < Q a l := lt_of_le_of_ne (hQ0 a l) (Ne.symm hne)
    have := (hs a l).2 this
    linarith
  have := hQ1 a
  linarith

/-- hybrid chain: first `m` rows from `Q`, the rest from `P` -/
def hyb (P Q : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s j => if s.val < m then Q s j else P s j

lemma hyb_chain (P Q : Matrix (Fin k) (Fin k) ℝ) (top : Fin k) (lam : ℝ) (hlam : 1 ≤ lam)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    (hPt : P top top = 1) (hQt : Q top top = 1)
    (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j)
    (hrat : ∀ s j, Q s j ≤ lam * P s j ∧ P s j ≤ lam * Q s j)
    (habs : ∀ s, ∃ n a, P a a = 1 ∧ 0 < (P ^ n) s a) :
    ∀ s, pv Q top s ≤ lam ^ (2 * k) * pv P top s ∧ pv P top s ≤ lam ^ (2 * k) * pv Q top s := by
  have H0 : ∀ m i j, 0 ≤ hyb P Q m i j := fun m i j => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQ0 i j
    · exact hP0 i j
  have H1 : ∀ m i, ∑ j, hyb P Q m i j = 1 := fun m i => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQ1 i
    · exact hP1 i
  have Ht : ∀ m, hyb P Q m top top = 1 := fun m => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQt
    · exact hPt
  have Hs : ∀ m s j, 0 < hyb P Q m s j ↔ 0 < P s j := fun m s j => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact (hs s j).symm
    · exact Iff.rfl
  have Hs' : ∀ m m' s j, 0 < hyb P Q m s j ↔ 0 < hyb P Q m' s j :=
    fun m m' s j => (Hs m s j).trans (Hs m' s j).symm
  have Habs : ∀ m s, ∃ n a, hyb P Q m a a = 1 ∧ 0 < (hyb P Q m ^ n) s a := by
    intro m s
    obtain ⟨n, a, ha, hpos⟩ := habs s
    refine ⟨n, a, abs_transfer hP0 hP1 (H0 m) (H1 m) (fun s j => (Hs m s j).symm) ha, ?_⟩
    exact (supp_pow hP0 (H0 m) (fun s j => (Hs m s j).symm) n s a).1 hpos
  have hl0 : 0 < lam := by linarith
  have key : ∀ m, m ≤ k → ∀ s, pv (hyb P Q m) top s ≤ lam ^ (2 * m) * pv P top s ∧
      pv P top s ≤ lam ^ (2 * m) * pv (hyb P Q m) top s := by
    intro m
    induction m with
    | zero =>
      intro _ s
      have : hyb P Q 0 = P := by
        funext s j; simp [hyb]
      rw [this]
      simp
    | succ m ih =>
      intro hm s
      have ih' := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      have hrow := row_lemma (hyb P Q m) (hyb P Q (m + 1)) (pv (hyb P Q m) top)
        (pv (hyb P Q (m + 1)) top) i lam hlam (H0 m) (H1 m) (H0 (m + 1)) (H1 (m + 1))
        (by
          intro s' hs' j
          have : ¬ s'.val = m := fun h => hs' (Fin.ext h)
          simp only [hyb, Matrix.of_apply]
          have h2 : (s'.val < m + 1) ↔ (s'.val < m) := by omega
          simp only [h2])
        (by
          intro j _
          simp only [hyb, Matrix.of_apply, i]
          simp
          exact (hrat i j).1)
        (by
          intro j _
          simp only [hyb, Matrix.of_apply, i]
          simp
          exact (hrat i j).2)
        (fun s' => pv_harm (H0 m) (H1 m) (Ht m) s')
        (fun s' => pv_harm (H0 (m + 1)) (H1 (m + 1)) (Ht (m + 1)) s')
        (fun s' => pv_nonneg (H0 m) (H1 m) s')
        (fun s' => pv_nonneg (H0 (m + 1)) (H1 (m + 1)) s')
        (by
          intro a ha
          have ha' : hyb P Q (m + 1) a a = 1 :=
            abs_transfer (H0 m) (H1 m) (H0 (m + 1)) (H1 (m + 1)) (Hs' m (m + 1)) ha
          rw [pv_abs (H0 m) (H1 m) ha, pv_abs (H0 (m + 1)) (H1 (m + 1)) ha'])
        (Habs m)
      obtain ⟨h1, h2⟩ := hrow
      obtain ⟨ih1, ih2⟩ := ih' s
      have hpow : lam ^ (2 * (m + 1)) = lam ^ 2 * lam ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
      have hp0 := pv_nonneg (top := top) (H0 m) (H1 m) s
      have hl2 : 0 ≤ lam ^ 2 := by positivity
      rw [hpow]
      constructor
      · calc pv (hyb P Q (m + 1)) top s ≤ lam ^ 2 * pv (hyb P Q m) top s := h1 s
          _ ≤ lam ^ 2 * (lam ^ (2 * m) * pv P top s) := mul_le_mul_of_nonneg_left ih1 hl2
          _ = lam ^ 2 * lam ^ (2 * m) * pv P top s := by ring
      · calc pv P top s ≤ lam ^ (2 * m) * pv (hyb P Q m) top s := ih2
          _ ≤ lam ^ (2 * m) * (lam ^ 2 * pv (hyb P Q (m + 1)) top s) :=
              mul_le_mul_of_nonneg_left (h2 s) (by positivity)
          _ = lam ^ 2 * lam ^ (2 * m) * pv (hyb P Q (m + 1)) top s := by ring
  have hk : hyb P Q k = Q := by
    funext s j; simp [hyb, s.isLt]
  have := key k le_rfl
  rw [hk] at this
  exact this

lemma numeric (e : ℝ) (he : 0 ≤ e) (h : 4 * (k : ℝ) * e < 1) :
    (1 + e) ^ (2 * k) - 1 ≤ 4 * k * e := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he4 : e < 1 / 4 := by nlinarith
  set n := 2 * k with hn
  have hnr : (n : ℝ) = 2 * k := by simp [hn]
  have hb : 1 + (n : ℝ) * (-e) ≤ (1 + -e) ^ n := one_add_mul_le_pow (by linarith) n
  have hmul : (1 + e) ^ n * (1 + -e) ^ n ≤ 1 := by
    rw [← mul_pow]
    have : (1 + e) * (1 + -e) ≤ 1 := by nlinarith
    exact pow_le_one₀ (by nlinarith) this
  set X := (1 + e) ^ n with hX
  have hX0 : 0 ≤ X := by positivity
  set x := (n : ℝ) * e with hx
  have hx2 : x < 1 / 2 := by rw [hx, hnr]; nlinarith
  have hxn : 0 ≤ x := by positivity
  have h1 : X * (1 - x) ≤ 1 := by
    calc X * (1 - x) = X * (1 + (n : ℝ) * (-e)) := by rw [hx]; ring
      _ ≤ X * (1 + -e) ^ n := mul_le_mul_of_nonneg_left hb hX0
      _ ≤ 1 := hmul
  have hX2 : X ≤ 2 := by nlinarith
  have : X - 1 ≤ x * X := by nlinarith
  have : x * X ≤ 2 * x := by nlinarith
  rw [hx, hnr] at *
  nlinarith

end CSA64

section

/-- transition matrix -/
def mcMat {n : ℕ} (C : CSG n 1 1) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (C.δ a 0 0).1 b

lemma mcMat_pow_nonneg {n : ℕ} (C : CSG n 1 1) (t : ℕ) (i j : Fin n) : 0 ≤ (mcMat C ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) ((C.δ k 0 0).2.1 j)

lemma toPMF_dirac0 : (Dist.dirac (0 : Fin 1)).toPMF = PMF.pure 0 := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [Dist.toPMF, Dist.dirac]

lemma stepPMF_triv {n : ℕ} (C : CSG n 1 1) (h : List (Stage n 1 1)) (cur : Stage n 1 1) :
    stepPMF C (trivial₁ n 1) (trivial₂ n 1) h cur =
      (C.δ cur.1 cur.2.1 cur.2.2).toPMF.map (fun s' => (s', (0 : Fin 1), (0 : Fin 1))) := by
  simp only [stepPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]; rfl

lemma step_triv {n : ℕ} (C : CSG n 1 1) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n 1 1) (s' : Fin n) :
    stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y {z | z.1 = s'} =
      ENNReal.ofReal ((C.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 0 0).1 s') := by
  have h1 : stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y =
      (stepPMF C (trivial₁ n 1) (trivial₂ n 1) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  rw [h1, stepPMF_triv]
  have hm : MeasurableSet {z : Stage n 1 1 | z.1 = s'} := by
    exact measurableSet_eq_fun measurable_fst measurable_const
  rw [PMF.toMeasure_map_apply _ _ _ (by fun_prop) hm]
  have : (fun s'' : Fin n => ((s'', (0 : Fin 1), (0 : Fin 1)) : Stage n 1 1)) ⁻¹' {z | z.1 = s'} = {s'} := by
    ext x; simp
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have e1 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 = 0 := Subsingleton.elim _ _
  have e2 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 = 0 := Subsingleton.elim _ _
  simp [Dist.toPMF, e1, e2]

lemma initPMF_triv {n : ℕ} (s : Fin n) :
    initPMF (trivial₁ n 1) (trivial₂ n 1) s = PMF.pure (s, (0 : Fin 1), (0 : Fin 1)) := by
  simp [initPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_map, PMF.pure_bind]

lemma marg_zero {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω 0).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ 0) s s') := by
  unfold playMeasure Kernel.trajMeasure
  have hm : MeasurableSet {ω : Play n 1 1 | (ω 0).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply 0)) measurable_const
  have e : {ω : Play n 1 1 | (ω 0).1 = s'} =
      (Preorder.frestrictLe 0) ⁻¹' {y | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) 0) := by fun_prop
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n 1 1 | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply _)) measurable_const
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_apply (by fun_prop) hm2, initPMF_triv, PMF.toMeasure_pure]
  rw [Measure.dirac_apply' _ (hm2.preimage (MeasurableEquiv.measurable _))]
  by_cases h : s = s'
  · subst h; simp [Set.indicator, MeasurableEquiv.piUnique]
  · simp [Set.indicator, MeasurableEquiv.piUnique, h]

lemma joint_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) (U : Finset (Fin n)) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      ∑ s'' ∈ U, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  set T := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hT
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n 1 1)
    (μ₀ := (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure)
    (κ := stepKernel C (trivial₁ n 1) (trivial₂ n 1)) (a := t)
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t) := by fun_prop
  have hg : Measurable (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) := by fun_prop
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U} :=
      (Set.toFinite (U : Set (Fin n))).measurableSet.preimage (by fun_prop)
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n 1 1 | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) ⁻¹'
        {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hT' : T = Kernel.trajMeasure (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure
      (stepKernel C (trivial₁ n 1) (trivial₂ n 1)) := rfl
  rw [← hT'] at hlem
  rw [e, ← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n 1 1,
      stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y (Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'}) =
      (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro y
    by_cases h : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = {z | z.1 = s'} := by
        ext z; simp [h]
      rw [this, step_triv]; simp [h]
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = ∅ := by
        ext z; simp [h]
      rw [this]; simp [h]
  rw [lintegral_congr h2]
  rw [lintegral_map (by fun_prop) hf]
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have h4 : ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        ((Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t a ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1) ∂T
      = ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) ((a t).1) ∂T := rfl
  rw [h4, ← lintegral_map (f := fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) (by fun_prop) hs,
    lintegral_fintype]
  have h5 : ∀ s'' : Fin n, (Measure.map (fun a : Play n 1 1 => (a t).1) T) {s''} = T {ω | (ω t).1 = s''} :=
    fun s'' => by rw [Measure.map_apply hs (measurableSet_singleton _)]; rfl
  simp_rw [h5, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma marg_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω (t + 1)).1 = s'} =
      ∑ s'' : Fin n, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  rw [← joint_succ C s s' t Finset.univ]
  congr 1; ext ω; simp

end

section
lemma marg {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ t) s s') := by
  induction t generalizing s' with
  | zero => exact marg_zero C s s'
  | succ t ih =>
    rw [marg_succ]
    simp_rw [ih]
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mcMat_pow_nonneg C t s k) (show 0 ≤ mcMat C k s' from (C.δ k 0 0).2.1 s'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (mcMat_pow_nonneg C t s k), mul_comm]
    rfl
end

section

instance dist1_subsingleton : Subsingleton (Dist 1) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have ha := a.2.2
  have hb := b.2.2
  simp at ha hb
  rw [ha, hb]

lemma value_triv {n : ℕ} (C : CSG n 1 1) (φ : Play n 1 1 → ℝ) (s : Fin n) :
    value C φ s = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
  have e : ∀ σ τ, expect C σ τ s φ = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
    intro σ τ
    rw [Subsingleton.elim σ (trivial₁ n 1), Subsingleton.elim τ (trivial₂ n 1)]
  haveI : Nonempty (Strategy₁ n 1 1) := ⟨trivial₁ n 1⟩
  haveI : Nonempty (Strategy₂ n 1 1) := ⟨trivial₂ n 1⟩
  simp only [value, e, ciInf_const, ciSup_const]

end


section

lemma mcMat_nonneg {n : ℕ} (C : CSG n 1 1) : ∀ i j, 0 ≤ mcMat C i j := fun i j => (C.δ i 0 0).2.1 j
lemma mcMat_sum {n : ℕ} (C : CSG n 1 1) : ∀ i, ∑ j, mcMat C i j = 1 := fun i => (C.δ i 0 0).2.2

lemma measSet {m : ℕ} (t : ℕ) (U : Set (Fin m)) :
    MeasurableSet {ω : Play m 1 1 | (ω t).1 ∈ U} :=
  (Set.toFinite U).measurableSet.preimage (by fun_prop)

lemma top_absorb_null {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} = 0 := by
  have hsub : {ω : Play n 1 1 | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} ⊆
      ⋃ s' : {x : Fin n // x ≠ top},
        {ω : Play n 1 1 | (ω t).1 ∈ ({top} : Finset (Fin n)) ∧ (ω (t + 1)).1 = s'.1} := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨⟨(ω (t + 1)).1, hω.2⟩, ⟨by simpa using hω.1, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun s' => ?_)
  rw [joint_succ]
  simp only [Finset.sum_singleton]
  have : (C.δ top 0 0).1 s'.1 = 0 :=
    CSA64.row_one_off (mcMat_nonneg C) (mcMat_sum C) (a := top) htop s'.1 s'.2
  rw [this, ENNReal.ofReal_zero, zero_mul]

lemma reach_prob_gen {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} =
    ⨆ t : ℕ, ENNReal.ofReal ((mcMat C ^ t) s top) := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  set A : ℕ → Set (Play n 1 1) := fun t => {ω | (ω t).1 = top} with hA
  set G : Set (Play n 1 1) := {ω | ∀ t, (ω t).1 = top → (ω (t + 1)).1 = top} with hG
  have hGc : P Gᶜ = 0 := by
    have : Gᶜ ⊆ ⋃ t, {ω : Play n 1 1 | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} := by
      intro ω hω
      simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, h1, h2⟩ := hω
      exact Set.mem_iUnion.2 ⟨t, h1, h2⟩
    exact measure_mono_null this (measure_iUnion_null fun t => top_absorb_null C top htop s t)
  have hE : {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} = ⋃ t, A t := by
    ext ω; simp [hA]
  have hmono : Monotone fun t => A t ∩ G := by
    refine monotone_nat_of_le_succ fun t ω hω => ⟨?_, hω.2⟩
    exact hω.2 t hω.1
  have hupper : P (⋃ t, A t) ≤ ⨆ t, P (A t) := by
    calc P (⋃ t, A t) ≤ P ((⋃ t, A t ∩ G) ∪ Gᶜ) := by
          refine measure_mono fun ω hω => ?_
          by_cases h : ω ∈ G
          · left; obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
            exact Set.mem_iUnion.2 ⟨t, ht, h⟩
          · right; exact h
      _ ≤ P (⋃ t, A t ∩ G) + P Gᶜ := measure_union_le _ _
      _ = ⨆ t, P (A t ∩ G) := by rw [hGc, add_zero]; exact hmono.measure_iUnion
      _ ≤ ⨆ t, P (A t) := iSup_mono fun t => measure_mono Set.inter_subset_left
  have hlower : ⨆ t, P (A t) ≤ P (⋃ t, A t) := iSup_le fun t => measure_mono (Set.subset_iUnion A t)
  rw [hE, le_antisymm hupper hlower]
  exact iSup_congr fun t => marg C s t top

lemma reach_value_gen {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) : reachValue C {top} s = CSA64.pv (mcMat C) top s := by
  unfold reachValue
  rw [value_triv]
  unfold expect
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hEm : MeasurableSet {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} := by
    have : {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} =
        ⋃ t, {ω : Play n 1 1 | (ω t).1 ∈ (({top} : Finset (Fin n)) : Set (Fin n))} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  have hf : reachObj ({top} : Finset (Fin n)) =
      Set.indicator {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} 1 := by
    funext ω
    unfold reachObj
    by_cases h : ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} from h)]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} from h)]
  rw [hf, integral_indicator_one hEm, Measure.real, hP, reach_prob_gen C top htop s]
  have hT : mcMat C top top = 1 := htop
  have h1 : (fun t : ℕ => ENNReal.ofReal ((mcMat C ^ t) s top)) = fun t => ENNReal.ofReal ((mcMat C ^ t) s top) := rfl
  have hmono : Monotone fun t : ℕ => ENNReal.ofReal ((mcMat C ^ t) s top) :=
    monotone_nat_of_le_succ fun t =>
      ENNReal.ofReal_le_ofReal (CSA64.pow_top_mono (mcMat_nonneg C) hT t s)
  have hlim1 := tendsto_atTop_iSup hmono
  have hlim2 := ENNReal.tendsto_ofReal (CSA64.pv_tendsto (mcMat_nonneg C) (mcMat_sum C) hT s)
  have heq : (⨆ t : ℕ, ENNReal.ofReal ((mcMat C ^ t) s top)) = ENNReal.ofReal (CSA64.pv (mcMat C) top s) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [heq, ENNReal.toReal_ofReal (CSA64.pv_nonneg (mcMat_nonneg C) (mcMat_sum C) s)]

lemma absorb_reach {n : ℕ} (C : CSG n 1 1) (hC : IsAbsorbingMC C) (s : Fin n) :
    ∃ m a, mcMat C a a = 1 ∧ 0 < (mcMat C ^ m) s a := by
  by_contra h
  push_neg at h
  have hsub : {ω : Play n 1 1 | ∃ t, IsAbsorbingState C (ω t).1} ⊆
      ⋃ t : ℕ, ⋃ a : {a : Fin n // IsAbsorbingState C a}, {ω : Play n 1 1 | (ω t).1 = a.1} := by
    intro ω ⟨t, ht⟩
    exact Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨⟨_, ht⟩, rfl⟩⟩
  have hnull : playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | ∃ t, IsAbsorbingState C (ω t).1} = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun t => measure_iUnion_null fun a => ?_)
    rw [marg]
    have h0 : (mcMat C ^ t) s a.1 = 0 := by
      have := h t a.1 a.2
      exact le_antisymm this (CSA64.mat_pow_nonneg (mcMat_nonneg C) t s a.1)
    rw [h0, ENNReal.ofReal_zero]
  have := hC s
  rw [hnull] at this
  exact zero_ne_one this

lemma rel_bound (x x' e : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : 0 ≤ e)
    (h : rel x x' ≤ ENNReal.ofReal e) :
    (0 < x ↔ 0 < x') ∧ x' ≤ (1 + e) * x ∧ x ≤ (1 + e) * x' := by
  unfold rel at h
  by_cases h0 : x = 0 ∧ x' = 0
  · obtain ⟨h1, h2⟩ := h0
    subst h1; subst h2
    simp [he]
  · rw [if_neg h0] at h
    by_cases h1 : x = 0 ∨ x' = 0
    · rw [if_pos h1] at h
      exact absurd h (by simp)
    · rw [if_neg h1] at h
      push_neg at h1
      have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm h1.1)
      have hxp' : 0 < x' := lt_of_le_of_ne hx' (Ne.symm h1.2)
      have h2 := (ENNReal.ofReal_le_ofReal_iff he).1 h
      have h3 : x / x' ≤ 1 + e := by
        have := le_max_left (x / x') (x' / x); linarith
      have h4 : x' / x ≤ 1 + e := by
        have := le_max_right (x / x') (x' / x); linarith
      refine ⟨⟨fun _ => hxp', fun _ => hxp⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hxp] at h4; linarith
      · rw [div_le_iff₀ hxp'] at h3; linarith

end

section

theorem main {k : ℕ} (C C' : CSG k 1 1) (top : Fin k) (hC : IsAbsorbingMC C)
    (hC' : IsAbsorbingMC C') (htop : IsAbsorbingState C top) (htop' : IsAbsorbingState C' top) :
    ∀ s, ENNReal.ofReal |reachValue C {top} s - reachValue C' {top} s| ≤
      4 * (k : ENNReal) * ⨆ s₀ : Fin k, ⨆ s' : Fin k,
        rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s') := by
  intro s
  set η : ENNReal := ⨆ s₀ : Fin k, ⨆ s' : Fin k, rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s') with hη
  have hkpos : 0 < k := C.hN
  rw [reach_value_gen C top htop, reach_value_gen C' top htop']
  have hP0 := mcMat_nonneg C
  have hP1 := mcMat_sum C
  have hQ0 := mcMat_nonneg C'
  have hQ1 := mcMat_sum C'
  have hp0 := CSA64.pv_nonneg (top := top) hP0 hP1 s
  have hp1 := CSA64.pv_le_one (top := top) hP0 hP1 s
  have hq0 := CSA64.pv_nonneg (top := top) hQ0 hQ1 s
  have hq1 := CSA64.pv_le_one (top := top) hQ0 hQ1 s
  by_cases hηt : η = ⊤
  · rw [hηt]
    have : (4 : ENNReal) * (k : ENNReal) ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      exact_mod_cast hkpos.ne'
    rw [ENNReal.mul_top this]
    exact le_top
  · set e := η.toReal with he
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    have hηe : η = ENNReal.ofReal e := (ENNReal.ofReal_toReal hηt).symm
    have hrhs : 4 * (k : ENNReal) * η = ENNReal.ofReal (4 * k * e) := by
      rw [hηe, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp
    rw [hrhs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h4 : 1 ≤ 4 * (k : ℝ) * e
    · rw [abs_le]; constructor <;> linarith
    · push_neg at h4
      have hrel : ∀ s₀ s' : Fin k, rel (mcMat C s₀ s') (mcMat C' s₀ s') ≤ ENNReal.ofReal e := by
        intro s₀ s'
        rw [← hηe]
        exact le_iSup_of_le s₀ (le_iSup (fun s' : Fin k => rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s')) s')
      have hb : ∀ s₀ s', _ := fun s₀ s' =>
        rel_bound _ _ e (hP0 s₀ s') (hQ0 s₀ s') he0 (hrel s₀ s')
      have hch := CSA64.hyb_chain (mcMat C) (mcMat C') top (1 + e) (by linarith) hP0 hP1 hQ0 hQ1
        htop htop'
        (fun s₀ j => (hb s₀ j).1)
        (fun s₀ j => ⟨(hb s₀ j).2.1, (hb s₀ j).2.2⟩)
        (absorb_reach C hC) s
      have hnum := CSA64.numeric (k := k) e he0 h4
      have hX : 1 ≤ (1 + e) ^ (2 * k) := one_le_pow₀ (by linarith)
      obtain ⟨c1, c2⟩ := hch
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith

end

end S64

namespace SH
section

section S1
variable {n mA mB : ℕ}

lemma stepKernel_fst (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n mA mB) (s' : Fin n) :
    stepKernel G σ τ t y {w | w.1 = s'} =
      ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s') := by
  have h1 : stepKernel G σ τ t y =
      (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  have hm : MeasurableSet {z : Stage n mA mB | z.1 = s'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [h1, stepPMF, PMF.toMeasure_bind_apply _ _ _ hm]
  have key : ∀ s'' : Fin n,
      ((σ (histOf y) s'').toPMF.bind fun a => (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).toMeasure
        {z | z.1 = s'} = if s'' = s' then 1 else 0 := by
    intro s''
    have hsup : ∀ w ∈ ((σ (histOf y) s'').toPMF.bind fun a =>
        (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).support, w.1 = s'' := by
      intro w hw
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
      obtain ⟨a, _, b, _, rfl⟩ := hw
      rfl
    by_cases h : s'' = s'
    · rw [if_pos h]
      refine (PMF.toMeasure_apply_eq_one_iff _ hm).mpr ?_
      intro w hw; simp [hsup w hw, h]
    · rw [if_neg h]
      refine (PMF.toMeasure_apply_eq_zero_iff _ hm).mpr ?_
      rw [Set.disjoint_left]
      intro w hw hw'; exact h ((hsup w hw).symm.trans hw')
  simp_rw [key]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq]
  simp [Dist.toPMF, PMF.ofFintype_apply]

end S1

instance playMeasure_prob' {n mA mB : ℕ} (G : CSG n mA mB) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) : IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

section S1b
variable {n mA mB : ℕ}

lemma prod_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB)) (hA : MeasurableSet A) :
    playMeasure G σ τ s {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} =
      ∫⁻ y, stepKernel G σ τ t y (Prod.mk y ⁻¹' A)
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t)) := by
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n mA mB)
    (μ₀ := (initPMF σ τ s).toMeasure) (κ := stepKernel G σ τ) (a := t)
  have hg : Measurable (fun x : Play n mA mB =>
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1))) := by fun_prop
  have hT' : playMeasure G σ τ s = Kernel.trajMeasure (initPMF σ τ s).toMeasure (stepKernel G σ τ) := rfl
  rw [← hT'] at hlem
  show playMeasure G σ τ s (_ ⁻¹' A) = _
  rw [← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]

lemma joint_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (z : Stage n mA mB) (s' : Fin n) :
    playMeasure G σ τ s {ω | ω t = z ∧ (ω (t + 1)).1 = s'} =
      ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s') * playMeasure G σ τ s {ω | ω t = z} := by
  set A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB) :=
    {p | p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z ∧ p.2.1 = s'} with hAdef
  have hA : MeasurableSet A := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB |
        p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
      measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} := by
    ext ω; simp [hAdef, Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) := by fun_prop
  have hB : MeasurableSet {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have e2 : {ω : Play n mA mB | ω t = z} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) ⁻¹'
        {y | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} := by
    ext ω; simp [Preorder.frestrictLe]
  rw [e, prod_step G σ τ s t A hA, e2, ← Measure.map_apply hf hB]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n mA mB,
      stepKernel G σ τ t y (Prod.mk y ⁻¹' A) =
      {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z}.indicator
        (fun _ => ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s')) y := by
    intro y
    by_cases h : y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z
    · have : Prod.mk y ⁻¹' A = {w | w.1 = s'} := by ext w; simp [hAdef, h]
      rw [this, stepKernel_fst, Set.indicator_of_mem (by exact h)]
      rw [h]
    · have : Prod.mk y ⁻¹' A = ∅ := by ext w; simp [hAdef, h]
      rw [this, Set.indicator_of_notMem (by exact h)]; simp
  simp_rw [h2]
  rw [lintegral_indicator hB, setLIntegral_const]

lemma bad_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Stage n mA mB)) (hW : ∀ y, stepKernel G σ τ t y W = 0) :
    playMeasure G σ τ s {ω | ω (t + 1) ∈ W} = 0 := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W} :=
    hWm.preimage measurable_snd
  have e : {ω : Play n mA mB | ω (t + 1) ∈ W} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
        {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W}} := rfl
  rw [e, prod_step G σ τ s t _ hA]
  simp [hW]

lemma init_marg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (W : Set (Stage n mA mB)) :
    playMeasure G σ τ s {ω | ω 0 ∈ W} = (initPMF σ τ s).toMeasure W := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  unfold playMeasure Kernel.trajMeasure
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) := by fun_prop
  have e : {ω : Play n mA mB | ω 0 ∈ W} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) ⁻¹'
        {y | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} := by
    ext ω; simp [Preorder.frestrictLe]
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n mA mB | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} :=
    hWm.preimage (measurable_pi_apply _)
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_apply (by fun_prop) hm2]
  congr 1

end S1b

section S2
variable {n mA mB : ℕ}

lemma meas_stage (t : ℕ) : Measurable (fun ω : Play n mA mB => ω t) := by fun_prop

lemma integrable_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    Integrable (fun ω : Play n mA mB => φ (ω t)) (playMeasure G σ τ s) := by
  have h : Integrable φ ((playMeasure G σ τ s).map (fun ω : Play n mA mB => ω t)) := Integrable.of_finite
  exact (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
    (meas_stage t).aemeasurable).mp h

lemma E_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ τ s) =
      ∑ z, φ z * (playMeasure G σ τ s {ω | ω t = z}).toReal := by
  set P := playMeasure G σ τ s with hP
  have : ∫ ω, φ (ω t) ∂P = ∫ x, φ x ∂(P.map (fun a : Play n mA mB => a t)) := by
    rw [integral_map (meas_stage t).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [this, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.real, Measure.map_apply (meas_stage t) (measurableSet_singleton _), smul_eq_mul, mul_comm]
  rfl

lemma E_succ (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) (t : ℕ) :
    ∫ ω, u (ω (t + 1)).1 ∂(playMeasure G σ τ s) =
      ∫ ω, (∑ s', (G.δ (ω t).1 (ω t).2.1 (ω t).2.2).1 s' * u s') ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have hs : Measurable (fun a : Play n mA mB => (a (t + 1)).1) := by fun_prop
  have h1 : ∫ ω, u (ω (t + 1)).1 ∂P = ∫ x, u x ∂(P.map (fun a : Play n mA mB => (a (t + 1)).1)) := by
    rw [integral_map hs.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [h1, integral_fintype (Integrable.of_finite)]
  have h3 : ∀ s' : Fin n, (P.map (fun a : Play n mA mB => (a (t + 1)).1)).real {s'} =
      ∑ z : Stage n mA mB, (G.δ z.1 z.2.1 z.2.2).1 s' * (P {ω | ω t = z}).toReal := by
    intro s'
    rw [Measure.real, Measure.map_apply hs (measurableSet_singleton _)]
    have e : (fun a : Play n mA mB => (a (t + 1)).1) ⁻¹' {s'} =
        ⋃ z ∈ (Finset.univ : Finset (Stage n mA mB)), {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} := by
      ext ω; simp
    rw [e, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hP, joint_gen, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((G.δ z.1 z.2.1 z.2.2).2.1 s')]
      · intro z _
        exact ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    · intro z _ z' _ hzz
      refine Set.disjoint_left.mpr fun ω h h' => hzz (h.1.symm.trans h'.1)
    · intro z _
      exact (measurableSet_eq_fun (meas_stage t) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  simp_rw [smul_eq_mul, h3]
  rw [E_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') t]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s' _ => by ring

end S2

section S3
variable {n mA mB : ℕ}

/-- one-step defect of `u` at stage `z` -/
def Dst (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (z : Stage n mA mB) : ℝ :=
  (1 - lam) * r z.1 z.2.1 z.2.2 + lam * (∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') - u z.1

lemma E_init (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) :
    ∫ ω, u (ω 0).1 ∂(playMeasure G σ τ s) = u s := by
  set P := playMeasure G σ τ s with hP
  have h0 : P {ω | ω 0 ∈ {z : Stage n mA mB | z.1 ≠ s}} = 0 := by
    rw [hP, init_marg]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [initPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, _, b, _, rfl⟩ := hw
    exact hw' rfl
  have hae : ∀ᵐ ω ∂P, (ω 0).1 = s := by
    rw [ae_iff]; simpa using h0
  rw [integral_congr_ae (g := fun _ => u s) (hae.mono fun ω h => by simp [h])]
  simp

lemma ident (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ N * u (ω N).1) ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have iS : ∀ M : ℕ, Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range M, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) P := fun M =>
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : ∀ M : ℕ, Integrable (fun ω : Play n mA mB => u (ω M).1) P := fun M =>
    integrable_stage G σ τ s (fun z => u z.1) M
  induction N with
  | zero => simpa using E_init G σ τ s u
  | succ N ih =>
    have iD : Integrable (fun ω : Play n mA mB => Dst G r lam u (ω N)) P := integrable_stage G σ τ s _ N
    have iDU : Integrable (fun ω : Play n mA mB => ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') P :=
      integrable_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') N
    have e : ∀ ω : Play n mA mB, (∑ t ∈ Finset.range (N + 1), (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ (N + 1) * u (ω (N + 1)).1) =
        (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N * u (ω N).1)
        + lam ^ N * Dst G r lam u (ω N) +
        lam ^ (N + 1) * (u (ω (N + 1)).1 - ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') := by
      intro ω; rw [Finset.sum_range_succ]; simp only [Dst]; ring
    simp_rw [e]
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_sub (iU _) iDU,
      E_succ, ih, Finset.sum_range_succ]
    · ring
    · exact (iS N).add ((iU N).const_mul _)
    · exact iD.const_mul _
    · exact ((iS N).add ((iU N).const_mul _)).add (iD.const_mul _)
    · exact ((iU _).sub iDU).const_mul _

end S3

section S4
variable {n mA mB : ℕ}

lemma disc_bounds (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (ω : Play n mA mB) (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 ≤ discObj r lam ω ∧
    discObj r lam ω ≤ ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N := by
  set f : ℕ → ℝ := fun t => lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (pow_nonneg h0 t) (hr _ _ _).1
  have hfl : ∀ t, f t ≤ lam ^ t := fun t => mul_le_of_le_one_right (pow_nonneg h0 t) (hr _ _ _).2
  have hg : Summable (fun t : ℕ => lam ^ t) := summable_geometric_of_lt_one h0 h1
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hfl hg
  have hsum := hs.sum_add_tsum_nat_add N
  have ht0 : 0 ≤ ∑' i, f (i + N) := tsum_nonneg fun i => hf0 _
  have hsN : Summable (fun i : ℕ => f (i + N)) := (summable_nat_add_iff N).mpr hs
  have ht1 : ∑' i, f (i + N) ≤ lam ^ N / (1 - lam) := by
    have : ∑' i : ℕ, lam ^ (i + N) = lam ^ N / (1 - lam) := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; field_simp
    rw [← this]
    exact Summable.tsum_le_tsum (fun i => hfl _) hsN ((summable_nat_add_iff N).mpr hg)
  have hd : discObj r lam ω = (1 - lam) * ∑' t, f t := rfl
  have hps : ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 =
      (1 - lam) * ∑ t ∈ Finset.range N, f t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; simp only [hf]; ring
  have h1' : 0 < 1 - lam := by linarith
  rw [hps, hd, ← hsum]
  constructor
  · nlinarith
  · have : (1 - lam) * ∑' i, f (i + N) ≤ lam ^ N := by
      calc (1 - lam) * ∑' i, f (i + N) ≤ (1 - lam) * (lam ^ N / (1 - lam)) :=
            mul_le_mul_of_nonneg_left ht1 h1'.le
        _ = lam ^ N := by field_simp
    nlinarith

lemma disc_integrable (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Integrable (discObj r lam) (playMeasure G σ τ s) := by
  have hm : Measurable (discObj r lam) := by
    refine measurable_of_tendsto_metrizable (f := fun N ω => ∑ t ∈ Finset.range N,
      (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (fun N => ?_) ?_
    · refine Finset.measurable_sum _ fun t _ => ?_
      exact (Measurable.of_discrete (f := fun z : Stage n mA mB => (1 - lam) * lam ^ t * r z.1 z.2.1 z.2.2)).comp
        (meas_stage t)
    · rw [tendsto_pi_nhds]
      intro ω
      have hl : Filter.Tendsto (fun N : ℕ => lam ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => discObj r lam ω - lam ^ N)
        (h := fun _ => discObj r lam ω) ?_ tendsto_const_nhds (fun N => ?_) (fun N => ?_)
      · simpa using (tendsto_const_nhds (x := discObj r lam ω)).sub hl
      · linarith [(disc_bounds r hr lam h0 h1 ω N).2]
      · exact (disc_bounds r hr lam h0 h1 ω N).1
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  have := disc_bounds r hr lam h0 h1 ω 0
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero] at this
  have hn : 0 ≤ discObj r lam ω := this.1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]; linarith [this.2]

end S4

section S5
variable {n mA mB : ℕ}

lemma ps_split (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
        ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)
      - lam ^ N * ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := by
  have h := ident G σ τ s r lam u N
  have iS : Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : Integrable (fun ω : Play n mA mB => u (ω N).1) (playMeasure G σ τ s) :=
    integrable_stage G σ τ s (fun z => u z.1) N
  rw [integral_add iS (iU.const_mul _), integral_const_mul] at h
  linarith

lemma upper_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu0 : ∀ s, 0 ≤ u s) (hD : ∀ t, ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0) :
    expect G σ τ s (discObj r lam) ≤ u s := by
  have key : ∀ N : ℕ, expect G σ τ s (discObj r lam) ≤ u s + lam ^ N := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : expect G σ τ s (discObj r lam) ≤
        ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N)
          ∂(playMeasure G σ τ s) :=
      integral_mono (disc_integrable G σ τ s r hr lam h0 h1) (iS.add (integrable_const _))
        fun ω => (disc_bounds r hr lam h0 h1 ω N).2
    rw [integral_add iS (integrable_const _), ps_split G σ τ s r lam u N] at hle
    have hu1 : (playMeasure G σ τ s).real Set.univ = 1 := by simp
    simp only [integral_const, hu1, smul_eq_mul, one_mul] at hle
    have h2 : 0 ≤ ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := integral_nonneg fun ω => hu0 _
    have h3 : ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0 :=
      Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 t) (hD t)
    nlinarith [mul_nonneg (pow_nonneg h0 N) h2]
  refine ge_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s + lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).add (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

lemma lower_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu1 : ∀ s, u s ≤ 1) (hD : ∀ t, 0 ≤ ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)) :
    u s ≤ expect G σ τ s (discObj r lam) := by
  have key : ∀ N : ℕ, u s - lam ^ N ≤ expect G σ τ s (discObj r lam) := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
          ∂(playMeasure G σ τ s) ≤ expect G σ τ s (discObj r lam) :=
      integral_mono iS (disc_integrable G σ τ s r hr lam h0 h1) fun ω => (disc_bounds r hr lam h0 h1 ω N).1
    rw [ps_split G σ τ s r lam u N] at hle
    have h2 : ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ 1 := by
      calc ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ ∫ ω, (1 : ℝ) ∂(playMeasure G σ τ s) :=
            integral_mono (integrable_stage G σ τ s (fun z => u z.1) N) (integrable_const _) fun ω => hu1 _
        _ = 1 := by simp
    have h3 : 0 ≤ ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg h0 t) (hD t)
    nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 N)]
  refine le_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s - lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

end S5

section S6
variable {n mA mB : ℕ}

lemma ae_good (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (W : Set (Stage n mA mB))
    (hW : ∀ h s' a b, a ∈ (σ h s').toPMF.support → b ∈ (τ h s').toPMF.support → (s', a, b) ∉ W) (t : ℕ) :
    playMeasure G σ τ s {ω | ω t ∈ W} = 0 := by
  cases t with
  | zero =>
    rw [init_marg]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [initPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact hW [] s a b ha hb hw'
  | succ t =>
    refine bad_step G σ τ s t W fun y => ?_
    have h1 : stepKernel G σ τ t y =
      (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
    rw [h1]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [stepPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨s', _, a, ha, b, hb, rfl⟩ := hw
    exact hW _ s' a b ha hb hw'

lemma dsum_le {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (M : ℝ) (h : ∀ i, ρ i ≤ M) : ∑ i, μ.1 i * ρ i ≤ M := by
  calc ∑ i, μ.1 i * ρ i ≤ ∑ i, μ.1 i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = M := by rw [← Finset.sum_mul, μ.2.2, one_mul]

lemma dsum_ge {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (m : ℝ) (h : ∀ i, m ≤ ρ i) : m ≤ ∑ i, μ.1 i * ρ i := by
  calc m = ∑ i, μ.1 i * m := by rw [← Finset.sum_mul, μ.2.2, one_mul]
    _ ≤ ∑ i, μ.1 i * ρ i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)

lemma dsum_dist {k : ℕ} (μ : Dist k) (ρ ρ' : Fin k → ℝ) (d : ℝ) (h : ∀ i, |ρ i - ρ' i| ≤ d) :
    |∑ i, μ.1 i * ρ i - ∑ i, μ.1 i * ρ' i| ≤ d := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (μ.1 i * ρ i - μ.1 i * ρ' i)| ≤ ∑ i, |μ.1 i * ρ i - μ.1 i * ρ' i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, μ.1 i * d := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (μ.2.1 i)]
        exact mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = d := by rw [← Finset.sum_mul, μ.2.2, one_mul]

/-- abstract Banach fixed point with `[0,1]` range -/
lemma fix_exists (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) (hN : 0 < n) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (hd : ∀ ρ ρ' s, |Ψ ρ s - Ψ ρ' s| ≤ lam * dist ρ ρ')
    (hle : ∀ ρ M s, (∀ s', ρ s' ≤ M) → Ψ ρ s ≤ (1 - lam) + lam * M)
    (hge : ∀ ρ m s, (∀ s', m ≤ ρ s') → lam * m ≤ Ψ ρ s) :
    ∃ u : Fin n → ℝ, Ψ u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  have : Nonempty (Fin n → ℝ) := ⟨fun _ => 0⟩
  have hK : ((Real.toNNReal lam : NNReal) : ℝ) = lam := Real.coe_toNNReal _ h0
  have hc : ContractingWith (Real.toNNReal lam) Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hK]; simpa using h1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [hK]
    refine (dist_pi_le_iff (by positivity)).mpr fun s => ?_
    rw [Real.dist_eq]; exact hd x y s
  refine ⟨ContractingWith.fixedPoint Ψ hc, ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc, ?_⟩
  set u := ContractingWith.fixedPoint Ψ hc
  have hfix : Ψ u = u := ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc
  have : Nonempty (Fin n) := ⟨⟨0, hN⟩⟩
  obtain ⟨smax, _, hmax⟩ := Finset.exists_max_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨smin, _, hmin⟩ := Finset.exists_min_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hM : u smax ≤ 1 := by
    have := hle u (u smax) smax fun s' => hmax s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  have hm : 0 ≤ u smin := by
    have := hge u (u smin) smin fun s' => hmin s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  intro s
  exact ⟨le_trans hm (hmin s (Finset.mem_univ _)), le_trans (hmax s (Finset.mem_univ _)) hM⟩

end S6

section S10
variable {n mA mB : ℕ}

/-- expectation of `F` under a PMF on a finite type -/
def pexp {X : Type*} [Fintype X] (p : PMF X) (F : X → ℝ) : ℝ := ∑ x, F x * (p x).toReal

lemma pexp_pure {X : Type*} [Fintype X] [DecidableEq X] (a : X) (F : X → ℝ) :
    pexp (PMF.pure a) F = F a := by
  simp only [pexp, PMF.pure_apply]
  simp [apply_ite ENNReal.toReal]

lemma pexp_bind {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (f : X → PMF Y) (F : Y → ℝ) :
    pexp (p.bind f) F = ∑ x, (p x).toReal * pexp (f x) F := by
  have h : ∀ y, ((p.bind f) y).toReal = ∑ x, (p x).toReal * (f x y).toReal := by
    intro y
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
    · intro x _; exact ENNReal.mul_ne_top (p.apply_ne_top x) ((f x).apply_ne_top y)
  simp only [pexp, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma pexp_map {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (p : PMF X) (g : X → Y) (F : Y → ℝ) :
    pexp (p.map g) F = ∑ x, (p x).toReal * F (g x) := by
  have : p.map g = p.bind (PMF.pure ∘ g) := rfl
  rw [this, pexp_bind]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply, pexp_pure]

lemma pexp_toPMF {k : ℕ} (μ : Dist k) (F : Fin k → ℝ) : pexp μ.toPMF F = ∑ i, F i * μ.1 i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Dist.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (μ.2.1 i)]

lemma pexp_init (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) (F : Stage n mA mB → ℝ) :
    pexp (initPMF σ τ s) F = ∑ a, (σ [] s).1 a * ∑ b, (τ [] s).1 b * F (s, a, b) := by
  classical
  unfold initPMF
  rw [pexp_bind]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pexp_map]
  have h1 : ((σ [] s).toPMF a).toReal = (σ [] s).1 a := by
    simp [Dist.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((σ [] s).2.1 a)]
  have h2 : ∀ b, ((τ [] s).toPMF b).toReal = (τ [] s).1 b := fun b => by
    simp [Dist.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((τ [] s).2.1 b)]
  simp only [h1, h2]

lemma pexp_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (h : List (Stage n mA mB)) (cur : Stage n mA mB) (F : Stage n mA mB → ℝ) :
    pexp (stepPMF G σ τ h cur) F = ∑ s', (G.δ cur.1 cur.2.1 cur.2.2).1 s' *
      ∑ a, (σ h s').1 a * ∑ b, (τ h s').1 b * F (s', a, b) := by
  classical
  unfold stepPMF
  rw [pexp_bind]
  have hd : ∀ (k : ℕ) (μ : Dist k) (i : Fin k), (μ.toPMF i).toReal = μ.1 i := fun k μ i => by
    simp [Dist.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (μ.2.1 i)]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [hd, pexp_bind]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pexp_map, hd]
  simp only [hd]

/-- If at every history the one-step expectation of `F` is nonnegative, so is `E[F(ω t)]`. -/
lemma E_nonneg_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (F : Stage n mA mB → ℝ)
    (hF : ∀ h s', 0 ≤ ∑ a, (σ h s').1 a * ∑ b, (τ h s').1 b * F (s', a, b)) (t : ℕ) :
    0 ≤ ∫ ω, F (ω t) ∂(playMeasure G σ τ s) := by
  classical
  rw [E_stage]
  cases t with
  | zero =>
    have : ∀ w : Stage n mA mB, (playMeasure G σ τ s {ω | ω 0 = w}).toReal = ((initPMF σ τ s) w).toReal := by
      intro w
      have := init_marg G σ τ s {w}
      simp only [Set.mem_singleton_iff] at this
      rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp_rw [this]
    have e : ∑ w : Stage n mA mB, F w * ((initPMF σ τ s) w).toReal = pexp (initPMF σ τ s) F := rfl
    rw [e, pexp_init]
    exact hF [] s
  | succ t =>
    set m := (playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) with hm
    have key : ∀ w : Stage n mA mB, (playMeasure G σ τ s {ω | ω (t + 1) = w}).toReal =
        ∑ y : (i : Finset.Iic t) → Stage n mA mB,
          (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) w).toReal * (m {y}).toReal := by
      intro w
      have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 = w} :=
        measurableSet_eq_fun measurable_snd measurable_const
      have h := prod_step G σ τ s t _ hA
      have e : {ω : Play n mA mB | ω (t + 1) = w} = {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
          {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 = w}} := rfl
      rw [e, h, lintegral_fintype, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_mul]
        congr 2
        have e2 : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 = w} = {w} := by
          ext w'; simp
        rw [e2]
        show (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure {w} = _
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      · intro y _
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    simp_rw [key, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun y _ => ?_
    have : ∑ w : Stage n mA mB, F w * ((stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) w).toReal =
        pexp (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) F := rfl
    have h2 : 0 ≤ pexp (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) F := by
      rw [pexp_step]
      exact Finset.sum_nonneg fun s' _ => mul_nonneg ((G.δ _ _ _).2.1 s') (hF _ s')
    calc (0 : ℝ) ≤ pexp (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) F * (m {y}).toReal :=
          mul_nonneg h2 ENNReal.toReal_nonneg
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by ring

end S10

section S11
open Set

/-- a linear functional given by coefficients -/
def linFun {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, c i * y i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma linFun_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (y : ι → ℝ) : linFun c y = ∑ i, c i * y i := rfl

/-- finite matrix game, saddle form (von Neumann via Sion) -/
lemma matrix_game {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) :
    ∃ w : ℝ, (∃ x : Dist k, ∀ b, w ≤ ∑ a, x.1 a * M a b) ∧
      (∃ y : Dist l, ∀ a, ∑ b, y.1 b * M a b ≤ w) := by
  classical
  let f : (Fin l → ℝ) → (Fin k → ℝ) → ℝ := fun y x => ∑ b, y b * ∑ a, x a * M a b
  have f1 : ∀ y x, f y x = ∑ a, x a * ∑ b, y b * M a b := by
    intro y x
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hX : (stdSimplex ℝ (Fin l)).Nonempty := ⟨_, single_mem_stdSimplex ℝ (⟨0, hl⟩ : Fin l)⟩
  have hY : (stdSimplex ℝ (Fin k)).Nonempty := ⟨_, single_mem_stdSimplex ℝ (⟨0, hk⟩ : Fin k)⟩
  have hcont1 : ∀ x : Fin k → ℝ, Continuous (fun y : Fin l → ℝ => f y x) := fun x =>
    continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const
  have hcont2 : ∀ y : Fin l → ℝ, Continuous (fun x : Fin k → ℝ => f y x) := fun y => by
    simp_rw [f1]
    exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  have hfy' : ∀ x ∈ stdSimplex ℝ (Fin k), QuasiconvexOn ℝ (stdSimplex ℝ (Fin l)) fun y => f y x := by
    intro x _
    have : (fun y : Fin l → ℝ => f y x) = linFun (fun b => ∑ a, x a * M a b) := by
      funext y; simp only [f, linFun_apply]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    exact ((linFun _).convexOn (convex_stdSimplex ℝ _)).quasiconvexOn
  have hfx' : ∀ y ∈ stdSimplex ℝ (Fin l), QuasiconcaveOn ℝ (stdSimplex ℝ (Fin k)) fun x => f y x := by
    intro y _
    have : (fun x : Fin k → ℝ => f y x) = linFun (fun a => ∑ b, y b * M a b) := by
      funext x; simp only [f1, linFun_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [this]
    exact ((linFun _).concaveOn (convex_stdSimplex ℝ _)).quasiconcaveOn
  obtain ⟨ys, hys, xs, hxs, hsad⟩ := Sion.exists_isSaddlePointOn (f := f) hX (convex_stdSimplex ℝ _)
    (isCompact_stdSimplex ℝ (Fin l))
    (fun x _ => (hcont1 x).lowerSemicontinuous.lowerSemicontinuousOn _) hfy'
    (convex_stdSimplex ℝ _) hY (isCompact_stdSimplex ℝ (Fin k))
    (fun y _ => (hcont2 y).upperSemicontinuous.upperSemicontinuousOn _) hfx'
  refine ⟨f ys xs, ⟨⟨xs, hxs.1, hxs.2⟩, fun b => ?_⟩, ⟨⟨ys, hys.1, hys.2⟩, fun a => ?_⟩⟩
  · have h := hsad (Pi.single b 1) (single_mem_stdSimplex ℝ b) xs hxs
    have e : f (Pi.single b 1) xs = ∑ a, xs a * M a b := by
      simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul]
      simp
    have h' := hsad ys hys xs hxs
    rw [e] at h
    simpa using h
  · have h := hsad ys hys (Pi.single a 1) (single_mem_stdSimplex ℝ a)
    have e : f ys (Pi.single a 1) = ∑ b, ys b * M a b := by
      rw [f1]; simp [Pi.single_apply]
    rw [e] at h
    exact h

/-- the value of the matrix game -/
def matVal {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) : ℝ :=
  Classical.choose (matrix_game hk hl M)

lemma matVal_spec {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) :
    (∃ x : Dist k, ∀ b, matVal hk hl M ≤ ∑ a, x.1 a * M a b) ∧
      (∃ y : Dist l, ∀ a, ∑ b, y.1 b * M a b ≤ matVal hk hl M) :=
  Classical.choose_spec (matrix_game hk hl M)

lemma matVal_unique {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) (w : ℝ)
    (x : Dist k) (hx : ∀ b, w ≤ ∑ a, x.1 a * M a b) (y : Dist l) (hy : ∀ a, ∑ b, y.1 b * M a b ≤ w) :
    matVal hk hl M = w := by
  obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ := matVal_spec hk hl M
  have cross : ∀ (x : Dist k) (y : Dist l), ∑ b, y.1 b * (∑ a, x.1 a * M a b) =
      ∑ a, x.1 a * ∑ b, y.1 b * M a b := by
    intro x y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : matVal hk hl M ≤ w := by
    calc matVal hk hl M ≤ ∑ b, y.1 b * (∑ a, x0.1 a * M a b) := dsum_ge y _ _ hx0
      _ = ∑ a, x0.1 a * ∑ b, y.1 b * M a b := cross x0 y
      _ ≤ w := dsum_le x0 _ _ hy
  have h2 : w ≤ matVal hk hl M := by
    calc w ≤ ∑ b, y0.1 b * (∑ a, x.1 a * M a b) := dsum_ge y0 _ _ hx
      _ = ∑ a, x.1 a * ∑ b, y0.1 b * M a b := cross x y0
      _ ≤ matVal hk hl M := dsum_le x _ _ hy0
  exact le_antisymm h1 h2

lemma matVal_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) (c : ℝ)
    (h : ∀ a b, M a b ≤ c) : matVal hk hl M ≤ c := by
  obtain ⟨⟨x, hx⟩, _⟩ := matVal_spec hk hl M
  exact (hx ⟨0, hl⟩).trans (dsum_le x _ _ fun a => h a _)

lemma matVal_ge {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M : Fin k → Fin l → ℝ) (c : ℝ)
    (h : ∀ a b, c ≤ M a b) : c ≤ matVal hk hl M := by
  obtain ⟨_, ⟨y, hy⟩⟩ := matVal_spec hk hl M
  exact (dsum_ge y _ _ fun b => h ⟨0, hk⟩ b).trans (hy ⟨0, hk⟩)

lemma matVal_lip {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (M M' : Fin k → Fin l → ℝ) (d : ℝ)
    (h : ∀ a b, |M a b - M' a b| ≤ d) : |matVal hk hl M - matVal hk hl M'| ≤ d := by
  have one : ∀ (M M' : Fin k → Fin l → ℝ), (∀ a b, |M a b - M' a b| ≤ d) →
      matVal hk hl M - d ≤ matVal hk hl M' := by
    intro M M' h
    obtain ⟨⟨x, hx⟩, _⟩ := matVal_spec hk hl M
    obtain ⟨_, ⟨y', hy'⟩⟩ := matVal_spec hk hl M'
    have h1 : ∀ b, matVal hk hl M - d ≤ ∑ a, x.1 a * M' a b := by
      intro b
      have : ∑ a, x.1 a * M a b - ∑ a, x.1 a * M' a b ≤ d := (le_abs_self _).trans (dsum_dist x _ _ d fun a => h a b)
      linarith [hx b]
    calc matVal hk hl M - d ≤ ∑ b, y'.1 b * (∑ a, x.1 a * M' a b) := dsum_ge y' _ _ h1
      _ = ∑ a, x.1 a * ∑ b, y'.1 b * M' a b := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ ≤ matVal hk hl M' := dsum_le x _ _ hy'
  rw [abs_le]
  constructor
  · have := one M' M fun a b => by rw [abs_sub_comm]; exact h a b
    linarith
  · have := one M M' h
    linarith

end S11

section S12
variable {n mA mB : ℕ}

/-- The payoff matrix `M_u(s)(a,b) = (1-λ) r(s,a,b) + λ ∑_{s'} δ(s,a,b)(s') u(s')`. -/
def Msh (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (s : Fin n) :
    Fin mA → Fin mB → ℝ :=
  fun a b => (1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * u s'

/-- The Shapley operator `Ψ(u)(s) = val(M_u(s))`. -/
def shap (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (s : Fin n) : ℝ :=
  matVal G.hA G.hB (Msh G r lam u s)

lemma shap_fix (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) :
    ∃ u : Fin n → ℝ, shap G r lam u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  refine fix_exists (shap G r lam) G.hN lam h0 h1 ?_ ?_ ?_
  · intro ρ ρ' s
    have := matVal_lip G.hA G.hB (Msh G r lam ρ s) (Msh G r lam ρ' s) (lam * dist ρ ρ') fun a b => by
      have hd := dsum_dist (G.δ s a b) ρ ρ' (dist ρ ρ') fun i => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist ρ ρ' i
      have e : Msh G r lam ρ s a b - Msh G r lam ρ' s a b =
          lam * (∑ s', (G.δ s a b).1 s' * ρ s' - ∑ s', (G.δ s a b).1 s' * ρ' s') := by
        simp only [Msh]; ring
      rw [e, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left hd h0
    exact this
  · intro ρ M s hρ
    refine matVal_le G.hA G.hB _ _ fun a b => ?_
    have := dsum_le (G.δ s a b) ρ M hρ
    have := (hr s a b).2
    simp only [Msh]
    nlinarith
  · intro ρ m s hρ
    refine matVal_ge G.hA G.hB _ _ fun a b => ?_
    have := dsum_ge (G.δ s a b) ρ m hρ
    have := (hr s a b).1
    simp only [Msh]
    nlinarith

lemma bil_sum {k l : ℕ} (x : Dist k) (y : Dist l) (M : Fin k → Fin l → ℝ) (c : ℝ) :
    ∑ a, x.1 a * ∑ b, y.1 b * (M a b - c) = ∑ a, x.1 a * ∑ b, y.1 b * M a b - c := by
  have : ∀ a, ∑ b, y.1 b * (M a b - c) = ∑ b, y.1 b * M a b - c := by
    intro a
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, y.2.2, one_mul]
  simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.2.2, one_mul]

lemma bil_ge {k l : ℕ} (x : Dist k) (y : Dist l) (M : Fin k → Fin l → ℝ) (c : ℝ)
    (hx : ∀ b, c ≤ ∑ a, x.1 a * M a b) : 0 ≤ ∑ a, x.1 a * ∑ b, y.1 b * (M a b - c) := by
  rw [bil_sum]
  have : ∑ a, x.1 a * ∑ b, y.1 b * M a b = ∑ b, y.1 b * ∑ a, x.1 a * M a b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  linarith [dsum_ge y (fun b => ∑ a, x.1 a * M a b) c hx]

lemma bil_le {k l : ℕ} (x : Dist k) (y : Dist l) (M : Fin k → Fin l → ℝ) (c : ℝ)
    (hy : ∀ a, ∑ b, y.1 b * M a b ≤ c) : ∑ a, x.1 a * ∑ b, y.1 b * (M a b - c) ≤ 0 := by
  rw [bil_sum]
  linarith [dsum_le x (fun a => ∑ b, y.1 b * M a b) c hy]

lemma E_nonpos_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (F : Stage n mA mB → ℝ)
    (hF : ∀ h s', ∑ a, (σ h s').1 a * ∑ b, (τ h s').1 b * F (s', a, b) ≤ 0) (t : ℕ) :
    ∫ ω, F (ω t) ∂(playMeasure G σ τ s) ≤ 0 := by
  have := E_nonneg_gen G σ τ s (fun z => - F z) (fun h s' => by
    have := hF h s'
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith) t
  rw [integral_neg] at this
  linarith

lemma expect_nonneg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 ≤ expect G σ τ s (discObj r lam) := by
  refine integral_nonneg fun ω => ?_
  have := (disc_bounds r hr lam h0 h1 ω 0).1
  simpa using this

end S12

section S13
variable {n mA mB : ℕ}

/-- **C1 + C2** (Shapley). -/
theorem shapley_main (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ (u : Fin n → ℝ) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB),
      (∀ s, 0 ≤ u s ∧ u s ≤ 1) ∧
      (∀ s, u s = matVal G.hA G.hB (Msh G r lam u s)) ∧
      (∀ s b, u s ≤ ∑ a, (σ s).1 a * ((1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * u s')) ∧
      (∀ s a, ∑ b, (τ s).1 b * ((1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * u s') ≤ u s) ∧
      (∀ (τ' : Strategy₂ n mA mB) s, u s ≤ expect G (Stationary₁.toStrategy σ mB) τ' s (discObj r lam)) ∧
      (∀ (σ' : Strategy₁ n mA mB) s, expect G σ' (Stationary₂.toStrategy τ mA) s (discObj r lam) ≤ u s) ∧
      (∀ s, discValue G r lam s = u s) := by
  classical
  obtain ⟨u, hu, hb⟩ := shap_fix G r hr lam h0 h1
  have hus : ∀ s, u s = matVal G.hA G.hB (Msh G r lam u s) := fun s => (congrFun hu s).symm
  have spec : ∀ s, (∃ x : Dist mA, ∀ b, u s ≤ ∑ a, x.1 a * Msh G r lam u s a b) ∧
      (∃ y : Dist mB, ∀ a, ∑ b, y.1 b * Msh G r lam u s a b ≤ u s) := by
    intro s
    have := matVal_spec G.hA G.hB (Msh G r lam u s)
    rw [← hus s] at this
    exact this
  choose σ hσ using fun s => (spec s).1
  choose τ hτ using fun s => (spec s).2
  have hlow : ∀ (τ' : Strategy₂ n mA mB) s, u s ≤ expect G (Stationary₁.toStrategy σ mB) τ' s (discObj r lam) := by
    intro τ' s
    refine lower_bound G _ τ' s r hr lam h0 h1 u (fun s => (hb s).2) fun t => ?_
    refine E_nonneg_gen G _ τ' s (Dst G r lam u) (fun h s' => ?_) t
    exact bil_ge (σ s') (τ' h s') (Msh G r lam u s') (u s') (hσ s')
  have hhigh : ∀ (σ' : Strategy₁ n mA mB) s, expect G σ' (Stationary₂.toStrategy τ mA) s (discObj r lam) ≤ u s := by
    intro σ' s
    refine upper_bound G σ' _ s r hr lam h0 h1 u (fun s => (hb s).1) fun t => ?_
    refine E_nonpos_gen G σ' _ s (Dst G r lam u) (fun h s' => ?_) t
    exact bil_le (σ' h s') (τ s') (Msh G r lam u s') (u s') (hτ s')
  refine ⟨u, σ, τ, hb, hus, hσ, hτ, hlow, hhigh, fun s => ?_⟩
  have _ne1 : Nonempty (Strategy₂ n mA mB) := ⟨Stationary₂.toStrategy τ mA⟩
  have _ne2 : Nonempty (Strategy₁ n mA mB) := ⟨Stationary₁.toStrategy σ mB⟩
  unfold discValue value
  have bdd : ∀ σ' : Strategy₁ n mA mB, BddBelow (Set.range fun τ' : Strategy₂ n mA mB =>
      expect G σ' τ' s (discObj r lam)) := fun σ' =>
    ⟨0, by rintro _ ⟨τ', rfl⟩; exact expect_nonneg G σ' τ' s r hr lam h0 h1⟩
  refine le_antisymm (ciSup_le fun σ' => ?_) ?_
  · exact (ciInf_le (bdd σ') (Stationary₂.toStrategy τ mA)).trans (hhigh σ' s)
  · refine le_ciSup_of_le ⟨u s, ?_⟩ (Stationary₁.toStrategy σ mB) (le_ciInf fun τ' => hlow τ' s)
    rintro _ ⟨σ', rfl⟩
    exact (ciInf_le (bdd σ') (Stationary₂.toStrategy τ mA)).trans (hhigh σ' s)

/-- Corollary: the stationary strategies are optimal (`ε = 0`). -/
theorem shapley_optimal (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ (σ : Stationary₁ n mA) (τ : Stationary₂ n mB),
      IsEpsOptimal₁ G (discObj r lam) 0 (Stationary₁.toStrategy σ mB) ∧
      IsEpsOptimal₂ G (discObj r lam) 0 (Stationary₂.toStrategy τ mA) := by
  obtain ⟨u, σ, τ, _, _, _, _, hlow, hhigh, hv⟩ := shapley_main G r hr lam h0 h1
  have _ne1 : Nonempty (Strategy₂ n mA mB) := ⟨Stationary₂.toStrategy τ mA⟩
  have _ne2 : Nonempty (Strategy₁ n mA mB) := ⟨Stationary₁.toStrategy σ mB⟩
  refine ⟨σ, τ, fun s => ?_, fun s => ?_⟩
  · have := hv s
    simp only [discValue] at this
    rw [this, sub_zero]
    exact le_ciInf fun τ' => hlow τ' s
  · have := hv s
    simp only [discValue] at this
    rw [this, add_zero]
    exact ciSup_le fun σ' => hhigh σ' s

end S13
end

end SH

namespace RD
section

theorem psVal_cons (p : Bool × ℕ) (L : PSNum) :
    psVal (p :: L) = (if p.1 then (-1 : ℝ) else 1) * (1 / 2 : ℝ) ^ p.2 + psVal L := by
  simp [psVal]

theorem psVal_append (a b : PSNum) : psVal (a ++ b) = psVal a + psVal b := by
  simp [psVal]

def negPS (L : PSNum) : PSNum := L.map (fun p => (!p.1, p.2))

theorem psVal_neg (L : PSNum) : psVal (negPS L) = - psVal L := by
  induction L with
  | nil => simp [psVal, negPS]
  | cons p L ih =>
    have : negPS (p :: L) = (!p.1, p.2) :: negPS L := rfl
    rw [this, psVal_cons, psVal_cons, ih]
    rcases p with ⟨b, a⟩
    cases b <;> simp <;> ring

theorem ps_nat : ∀ (ℓ j : ℕ), j < 2 ^ ℓ → ∀ e : ℕ, ℓ ≤ e + 1 →
    ∃ L : PSNum, L.length ≤ ℓ ∧ (∀ p ∈ L, p.1 = false ∧ p.2 ≤ e) ∧
      psVal L = (j : ℝ) * (1 / 2 : ℝ) ^ e := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro j hj e _
    have : j = 0 := by simpa using hj
    subst this
    exact ⟨[], by simp, by simp, by simp [psVal]⟩
  | succ ℓ ih =>
    intro j hj e he
    by_cases h : j < 2 ^ ℓ
    · obtain ⟨L, h1, h2, h3⟩ := ih j h e (by omega)
      exact ⟨L, by omega, h2, h3⟩
    · have hj' : j - 2 ^ ℓ < 2 ^ ℓ := by rw [pow_succ] at hj; omega
      obtain ⟨L, h1, h2, h3⟩ := ih (j - 2 ^ ℓ) hj' e (by omega)
      have hjr : (j : ℝ) = 2 ^ ℓ + ((j - 2 ^ ℓ : ℕ) : ℝ) := by
        have : j = 2 ^ ℓ + (j - 2 ^ ℓ) := by omega
        exact_mod_cast this
      obtain ⟨d, rfl⟩ : ∃ d, e = d + ℓ := ⟨e - ℓ, by omega⟩
      refine ⟨(false, d) :: L, ?_, ?_, ?_⟩
      · simp; omega
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · have := h2 p hp; exact ⟨this.1, by omega⟩
      · rw [psVal_cons, h3, hjr]
        have h2' : (2 : ℝ) ^ ℓ * (1 / 2) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
        simp only [Bool.false_eq_true, if_false, Nat.add_sub_cancel]
        rw [pow_add]
        linear_combination (-(1 / 2 : ℝ) ^ d) * h2'

theorem ps_sum {m : ℕ} (ℓ N : ℕ) (f : Fin m → PSNum) (S : Finset (Fin m))
    (hf : ∀ i ∈ S, (f i).length ≤ ℓ ∧ ∀ p ∈ f i, p.2 < N) :
    ∃ L : PSNum, L.length ≤ S.card * ℓ ∧ (∀ p ∈ L, p.2 < N) ∧
      psVal L = ∑ i ∈ S, psVal (f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp [psVal]⟩
  | insert a S ha ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a S)
    refine ⟨f a ++ L, ?_, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem ha]
      nlinarith [hfa.1]
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hfa.2 p hp
      · exact h2 p hp
    · rw [psVal_append, h3, Finset.sum_insert ha]

theorem round_one (ℓ K : ℕ) (hℓ : 1 ≤ ℓ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hK : (1 / 2 : ℝ) ^ K ≤ x) :
    ∃ L : PSNum, L.length ≤ ℓ ∧ (∀ p ∈ L, p.1 = false ∧ p.2 < K + ℓ) ∧
      0 < psVal L ∧ psVal L ≤ x ∧ x - psVal L ≤ (1 / 2 : ℝ) ^ (ℓ - 1) * x := by
  classical
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hex : ∃ e : ℕ, (2 : ℝ) ^ ℓ' ≤ x * 2 ^ e := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ ℓ' / x) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hx0] at hn
    linarith
  set e := Nat.find hex with he_def
  have he1 : (2 : ℝ) ^ ℓ' ≤ x * 2 ^ e := Nat.find_spec hex
  have h2K : (1 / 2 : ℝ) ^ K * 2 ^ K = 1 := by rw [← mul_pow]; norm_num
  have he2 : e ≤ K + ℓ' := by
    apply Nat.find_min'
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ 2 ^ K * 2 ^ ℓ')
    calc (2 : ℝ) ^ ℓ' = (1 / 2) ^ K * (2 ^ K * 2 ^ ℓ') := by rw [← mul_assoc, h2K, one_mul]
      _ ≤ x * (2 ^ K * 2 ^ ℓ') := this
      _ = x * 2 ^ (K + ℓ') := by rw [pow_add]
  have hpos : (1 : ℝ) ≤ 2 ^ ℓ' := one_le_pow₀ (by norm_num)
  have he3 : ℓ' ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e < 2 ^ ℓ' := pow_lt_pow_right₀ (by norm_num) hc
    have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    nlinarith
  have he4 : x * 2 ^ e < 2 ^ (ℓ' + 1) := by
    rcases Nat.eq_zero_or_pos e with h0 | hp
    · rw [h0]; rw [pow_succ]; norm_num; nlinarith
    · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have hlt : e' < Nat.find hex := by rw [← he_def]; omega
      have := Nat.find_min hex hlt
      push Not at this
      rw [he', pow_succ, pow_succ]
      nlinarith
  set j := ⌊x * 2 ^ e⌋₊ with hj_def
  have hxe : 0 ≤ x * 2 ^ e := by positivity
  have hj1 : 2 ^ ℓ' ≤ j := Nat.le_floor (by push_cast; exact he1)
  have hj2 : j < 2 ^ (ℓ' + 1) := by
    exact (Nat.floor_lt hxe).2 (by push_cast; exact he4)
  have hj3 : (j : ℝ) ≤ x * 2 ^ e := Nat.floor_le hxe
  have hj4 : x * 2 ^ e < j + 1 := Nat.lt_floor_add_one _
  obtain ⟨L, h1, h2, h3⟩ := ps_nat (ℓ' + 1) j hj2 e (by omega)
  have ht1 : (2 : ℝ) ^ e * (1 / 2) ^ e = 1 := by rw [← mul_pow]; norm_num
  have ht : (0 : ℝ) < (1 / 2) ^ e := by positivity
  have hj1r : (2 : ℝ) ^ ℓ' ≤ j := by exact_mod_cast hj1
  refine ⟨L, h1, fun p hp => ⟨(h2 p hp).1, by have := (h2 p hp).2; omega⟩, ?_, ?_, ?_⟩
  · rw [h3]; apply mul_pos _ ht; linarith
  · rw [h3]
    have := mul_le_mul_of_nonneg_right hj3 ht.le
    have e1 : x * (2 ^ e * (1 / 2) ^ e) = x := by rw [ht1, mul_one]
    nlinarith
  · rw [h3]
    have hc : (1 / 2 : ℝ) ^ ℓ' * 2 ^ ℓ' = 1 := by rw [← mul_pow]; norm_num
    have hc0 : (0 : ℝ) < (1 / 2) ^ ℓ' := by positivity
    have key : x * 2 ^ e - j ≤ (1 / 2 : ℝ) ^ ℓ' * (x * 2 ^ e) := by
      have : 1 ≤ (1 / 2 : ℝ) ^ ℓ' * (x * 2 ^ e) := by
        calc (1 : ℝ) = (1 / 2) ^ ℓ' * 2 ^ ℓ' := hc.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left he1 hc0.le
      linarith
    have h := mul_le_mul_of_nonneg_right key ht.le
    have e1 : x * (2 ^ e * (1 / 2) ^ e) = x := by rw [ht1, mul_one]
    have e2 : (1 / 2 : ℝ) ^ ℓ' * x * (2 ^ e * (1 / 2) ^ e) = (1 / 2) ^ ℓ' * x := by
      rw [ht1, mul_one]
    nlinarith

theorem round_dist {m : ℕ} (hm : 0 < m) (ℓ B K : ℕ) (hℓ : 1 ≤ ℓ) (μ : Fin m → ℝ)
    (hμ : IsDist μ) (hK : ∀ i, 0 < μ i → (1 / 2 : ℝ) ^ K ≤ μ i) (hB : K + ℓ ≤ 2 ^ B) :
    ∃ μ' ∈ Dset m (m * ℓ) B, ∀ i, (0 < μ i ↔ 0 < μ' i) ∧
      |μ' i - μ i| ≤ (m : ℝ) * (1 / 2 : ℝ) ^ (ℓ - 1) * μ i := by
  set c : ℝ := (1 / 2 : ℝ) ^ (ℓ - 1) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hle1 : ∀ i, μ i ≤ 1 := fun i => by
    have := Finset.single_le_sum (f := μ) (fun j _ => hμ.1 j) (Finset.mem_univ i)
    rw [hμ.2] at this; exact this
  have hA : ∀ i, ∃ L : PSNum, L.length ≤ ℓ ∧ (∀ p ∈ L, p.1 = false ∧ p.2 < K + ℓ) ∧
      0 ≤ psVal L ∧ (0 < μ i → 0 < psVal L) ∧ psVal L ≤ μ i ∧ μ i - psVal L ≤ c * μ i := by
    intro i
    by_cases h : 0 < μ i
    · obtain ⟨L, h1, h2, h3, h4, h5⟩ := round_one ℓ K hℓ (μ i) h (hle1 i) (hK i h)
      exact ⟨L, h1, h2, h3.le, fun _ => h3, h4, h5⟩
    · have h0 : μ i = 0 := le_antisymm (not_lt.1 h) (hμ.1 i)
      exact ⟨[], by simp, by simp, by simp [psVal], fun hh => absurd hh h, by simp [psVal, h0],
        by simp [psVal, h0]⟩
  choose L hL1 hL2 hL3 hL4 hL5 hL6 using hA
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ μ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmax : 1 ≤ (m : ℝ) * μ i0 := by
    have := Finset.sum_le_card_nsmul Finset.univ μ (μ i0) (fun i hi => hi0 i hi)
    rw [hμ.2] at this
    simpa using this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hi0pos : 0 < μ i0 := by
    by_contra h; push Not at h; nlinarith
  set S := Finset.univ.erase i0 with hS
  have hSsum : ∑ i ∈ S, μ i = 1 - μ i0 := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i0)
    rw [hμ.2] at this; linarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hScard : S.card = m' := by simp [hS]
  obtain ⟨Ln, hn1, hn2, hn3⟩ := ps_sum (m := m' + 1) ℓ (K + ℓ) (fun i => negPS (L i)) S
    (fun i _ => ⟨by simpa [negPS] using hL1 i, by
      intro p hp
      simp only [negPS, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hL2 i q hq).2⟩)
  have hnsum : psVal Ln = - ∑ i ∈ S, psVal (L i) := by
    rw [hn3]; simp [psVal_neg, Finset.sum_neg_distrib]
  set Ltop : PSNum := (false, 0) :: Ln with hLtop
  have hTval : psVal Ltop = 1 - ∑ i ∈ S, psVal (L i) := by
    rw [hLtop, psVal_cons, hnsum]; simp; ring
  have hSle : ∑ i ∈ S, psVal (L i) ≤ ∑ i ∈ S, μ i :=
    Finset.sum_le_sum (fun i _ => hL5 i)
  have hSerr : ∑ i ∈ S, (μ i - psVal (L i)) ≤ c * ∑ i ∈ S, μ i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hL6 i)
  have hSerr' : ∑ i ∈ S, (μ i - psVal (L i)) = ∑ i ∈ S, μ i - ∑ i ∈ S, psVal (L i) := by
    rw [Finset.sum_sub_distrib]
  have hTge : μ i0 ≤ psVal Ltop := by rw [hTval]; linarith
  have hTle : psVal Ltop - μ i0 ≤ c := by
    have : ∑ i ∈ S, μ i ≤ 1 := by rw [hSsum]; linarith
    nlinarith
  have hlen : Ltop.length ≤ (m' + 1) * ℓ := by
    rw [hLtop, List.length_cons]; rw [hScard] at hn1; nlinarith
  refine ⟨fun i => if i = i0 then psVal Ltop else psVal (L i), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; dsimp only; split_ifs
    · linarith
    · exact hL3 i
  · have h1 := Finset.add_sum_erase Finset.univ (fun i => if i = i0 then psVal Ltop else psVal (L i))
      (Finset.mem_univ i0)
    have h2 : ∑ i ∈ S, (if i = i0 then psVal Ltop else psVal (L i)) = ∑ i ∈ S, psVal (L i) :=
      Finset.sum_congr rfl (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)])
    rw [← h1, h2]; simp [hTval]
  · intro i
    dsimp only
    by_cases hi : i = i0
    · rw [if_pos hi]
      refine ⟨⟨Ltop, ⟨hlen, ?_⟩, rfl⟩, Set.mem_Ici.2 (by linarith)⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · have := hn2 p hp; omega
    · rw [if_neg hi]
      refine ⟨⟨L i, ⟨?_, ?_⟩, rfl⟩, Set.mem_Ici.2 (hL3 i)⟩
      · have := hL1 i; nlinarith
      · intro p hp; have := (hL2 i p hp).2; omega
  · intro i
    by_cases hi : i = i0
    · subst hi
      simp only [if_true]
      refine ⟨⟨fun _ => by linarith, fun _ => hi0pos⟩, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · simp only [if_neg hi]
      refine ⟨⟨hL4 i, fun h => lt_of_lt_of_le h (hL5 i)⟩, ?_⟩
      rw [abs_of_nonpos (by linarith [hL5 i])]
      have := hL6 i
      have hμi := hμ.1 i
      have : (1:ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m')
      nlinarith [mul_nonneg hc0 hμi]

end

end RD
namespace N65

lemma rel_le_of_close {x x' η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hx : 0 ≤ x)
    (hx' : |x' - x| ≤ η * x) : rel x x' ≤ ENNReal.ofReal (2 * η) := by
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    have : x' = 0 := by
      have := abs_nonneg x'
      rw [mul_zero] at hx'
      simpa using hx'
    subst this
    simp [rel]
  · have h1 := abs_le.mp hx'
    have hx'pos : 0 < x' := by nlinarith [h1.1]
    have : rel x x' = ENNReal.ofReal (max (x / x') (x' / x) - 1) := by
      unfold rel
      rw [if_neg (by intro h; exact hpos.ne' h.1), if_neg (by intro h; rcases h with h | h <;> linarith)]
    rw [this]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : x / x' - 1 ≤ 2 * η := by
      rw [div_sub_one hx'pos.ne', div_le_iff₀ hx'pos]
      nlinarith [h1.1, mul_nonneg hη0 (sub_nonneg.2 (show 2 * η ≤ 1 by linarith)), mul_nonneg hη0 hη0]
    have a2 : x' / x - 1 ≤ 2 * η := by
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith [h1.2]
    rcases le_total (x / x') (x' / x) with h | h
    · rw [max_eq_right h]; exact a2
    · rw [max_eq_left h]; exact a1

section abs_entries
variable {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (lam : ℝ)
  (hlam : 0 ≤ lam ∧ lam < 1)

lemma abs_ll (s s' : Fin n) :
    ((absChain C r hr lam hlam).δ (Fin.castAdd 2 s) 0 0).1 (Fin.castAdd 2 s') = lam * (C.δ s 0 0).1 s' := by
  simp [absChain, absRow]

lemma abs_lt (s : Fin n) :
    ((absChain C r hr lam hlam).δ (Fin.castAdd 2 s) 0 0).1 (Fin.natAdd n 0) = (1 - lam) * r s := by
  simp [absChain, absRow]

lemma abs_lb (s : Fin n) :
    ((absChain C r hr lam hlam).δ (Fin.castAdd 2 s) 0 0).1 (Fin.natAdd n 1) = (1 - lam) * (1 - r s) := by
  simp [absChain, absRow]

lemma abs_nat (j : Fin 2) (i : Fin (n + 2)) :
    ((absChain C r hr lam hlam).δ (Fin.natAdd n j) 0 0).1 i = if i = Fin.natAdd n j then 1 else 0 := by
  simp [absChain, Dist.dirac]

end abs_entries

lemma chain_close {n : ℕ} (C C' : CSG n 1 1) (r r' : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (hr' : ∀ s, 0 ≤ r' s ∧ r' s ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2)
    (hδ : ∀ s s', |(C'.δ s 0 0).1 s' - (C.δ s 0 0).1 s'| ≤ η * (C.δ s 0 0).1 s')
    (hR : ∀ s, |r' s - r s| ≤ η * r s) (hR1 : ∀ s, |(1 - r' s) - (1 - r s)| ≤ η * (1 - r s)) (s : Fin n) :
    |discValue C' (mcReward r') lam s - discValue C (mcReward r) lam s| ≤ 8 * ((n : ℝ) + 2) * η := by
  obtain ⟨hA, hv⟩ := S63.main C r hr lam hlam
  obtain ⟨hA', hv'⟩ := S63.main C' r' hr' lam hlam
  rw [hv s, hv' s]
  have htop : IsAbsorbingState (absChain C r hr lam hlam) (absTop n) := by
    simp [IsAbsorbingState, absChain, absTop, Dist.dirac]
  have htop' : IsAbsorbingState (absChain C' r' hr' lam hlam) (absTop n) := by
    simp [IsAbsorbingState, absChain, absTop, Dist.dirac]
  have key := S64.main (absChain C r hr lam hlam) (absChain C' r' hr' lam hlam) (absTop n) hA hA' htop htop'
    (Fin.castAdd 2 s)
  have hsup : (⨆ s₀ : Fin (n + 2), ⨆ s' : Fin (n + 2),
      rel (((absChain C r hr lam hlam).δ s₀ 0 0).1 s') (((absChain C' r' hr' lam hlam).δ s₀ 0 0).1 s'))
      ≤ ENNReal.ofReal (2 * η) := by
    refine iSup_le fun s₀ => iSup_le fun s' => ?_
    refine rel_le_of_close hη0 hη ?_ ?_
    · exact ((absChain C r hr lam hlam).δ s₀ 0 0).2.1 s'
    · induction s₀ using Fin.addCases with
      | left t =>
        induction s' using Fin.addCases with
        | left t' =>
          rw [abs_ll, abs_ll, ← mul_sub, abs_mul, abs_of_nonneg hlam.1]
          calc lam * |(C'.δ t 0 0).1 t' - (C.δ t 0 0).1 t'| ≤ lam * (η * (C.δ t 0 0).1 t') :=
                mul_le_mul_of_nonneg_left (hδ t t') hlam.1
            _ = η * (lam * (C.δ t 0 0).1 t') := by ring
        | right j =>
          have hj : j = 0 ∨ j = 1 := by omega
          rcases hj with rfl | rfl
          · rw [abs_lt, abs_lt, ← mul_sub, abs_mul, abs_of_nonneg (by linarith [hlam.2])]
            calc (1 - lam) * |r' t - r t| ≤ (1 - lam) * (η * r t) :=
                  mul_le_mul_of_nonneg_left (hR t) (by linarith [hlam.2])
              _ = η * ((1 - lam) * r t) := by ring
          · rw [abs_lb, abs_lb, ← mul_sub, abs_mul, abs_of_nonneg (by linarith [hlam.2])]
            calc (1 - lam) * |(1 - r' t) - (1 - r t)| ≤ (1 - lam) * (η * (1 - r t)) :=
                  mul_le_mul_of_nonneg_left (hR1 t) (by linarith [hlam.2])
              _ = η * ((1 - lam) * (1 - r t)) := by ring
      | right j =>
        rw [abs_nat, abs_nat]
        by_cases h : s' = Fin.natAdd n j <;> simp [h, hη0]
  have h4 : ENNReal.ofReal |reachValue (absChain C r hr lam hlam) {absTop n} (Fin.castAdd 2 s) -
      reachValue (absChain C' r' hr' lam hlam) {absTop n} (Fin.castAdd 2 s)| ≤
      ENNReal.ofReal (8 * ((n : ℝ) + 2) * η) := by
    refine key.trans ?_
    calc 4 * ((n + 2 : ℕ) : ENNReal) * _ ≤ 4 * ((n + 2 : ℕ) : ENNReal) * ENNReal.ofReal (2 * η) :=
          by gcongr
      _ = ENNReal.ofReal (8 * ((n : ℝ) + 2) * η) := by
          rw [show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  rw [abs_sub_comm]
  exact h4

end N65
namespace N65
section chain
variable {n mA mB : ℕ}

abbrev chainOf (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) : CSG n 1 1 :=
  fixP2 (fixP1 G σ) τ

def rch (r : Reward n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) : ℝ :=
  ∑ b, (τ s).1 b * ∑ a, (σ s).1 a * r s a b

lemma ent_b (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s s' : Fin n) :
    ((chainOf G σ τ).δ s 0 0).1 s' = ∑ b, (τ s).1 b * ∑ a, (σ s).1 a * (G.δ s a b).1 s' := rfl

lemma comm_ab {mA mB : ℕ} (x : Fin mA → ℝ) (y : Fin mB → ℝ) (f : Fin mA → Fin mB → ℝ) :
    ∑ b, y b * ∑ a, x a * f a b = ∑ a, x a * ∑ b, y b * f a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma ent_a (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s s' : Fin n) :
    ((chainOf G σ τ).δ s 0 0).1 s' = ∑ a, (σ s).1 a * ∑ b, (τ s).1 b * (G.δ s a b).1 s' :=
  comm_ab _ _ _

lemma rch_a (r : Reward n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    rch r σ τ s = ∑ a, (σ s).1 a * ∑ b, (τ s).1 b * r s a b := comm_ab _ _ _

lemma one_sub_b (r : Reward n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    1 - rch r σ τ s = ∑ b, (τ s).1 b * ∑ a, (σ s).1 a * (1 - r s a b) := by
  unfold rch
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, ← Finset.sum_mul, (σ s).2.2, one_mul,
    ← Finset.mul_sum, (τ s).2.2]

lemma one_sub_a (r : Reward n mA mB) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    1 - rch r σ τ s = ∑ a, (σ s).1 a * ∑ b, (τ s).1 b * (1 - r s a b) := by
  rw [one_sub_b]; exact comm_ab _ _ _

lemma rch_mem (r : Reward n mA mB) (hr : IsReward r) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB)
    (s : Fin n) : 0 ≤ rch r σ τ s ∧ rch r σ τ s ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun b _ => mul_nonneg ((τ s).2.1 b)
    (Finset.sum_nonneg fun a _ => mul_nonneg ((σ s).2.1 a) (hr s a b).1), ?_⟩
  have := one_sub_b r σ τ s
  have h2 : 0 ≤ 1 - rch r σ τ s := by
    rw [this]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ((τ s).2.1 b)
      (Finset.sum_nonneg fun a _ => mul_nonneg ((σ s).2.1 a) (by linarith [(hr s a b).2]))
  linarith

lemma lin_close {k : ℕ} (x x' : Fin k → ℝ) (η : ℝ) (hx : ∀ i, |x' i - x i| ≤ η * x i)
    (W : Fin k → ℝ) (hW : ∀ i, 0 ≤ W i) :
    |∑ i, x' i * W i - ∑ i, x i * W i| ≤ η * ∑ i, x i * W i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hW i)]
  calc |x' i - x i| * W i ≤ (η * x i) * W i := mul_le_mul_of_nonneg_right (hx i) (hW i)
    _ = η * (x i * W i) := by ring

lemma chain_close_σ (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r)
    (σ σ' : Stationary₁ n mA) (τ : Stationary₂ n mB) (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hc : ∀ s a, |(σ' s).1 a - (σ s).1 a| ≤ η * (σ s).1 a) (s : Fin n) :
    |discValue (chainOf G σ' τ) (mcReward (rch r σ' τ)) lam s -
      discValue (chainOf G σ τ) (mcReward (rch r σ τ)) lam s| ≤ 8 * ((n : ℝ) + 2) * η := by
  refine N65.chain_close (chainOf G σ τ) (chainOf G σ' τ) (rch r σ τ) (rch r σ' τ)
    (rch_mem r hr σ τ) (rch_mem r hr σ' τ) lam hlam η hη0 hη ?_ ?_ ?_ s
  · intro t t'
    rw [ent_a, ent_a]
    exact lin_close _ _ η (hc t) _ fun a => Finset.sum_nonneg fun b _ =>
      mul_nonneg ((τ t).2.1 b) ((G.δ t a b).2.1 t')
  · intro t
    rw [rch_a, rch_a]
    exact lin_close _ _ η (hc t) _ fun a => Finset.sum_nonneg fun b _ =>
      mul_nonneg ((τ t).2.1 b) (hr t a b).1
  · intro t
    rw [one_sub_a, one_sub_a]
    exact lin_close _ _ η (hc t) _ fun a => Finset.sum_nonneg fun b _ =>
      mul_nonneg ((τ t).2.1 b) (by linarith [(hr t a b).2])

lemma chain_close_τ (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r)
    (σ : Stationary₁ n mA) (τ τ' : Stationary₂ n mB) (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hc : ∀ s b, |(τ' s).1 b - (τ s).1 b| ≤ η * (τ s).1 b) (s : Fin n) :
    |discValue (chainOf G σ τ') (mcReward (rch r σ τ')) lam s -
      discValue (chainOf G σ τ) (mcReward (rch r σ τ)) lam s| ≤ 8 * ((n : ℝ) + 2) * η := by
  refine N65.chain_close (chainOf G σ τ) (chainOf G σ τ') (rch r σ τ) (rch r σ τ')
    (rch_mem r hr σ τ) (rch_mem r hr σ τ') lam hlam η hη0 hη ?_ ?_ ?_ s
  · intro t t'
    rw [ent_b, ent_b]
    exact lin_close _ _ η (hc t) _ fun b => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((σ t).2.1 a) ((G.δ t a b).2.1 t')
  · intro t
    unfold rch
    exact lin_close _ _ η (hc t) _ fun b => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((σ t).2.1 a) (hr t a b).1
  · intro t
    rw [one_sub_b, one_sub_b]
    exact lin_close _ _ η (hc t) _ fun b => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((σ t).2.1 a) (by linarith [(hr t a b).2])

end chain
end N65
namespace N65
section stat
variable {n mA mB : ℕ}

lemma fin1_sum (x : Dist 1) (f : Fin 1 → ℝ) : ∑ a, x.1 a * f a = f 0 := by
  have : x.1 0 = 1 := by have := x.2.2; simpa using this
  simp [this]

lemma bil_lin (x : Dist mA) (y : Dist mB) (f g : Fin mA → Fin mB → ℝ) (c l : ℝ) :
    ∑ a, x.1 a * ∑ b, y.1 b * ((1 - l) * f a b + l * g a b - c) =
      (1 - l) * ∑ a, x.1 a * ∑ b, y.1 b * f a b + l * ∑ a, x.1 a * ∑ b, y.1 b * g a b - c := by
  have e : ∀ a b, y.1 b * ((1 - l) * f a b + l * g a b - c) =
      (1 - l) * (y.1 b * f a b) + l * (y.1 b * g a b) - c * y.1 b := fun a b => by ring
  have h1 : ∀ a, ∑ b, y.1 b * ((1 - l) * f a b + l * g a b - c) =
      (1 - l) * ∑ b, y.1 b * f a b + l * ∑ b, y.1 b * g a b - c := by
    intro a
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, y.2.2, mul_one]
  have e2 : ∀ a, x.1 a * ((1 - l) * ∑ b, y.1 b * f a b + l * ∑ b, y.1 b * g a b - c) =
      (1 - l) * (x.1 a * ∑ b, y.1 b * f a b) + l * (x.1 a * ∑ b, y.1 b * g a b) - c * x.1 a :=
    fun a => by ring
  simp_rw [h1, e2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, x.2.2, mul_one]

lemma dst_sum (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ)
    (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s' : Fin n) :
    ∑ a, (σ s').1 a * ∑ b, (τ s').1 b * SH.Dst G r lam u (s', a, b) =
      (1 - lam) * rch r σ τ s' + lam * ∑ s'', ((chainOf G σ τ).δ s' 0 0).1 s'' * u s'' - u s' := by
  unfold SH.Dst
  simp only
  have K : ∑ a, (σ s').1 a * ∑ b, (τ s').1 b * ∑ s'', (G.δ s' a b).1 s'' * u s'' =
      ∑ s'', (∑ a, (σ s').1 a * ∑ b, (τ s').1 b * (G.δ s' a b).1 s'') * u s'' := by
    calc ∑ a, (σ s').1 a * ∑ b, (τ s').1 b * ∑ s'', (G.δ s' a b).1 s'' * u s''
        = ∑ a, ∑ s'', ∑ b, (σ s').1 a * ((τ s').1 b * ((G.δ s' a b).1 s'' * u s'')) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ s'', ∑ a, ∑ b, (σ s').1 a * ((τ s').1 b * ((G.δ s' a b).1 s'' * u s'')) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s'' _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [bil_lin (σ s') (τ s') (fun a b => r s' a b)
    (fun a b => ∑ s'', (G.δ s' a b).1 s'' * u s'') (u s') lam, K, rch_a]
  simp only [ent_a]

lemma stat_eq (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    expect G (σ.toStrategy mB) (τ.toStrategy mA) s (discObj r lam) =
      discValue (chainOf G σ τ) (mcReward (rch r σ τ)) lam s := by
  have hrC : IsReward (mcReward (rch r σ τ) : Reward n 1 1) := fun s _ _ => rch_mem r hr σ τ s
  obtain ⟨u, σ1, τ1, hb, _, hσ1, hτ1, _, _, hv⟩ :=
    SH.shapley_main (chainOf G σ τ) (mcReward (rch r σ τ)) hrC lam h0 h1
  have heq : ∀ s', u s' = (1 - lam) * rch r σ τ s' +
      lam * ∑ s'', ((chainOf G σ τ).δ s' 0 0).1 s'' * u s'' := by
    intro s'
    have a1 := hσ1 s' 0
    have a2 := hτ1 s' 0
    rw [fin1_sum] at a1 a2
    simp only [mcReward] at a1 a2
    exact le_antisymm a1 a2
  rw [hv s]
  have hz : ∀ s', ∑ a, (σ s').1 a * ∑ b, (τ s').1 b * SH.Dst G r lam u (s', a, b) = 0 := by
    intro s'
    rw [dst_sum]; linarith [heq s']
  have lo : u s ≤ expect G (σ.toStrategy mB) (τ.toStrategy mA) s (discObj r lam) := by
    refine SH.lower_bound G _ _ s r hr lam h0 h1 u (fun s => (hb s).2) fun t => ?_
    exact SH.E_nonneg_gen G _ _ s (SH.Dst G r lam u) (fun h s' => (hz s').ge) t
  have hi : expect G (σ.toStrategy mB) (τ.toStrategy mA) s (discObj r lam) ≤ u s := by
    refine SH.upper_bound G _ _ s r hr lam h0 h1 u (fun s => (hb s).1) fun t => ?_
    exact SH.E_nonpos_gen G _ _ s (SH.Dst G r lam u) (fun h s' => (hz s').le) t
  exact le_antisymm hi lo

end stat
end N65
namespace N65
section core
variable {n mA mB : ℕ}

lemma mix_gen {k : ℕ} (x R : Fin k → ℝ) (Δ : Fin k → Fin n → ℝ) (u : Fin n → ℝ) (l : ℝ) :
    ∑ a, x a * ((1 - l) * R a + l * ∑ s', Δ a s' * u s') =
      (1 - l) * ∑ a, x a * R a + l * ∑ s', (∑ a, x a * Δ a s') * u s' := by
  have h1 : ∀ a, x a * ((1 - l) * R a + l * ∑ s', Δ a s' * u s') =
      (1 - l) * (x a * R a) + l * ∑ s', (x a * Δ a s') * u s' := by
    intro a
    calc x a * ((1 - l) * R a + l * ∑ s', Δ a s' * u s')
        = (1 - l) * (x a * R a) + l * (x a * ∑ s', Δ a s' * u s') := by ring
      _ = _ := by
          congr 2
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ => by ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

lemma H1 (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (σ : Stationary₁ n mA)
    (s : Fin n) (b : Fin mB) :
    ∑ a, (σ s).1 a * SH.Msh G r lam u s a b =
      (1 - lam) * fixP1Reward r σ s 0 b + lam * ∑ s', ((fixP1 G σ).δ s 0 b).1 s' * u s' := by
  unfold SH.Msh
  rw [mix_gen (fun a => (σ s).1 a) (fun a => r s a b) (fun a s' => (G.δ s a b).1 s') u lam]
  rfl

lemma H2 (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (τ : Stationary₂ n mB)
    (s : Fin n) (a : Fin mA) :
    ∑ b, (τ s).1 b * SH.Msh G r lam u s a b =
      (1 - lam) * fixP2Reward r τ s a 0 + lam * ∑ s', ((fixP2 G τ).δ s a 0).1 s' * u s' := by
  unfold SH.Msh
  rw [mix_gen (fun b => (τ s).1 b) (fun b => r s a b) (fun b s' => (G.δ s a b).1 s') u lam]
  rfl

lemma chain_msh (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ)
    (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    (1 - lam) * rch r σ τ s + lam * ∑ s', ((chainOf G σ τ).δ s 0 0).1 s' * u s' =
      ∑ b, (τ s).1 b * ∑ a, (σ s).1 a * SH.Msh G r lam u s a b := by
  have : ∀ b, ∑ a, (σ s).1 a * SH.Msh G r lam u s a b =
      (1 - lam) * (∑ a, (σ s).1 a * r s a b) +
        lam * ∑ s', (∑ a, (σ s).1 a * (G.δ s a b).1 s') * u s' := by
    intro b
    unfold SH.Msh
    exact mix_gen (fun a => (σ s).1 a) (fun a => r s a b) (fun a s' => (G.δ s a b).1 s') u lam
  simp_rw [this]
  rw [mix_gen (fun b => (τ s).1 b) (fun b => ∑ a, (σ s).1 a * r s a b)
    (fun b s' => ∑ a, (σ s).1 a * (G.δ s a b).1 s') u lam]
  rfl

lemma chain_msh_a (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ)
    (σ : Stationary₁ n mA) (τ : Stationary₂ n mB) (s : Fin n) :
    (1 - lam) * rch r σ τ s + lam * ∑ s', ((chainOf G σ τ).δ s 0 0).1 s' * u s' =
      ∑ a, (σ s).1 a * ∑ b, (τ s).1 b * SH.Msh G r lam u s a b := by
  rw [chain_msh]; exact comm_ab _ _ _

lemma fixP1Reward_mem (r : Reward n mA mB) (hr : IsReward r) (σ : Stationary₁ n mA) :
    IsReward (fixP1Reward r σ) := fun s _ b =>
  ⟨SH.dsum_ge (σ s) (fun a => r s a b) 0 fun a => (hr s a b).1,
   SH.dsum_le (σ s) (fun a => r s a b) 1 fun a => (hr s a b).2⟩

lemma fixP2Reward_mem (r : Reward n mA mB) (hr : IsReward r) (τ : Stationary₂ n mB) :
    IsReward (fixP2Reward r τ) := fun s a _ =>
  ⟨SH.dsum_ge (τ s) (fun b => r s a b) 0 fun b => (hr s a b).1,
   SH.dsum_le (τ s) (fun b => r s a b) 1 fun b => (hr s a b).2⟩

lemma p1_core (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (σ0 σt : Stationary₁ n mA) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hc : ∀ s a, |(σt s).1 a - (σ0 s).1 a| ≤ η * (σ0 s).1 a) (ε1 : ℝ)
    (hε : ∀ (τ' : Strategy₂ n mA mB) s, u s - ε1 ≤ expect G (σ0.toStrategy mB) τ' s (discObj r lam))
    (τ' : Strategy₂ n mA mB) (s : Fin n) :
    u s - ε1 - 8 * ((n : ℝ) + 2) * η ≤ expect G (σt.toStrategy mB) τ' s (discObj r lam) := by
  obtain ⟨u', σ1, τ1, hb, _, hσ1, hτ1, _, _, _⟩ :=
    SH.shapley_main (fixP1 G σt) (fixP1Reward r σt) (fixP1Reward_mem r hr σt) lam h0 h1
  have hs1 : ∀ s' b, u' s' ≤ ∑ a, (σt s').1 a * SH.Msh G r lam u' s' a b := by
    intro s' b
    rw [H1]
    have := hσ1 s' b
    rw [fin1_sum] at this
    exact this
  have hs2 : ∀ s', ∑ b, (τ1 s').1 b * ∑ a, (σt s').1 a * SH.Msh G r lam u' s' a b ≤ u' s' := by
    intro s'
    have := hτ1 s' 0
    simp_rw [H1]
    exact this
  have lo : u' s ≤ expect G (σt.toStrategy mB) τ' s (discObj r lam) := by
    refine SH.lower_bound G _ τ' s r hr lam h0 h1 u' (fun s => (hb s).2) fun t => ?_
    refine SH.E_nonneg_gen G _ τ' s (SH.Dst G r lam u') (fun h s' => ?_) t
    exact SH.bil_ge (σt s') (τ' h s') (SH.Msh G r lam u' s') (u' s') (hs1 s')
  have hi : expect G (σt.toStrategy mB) (τ1.toStrategy mA) s (discObj r lam) ≤ u' s := by
    refine SH.upper_bound G _ _ s r hr lam h0 h1 u' (fun s => (hb s).1) fun t => ?_
    refine SH.E_nonpos_gen G _ _ s (SH.Dst G r lam u') (fun h s' => ?_) t
    have := dst_sum G r lam u' σt τ1 s'
    show ∑ a, (σt s').1 a * ∑ b, (τ1 s').1 b * SH.Dst G r lam u' (s', a, b) ≤ 0
    rw [this, chain_msh]
    linarith [hs2 s']
  have e1 := stat_eq G r hr lam h0 h1 σt τ1 s
  have e2 := stat_eq G r hr lam h0 h1 σ0 τ1 s
  have cc := chain_close_σ G r hr σ0 σt τ1 lam ⟨h0, h1⟩ η hη0 hη hc s
  have f1 := hε (τ1.toStrategy mA) s
  rw [abs_le] at cc
  linarith [cc.1]

lemma p2_core (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (τ0 τt : Stationary₂ n mB) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hc : ∀ s b, |(τt s).1 b - (τ0 s).1 b| ≤ η * (τ0 s).1 b) (ε1 : ℝ)
    (hε : ∀ (σ' : Strategy₁ n mA mB) s, expect G σ' (τ0.toStrategy mA) s (discObj r lam) ≤ u s + ε1)
    (σ' : Strategy₁ n mA mB) (s : Fin n) :
    expect G σ' (τt.toStrategy mA) s (discObj r lam) ≤ u s + ε1 + 8 * ((n : ℝ) + 2) * η := by
  obtain ⟨u', σ1, τ1, hb, _, hσ1, hτ1, _, _, _⟩ :=
    SH.shapley_main (fixP2 G τt) (fixP2Reward r τt) (fixP2Reward_mem r hr τt) lam h0 h1
  have hs1 : ∀ s', ∑ a, (σ1 s').1 a * ∑ b, (τt s').1 b * SH.Msh G r lam u' s' a b ≥ u' s' := by
    intro s'
    have := hσ1 s' 0
    simp_rw [H2]
    exact this
  have hs2 : ∀ s' a, ∑ b, (τt s').1 b * SH.Msh G r lam u' s' a b ≤ u' s' := by
    intro s' a
    have := hτ1 s' a
    rw [fin1_sum] at this
    rw [H2]
    exact this
  have hi : expect G σ' (τt.toStrategy mA) s (discObj r lam) ≤ u' s := by
    refine SH.upper_bound G σ' _ s r hr lam h0 h1 u' (fun s => (hb s).1) fun t => ?_
    refine SH.E_nonpos_gen G σ' _ s (SH.Dst G r lam u') (fun h s' => ?_) t
    exact SH.bil_le (σ' h s') (τt s') (SH.Msh G r lam u' s') (u' s') (hs2 s')
  have lo : u' s ≤ expect G (σ1.toStrategy mB) (τt.toStrategy mA) s (discObj r lam) := by
    refine SH.lower_bound G _ _ s r hr lam h0 h1 u' (fun s => (hb s).2) fun t => ?_
    refine SH.E_nonneg_gen G _ _ s (SH.Dst G r lam u') (fun h s' => ?_) t
    have := dst_sum G r lam u' σ1 τt s'
    show 0 ≤ ∑ a, (σ1 s').1 a * ∑ b, (τt s').1 b * SH.Dst G r lam u' (s', a, b)
    rw [this, chain_msh_a]
    linarith [hs1 s']
  have e1 := stat_eq G r hr lam h0 h1 σ1 τt s
  have e2 := stat_eq G r hr lam h0 h1 σ1 τ0 s
  have cc := chain_close_τ G r hr σ1 τ0 τt lam ⟨h0, h1⟩ η hη0 hη hc s
  have f1 := hε (σ1.toStrategy mB) s
  rw [abs_le] at cc
  linarith [cc.2]

end core
end N65
namespace N65
section fin
variable {n mA mB : ℕ}

lemma Dset_mono {t ℓ ℓ' B : ℕ} (h : ℓ ≤ ℓ') {μ : Fin t → ℝ} (hμ : μ ∈ Dset t ℓ B) :
    μ ∈ Dset t ℓ' B := by
  refine ⟨hμ.1, fun i => ?_⟩
  obtain ⟨⟨x, ⟨hx1, hx2⟩, hx3⟩, hge⟩ := hμ.2 i
  exact ⟨⟨x, ⟨hx1.trans h, hx2⟩, hx3⟩, hge⟩

lemma expect_le_one (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) :
    expect G σ τ s (discObj r lam) ≤ 1 := by
  have := SH.upper_bound G σ τ s r hr lam h0 h1 (fun _ => 1) (fun _ => zero_le_one) (fun t => by
    refine integral_nonpos fun ω => ?_
    simp only [SH.Dst, Pi.zero_apply]
    have hs : ∑ s', ((G.δ (ω t).1 (ω t).2.1 (ω t).2.2).1 s') * (1 : ℝ) = 1 := by
      simp [(G.δ (ω t).1 (ω t).2.1 (ω t).2.2).2.2]
    rw [hs]
    nlinarith [(hr (ω t).1 (ω t).2.1 (ω t).2.2).2])
  exact this

lemma eta_bound (n m' Bε : ℕ) (hm : 0 < m') :
    8 * ((n : ℝ) + 2) * ((m' : ℝ) * (1 / 2 : ℝ) ^ (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 m' + 5 - 1))
      ≤ (1 / 2 : ℝ) ^ (Bε + 1) := by
  have e : Bε + Nat.clog 2 (n + 2) + Nat.clog 2 m' + 5 - 1 = Bε + Nat.clog 2 (n + 2) + Nat.clog 2 m' + 4 := by
    omega
  rw [e]
  have hA : ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ Nat.clog 2 (n + 2) ≤ 1 := by
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
    have h' : ((n : ℝ) + 2) ≤ 2 ^ Nat.clog 2 (n + 2) := by exact_mod_cast h
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h'
  have hB : (m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m' ≤ 1 := by
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) m'
    have h' : (m' : ℝ) ≤ 2 ^ Nat.clog 2 m' := by exact_mod_cast h
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h'
  have hA0 : 0 ≤ ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ Nat.clog 2 (n + 2) := by positivity
  have hB0 : 0 ≤ (m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m' := by positivity
  have hP : 0 < (1 / 2 : ℝ) ^ Bε := by positivity
  have eq : 8 * ((n : ℝ) + 2) * ((m' : ℝ) * (1 / 2 : ℝ) ^ (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 m' + 4))
      = (1 / 2 : ℝ) ^ (Bε + 1) * ((((n : ℝ) + 2) * (1 / 2 : ℝ) ^ Nat.clog 2 (n + 2)) *
        ((m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m')) := by
    simp only [pow_add]
    ring
  rw [eq]
  have : ((((n : ℝ) + 2) * (1 / 2 : ℝ) ^ Nat.clog 2 (n + 2)) *
        ((m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m')) ≤ 1 := by
    nlinarith
  have hq : 0 < (1 / 2 : ℝ) ^ (Bε + 1) := by positivity
  nlinarith

lemma K_bound (Blam Bε m' : ℕ) (hm : 0 < m') :
    (1 / 2 : ℝ) ^ (2 ^ Blam + Bε + 2 + Nat.clog 2 m') ≤
      (1 - succinct Blam) * (1 / 2 : ℝ) ^ (Bε + 1) / (2 * (m' : ℝ)) := by
  have hs : 1 - succinct Blam = (1 / 2 : ℝ) ^ (2 ^ Blam) := by simp [succinct]
  rw [hs]
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) m'
  have h' : (m' : ℝ) ≤ 2 ^ Nat.clog 2 m' := by exact_mod_cast h
  have hm' : (0 : ℝ) < m' := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  have e : (1 / 2 : ℝ) ^ (2 ^ Blam + Bε + 2 + Nat.clog 2 m') =
      (1 / 2 : ℝ) ^ (2 ^ Blam) * (1 / 2 : ℝ) ^ (Bε + 1) * ((1 / 2) * (1 / 2 : ℝ) ^ Nat.clog 2 m') := by
    rw [show 2 ^ Blam + Bε + 2 + Nat.clog 2 m' = 2 ^ Blam + (Bε + 1) + 1 + Nat.clog 2 m' by ring]
    simp only [pow_add]; ring
  rw [e]
  have h2 : (m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m' ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h'
  have hX : 0 < (1 / 2 : ℝ) ^ (2 ^ Blam) * (1 / 2 : ℝ) ^ (Bε + 1) := by positivity
  calc (1 / 2 : ℝ) ^ (2 ^ Blam) * (1 / 2 : ℝ) ^ (Bε + 1) * ((1 / 2) * (1 / 2 : ℝ) ^ Nat.clog 2 m') *
        (2 * (m' : ℝ))
      = (1 / 2 : ℝ) ^ (2 ^ Blam) * (1 / 2 : ℝ) ^ (Bε + 1) * ((m' : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m') := by ring
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ Blam) * (1 / 2 : ℝ) ^ (Bε + 1) * 1 := mul_le_mul_of_nonneg_left h2 hX.le
    _ = _ := by ring

lemma B_bound (Blam Bε c L : ℕ) : 2 ^ Blam + Bε + 2 + c + L ≤ 2 ^ (Blam + Bε + c + L + 3) := by
  have h1 : 1 ≤ 2 ^ Blam := Nat.one_le_two_pow
  have h2 : Bε + c + L + 3 < 2 ^ (Bε + c + L + 3) := Nat.lt_two_pow_self
  have e : 2 ^ (Blam + Bε + c + L + 3) = 2 ^ Blam * 2 ^ (Bε + c + L + 3) := by
    rw [← pow_add]; congr 1; ring
  rw [e]
  nlinarith

end fin
end N65
namespace N65
section fin2
variable {n mA mB : ℕ}

theorem main65 (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (Blam Bε : ℕ) :
    ∃ (σ : Stationary₁ n mA) (τ : Stationary₂ n mB),
      IsEpsOptimal₁ G (discObj r (succinct Blam)) ((1 / 2 : ℝ) ^ Bε) (σ.toStrategy mB) ∧
      IsEpsOptimal₂ G (discObj r (succinct Blam)) ((1 / 2 : ℝ) ^ Bε) (τ.toStrategy mA) ∧
      (∀ s, (σ s).1 ∈ Dset mA (max mA mB * (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5))
        (Blam + Bε + Nat.clog 2 (max mA mB) +
          (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5) + 3)) ∧
      (∀ s, (τ s).1 ∈ Dset mB (max mA mB * (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5))
        (Blam + Bε + Nat.clog 2 (max mA mB) +
          (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5) + 3)) := by
  set lam := succinct Blam with hlam
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ Blam) := by positivity
  have h0 : 0 ≤ lam := by
    have : (1 / 2 : ℝ) ^ (2 ^ Blam) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (2 ^ Blam) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
        _ = 1 / 2 := by norm_num
    simp only [hlam, succinct]; linarith
  have h1 : lam < 1 := by simp only [hlam, succinct]; linarith
  set m' := max mA mB with hm'
  have hm0 : 0 < m' := lt_of_lt_of_le G.hA (le_max_left _ _)
  set c1 := Nat.clog 2 (n + 2) with hc1
  set c2 := Nat.clog 2 m' with hc2
  set L := Bε + c1 + c2 + 5 with hL
  set B := Blam + Bε + c2 + L + 3 with hB
  set ε' : ℝ := (1 / 2 : ℝ) ^ (Bε + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have hε1 : ε' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨σ0, τ0, ho1, ho2, hp1, hp2, -, -⟩ := S62.main G r hr lam h0 h1 ε' hε0 hε1
  obtain ⟨u, -, -, hb, -, -, -, -, -, hv⟩ := SH.shapley_main G r hr lam h0 h1
  have hval : ∀ s, value G (discObj r lam) s = u s := hv
  -- unrounded consequences
  have hlo : ∀ (τ' : Strategy₂ n mA mB) s,
      u s - ε' ≤ expect G (σ0.toStrategy mB) τ' s (discObj r lam) := by
    intro τ' s
    have h := ho1 s
    rw [hval s] at h
    refine h.trans (ciInf_le ⟨0, ?_⟩ τ')
    rintro _ ⟨τ'', rfl⟩
    exact SH.expect_nonneg G _ _ s r hr lam h0 h1
  have hhi : ∀ (σ' : Strategy₁ n mA mB) s,
      expect G σ' (τ0.toStrategy mA) s (discObj r lam) ≤ u s + ε' := by
    intro σ' s
    have h := ho2 s
    rw [hval s] at h
    exact (le_ciSup ⟨1, by rintro _ ⟨σ'', rfl⟩; exact expect_le_one G r hr lam h0 h1 _ _ s⟩ σ').trans h
  -- rounding
  set K := 2 ^ Blam + Bε + 2 + c2 with hK
  have hKB : K + L ≤ 2 ^ B := B_bound Blam Bε c2 L
  have hKb := K_bound Blam Bε m' hm0
  have hL1 : 1 ≤ L := by omega
  have hcast : ((m' : ℕ) : ℝ) = ((max mA mB : ℕ) : ℝ) := rfl
  have hroundA : ∀ s, ∃ μ' ∈ Dset mA (mA * L) B, ∀ i, (0 < (σ0 s).1 i ↔ 0 < μ' i) ∧
      |μ' i - (σ0 s).1 i| ≤ (mA : ℝ) * (1 / 2 : ℝ) ^ (L - 1) * (σ0 s).1 i := by
    intro s
    refine RD.round_dist G.hA L B K hL1 (σ0 s).1 (σ0 s).2 (fun i hi => ?_) hKB
    exact (hKb.trans (hp1 s i hi.ne')) 
  have hroundB : ∀ s, ∃ μ' ∈ Dset mB (mB * L) B, ∀ i, (0 < (τ0 s).1 i ↔ 0 < μ' i) ∧
      |μ' i - (τ0 s).1 i| ≤ (mB : ℝ) * (1 / 2 : ℝ) ^ (L - 1) * (τ0 s).1 i := by
    intro s
    refine RD.round_dist G.hB L B K hL1 (τ0 s).1 (τ0 s).2 (fun i hi => ?_) hKB
    exact (hKb.trans (hp2 s i hi.ne'))
  choose fA hfA hfA2 using hroundA
  choose fB hfB hfB2 using hroundB
  let σt : Stationary₁ n mA := fun s => ⟨fA s, (hfA s).1⟩
  let τt : Stationary₂ n mB := fun s => ⟨fB s, (hfB s).1⟩
  set η : ℝ := (m' : ℝ) * (1 / 2 : ℝ) ^ (L - 1) with hη
  have hη0 : 0 ≤ η := by positivity
  have hbound : 8 * ((n : ℝ) + 2) * η ≤ ε' := eta_bound n m' Bε hm0
  have hη2 : η ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ 8 * ((n : ℝ) + 2) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hε2 : ε' ≤ 1 / 2 := by
      calc ε' = (1 / 2 : ℝ) ^ (Bε + 1) := rfl
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have h3 : η ≤ 8 * ((n : ℝ) + 2) * η := le_mul_of_one_le_left hη0 this
    linarith
  have hcA : ∀ s a, |(σt s).1 a - (σ0 s).1 a| ≤ η * (σ0 s).1 a := by
    intro s a
    refine (hfA2 s a).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ((σ0 s).2.1 a)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast le_max_left mA mB
  have hcB : ∀ s a, |(τt s).1 a - (τ0 s).1 a| ≤ η * (τ0 s).1 a := by
    intro s a
    refine (hfB2 s a).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ((τ0 s).2.1 a)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast le_max_right mA mB
  have hε2 : ε' + ε' = (1 / 2 : ℝ) ^ Bε := by
    simp only [hε', pow_succ]; ring
  have _ne1 : Nonempty (Strategy₂ n mA mB) := ⟨τ0.toStrategy mA⟩
  have _ne2 : Nonempty (Strategy₁ n mA mB) := ⟨σ0.toStrategy mB⟩
  refine ⟨σt, τt, ?_, ?_, ?_, ?_⟩
  · intro s
    refine le_ciInf fun τ' => ?_
    have := p1_core G r hr lam h0 h1 u σ0 σt η hη0 hη2 hcA ε' hlo τ' s
    rw [hval s]
    linarith
  · intro s
    refine ciSup_le fun σ' => ?_
    have := p2_core G r hr lam h0 h1 u τ0 τt η hη0 hη2 hcB ε' hhi σ' s
    rw [hval s]
    linarith
  · intro s
    exact Dset_mono (Nat.mul_le_mul_right _ (le_max_left mA mB)) (hfA s)
  · intro s
    exact Dset_mono (Nat.mul_le_mul_right _ (le_max_right mA mB)) (hfB s)

end fin2
end N65
end ConcurrentStochasticApprox.Approx

theorem solution {n mA mB : ℕ} (G : ConcurrentStochasticApprox.Approx.CSG n mA mB) (r : ConcurrentStochasticApprox.Approx.Reward n mA mB)
    (hr : ConcurrentStochasticApprox.Approx.IsReward r) (Blam Bε : ℕ) :
    ∃ (σ : ConcurrentStochasticApprox.Approx.Stationary₁ n mA) (τ : ConcurrentStochasticApprox.Approx.Stationary₂ n mB),
      ConcurrentStochasticApprox.Approx.IsEpsOptimal₁ G (ConcurrentStochasticApprox.Approx.discObj r (ConcurrentStochasticApprox.Approx.succinct Blam)) ((1 / 2 : ℝ) ^ Bε) (σ.toStrategy mB) ∧
      ConcurrentStochasticApprox.Approx.IsEpsOptimal₂ G (ConcurrentStochasticApprox.Approx.discObj r (ConcurrentStochasticApprox.Approx.succinct Blam)) ((1 / 2 : ℝ) ^ Bε) (τ.toStrategy mA) ∧
      (∀ s, (σ s).1 ∈ ConcurrentStochasticApprox.Approx.Dset mA (max mA mB * (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5))
        (Blam + Bε + Nat.clog 2 (max mA mB) +
          (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5) + 3)) ∧
      (∀ s, (τ s).1 ∈ ConcurrentStochasticApprox.Approx.Dset mB (max mA mB * (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5))
        (Blam + Bε + Nat.clog 2 (max mA mB) +
          (Bε + Nat.clog 2 (n + 2) + Nat.clog 2 (max mA mB) + 5) + 3)) :=
  ConcurrentStochasticApprox.Approx.N65.main65 G r hr Blam Bε
