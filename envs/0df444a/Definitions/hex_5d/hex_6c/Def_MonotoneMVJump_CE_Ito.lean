-- Prove2me | Definitions.hex_5d.hex_6c.Def_MonotoneMVJump_CE_Ito
-- name    : MonotoneMVJump_CE_Ito
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:51:22.174162+00:00
-- url     : https://prove2.me/theorems/5d6c0beb-96bd-57f1-9636-76b4462fe8b9
-- title:
--   Itô integrals of the zero and constant integrands
-- statement:
--   For a filtration $(\mathcal F_t)$ and a process $B$ with independent, centred, square-integrable increments ($B_b-B_a$ independent of $\mathcal F_a$, $E(B_b-B_a)^2=b-a$), we prove the Itô isometry for simple integrands and deduce: if $J$ is an Itô integral process of the zero integrand on $[0,T]$, then $J_t=0$ almost surely for every $t\le T$. We also show that $J\equiv0$ is the Itô integral of $0$ and that $B_{t\wedge T}-B_0$ is the Itô integral of $\mathbf 1_{\{u>0\}}$.
--
--   These facts let the counterexample evaluate the Brownian parts of wealth and factor equations.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {T : ℝ≥0} {B : ℝ≥0 → Ω → ℝ}

/-- Hypotheses on a real process `B` used for the Itô isometry of simple integrands. -/
structure IncHyp (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  meas : ∀ t, StronglyMeasurable[𝓕 t] (B t)
  indep : ∀ a b, a ≤ b →
    Indep (MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance) (𝓕 a) P
  mean : ∀ a b, a ≤ b → ∫ ω, (B b ω - B a ω) ∂P = 0
  sq : ∀ a b, a ≤ b → ∫⁻ ω, ‖B b ω - B a ω‖ₑ ^ 2 ∂P = ENNReal.ofReal ((b : ℝ) - a)

lemma indepFun_of_meas {a : ℝ≥0} {X Y : Ω → ℝ} (hX : Measurable[𝓕 a] X)
    (hY : Indep (MeasurableSpace.comap Y inferInstance) (𝓕 a) P) : IndepFun X Y P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left hY.symm hX.comap_le

lemma memLp_two_of_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ⊤) : MemLp f 2 P := by
  rw [memLp_two_iff_integrable_sq hf]
  refine ⟨hf.pow 2, ?_⟩
  unfold HasFiniteIntegral
  simpa [enorm_pow] using h

lemma lintegral_enorm_sq_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  have hint : Integrable (fun ω => f ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
  congr 1; funext ω
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

section Simple

variable (H : SimpleIntegrand 𝓕 P T)

lemma si_t_le (i : Fin H.r) : H.t i.castSucc ≤ H.t i.succ :=
  H.mono (Fin.castSucc_le_succ i)

lemma si_t_succ_le_castSucc {i j : Fin H.r} (h : i < j) : H.t i.succ ≤ H.t j.castSucc :=
  H.mono (Fin.succ_le_castSucc_iff.mpr h)

lemma si_t_le_T (i : Fin (H.r + 1)) : H.t i ≤ T :=
  calc H.t i ≤ H.t (Fin.last _) := H.mono (Fin.le_last i)
    _ = T := H.finish

/-- the truncated increment -/
noncomputable def siDB (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (i : Fin H.r) (ω : Ω) : ℝ :=
  B (min (H.t i.succ) u) ω - B (min (H.t i.castSucc) u) ω

lemma si_integral_eq_sum (u : ℝ≥0) (ω : Ω) :
    H.integral B u ω = ∑ i, H.ξ i ω * siDB H B u i ω := rfl

variable (hB : IncHyp 𝓕 P B)
include hB

lemma siDB_meas (u : ℝ≥0) (i : Fin H.r) : Measurable[𝓕 (H.t i.succ)] (siDB H B u i) := by
  unfold siDB
  have h1 : Measurable[𝓕 (H.t i.succ)] (B (min (H.t i.succ) u)) :=
    ((hB.meas _).mono (𝓕.mono (min_le_left _ _))).measurable
  have h2 : Measurable[𝓕 (H.t i.succ)] (B (min (H.t i.castSucc) u)) :=
    ((hB.meas _).mono (𝓕.mono ((min_le_left _ _).trans (si_t_le H i)))).measurable
  exact h1.sub h2

lemma siDB_indep (u : ℝ≥0) (i : Fin H.r) {X : Ω → ℝ} (hX : Measurable[𝓕 (H.t i.castSucc)] X)
    [IsProbabilityMeasure P] : IndepFun X (siDB H B u i) P := by
  by_cases hu : u ≤ H.t i.castSucc
  · have : siDB H B u i = fun _ => 0 := by
      funext ω; unfold siDB
      rw [min_eq_right (hu.trans (si_t_le H i)), min_eq_right hu, sub_self]
    rw [this]; exact indepFun_const_right _ _
  · push Not at hu
    have hmin : min (H.t i.castSucc) u = H.t i.castSucc := min_eq_left hu.le
    have := hB.indep (H.t i.castSucc) (min (H.t i.succ) u) (le_min (si_t_le H i) hu.le)
    unfold siDB; rw [hmin]
    exact indepFun_of_meas hX this

lemma siDB_mean (u : ℝ≥0) (i : Fin H.r) : ∫ ω, siDB H B u i ω ∂P = 0 := by
  by_cases hu : u ≤ H.t i.castSucc
  · have : siDB H B u i = fun _ => 0 := by
      funext ω; unfold siDB
      rw [min_eq_right (hu.trans (si_t_le H i)), min_eq_right hu, sub_self]
    rw [this]; simp
  · push Not at hu
    have hmin : min (H.t i.castSucc) u = H.t i.castSucc := min_eq_left hu.le
    unfold siDB; rw [hmin]
    exact hB.mean _ _ (le_min (si_t_le H i) hu.le)

lemma siDB_sq (u : ℝ≥0) (i : Fin H.r) :
    ∫⁻ ω, ‖siDB H B u i ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((H.t i.succ : ℝ) - H.t i.castSucc) := by
  by_cases hu : u ≤ H.t i.castSucc
  · have : siDB H B u i = fun _ => 0 := by
      funext ω; unfold siDB
      rw [min_eq_right (hu.trans (si_t_le H i)), min_eq_right hu, sub_self]
    rw [this]; simp
  · push Not at hu
    have hmin : min (H.t i.castSucc) u = H.t i.castSucc := min_eq_left hu.le
    unfold siDB; rw [hmin, hB.sq _ _ (le_min (si_t_le H i) hu.le)]
    apply ENNReal.ofReal_le_ofReal
    have : ((min (H.t i.succ) u : ℝ≥0) : ℝ) ≤ H.t i.succ := by exact_mod_cast min_le_left _ _
    linarith

set_option linter.unusedSectionVars false

variable [IsProbabilityMeasure P]

lemma si_xi_meas (i : Fin H.r) : Measurable[𝓕 (H.t i.castSucc)] (H.ξ i) := (H.meas i).measurable

omit hB in
lemma si_xi_meas' (i : Fin H.r) : Measurable (H.ξ i) := (H.meas i).measurable.mono (𝓕.le _) le_rfl

lemma siDB_meas' (u : ℝ≥0) (i : Fin H.r) : Measurable (siDB H B u i) :=
  (siDB_meas H hB u i).mono (𝓕.le _) le_rfl

lemma si_lintegral_a (u : ℝ≥0) (i : Fin H.r) :
    ∫⁻ ω, ‖H.ξ i ω * siDB H B u i ω‖ₑ ^ 2 ∂P
      = (∫⁻ ω, ‖H.ξ i ω‖ₑ ^ 2 ∂P) * ∫⁻ ω, ‖siDB H B u i ω‖ₑ ^ 2 ∂P := by
  have hind := siDB_indep H hB u i (si_xi_meas H hB i)
  simp_rw [enorm_mul, mul_pow]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((si_xi_meas' H i).enorm.pow_const 2) ((siDB_meas' H hB u i).enorm.pow_const 2)
    (hind.comp (measurable_enorm.pow_const 2) (measurable_enorm.pow_const 2))

lemma si_a_memLp (u : ℝ≥0) (i : Fin H.r) :
    MemLp (fun ω => H.ξ i ω * siDB H B u i ω) 2 P := by
  apply memLp_two_of_lintegral (((si_xi_meas' H i).mul (siDB_meas' H hB u i)).aestronglyMeasurable)
  show ∫⁻ ω, ‖H.ξ i ω * siDB H B u i ω‖ₑ ^ 2 ∂P < ⊤
  rw [si_lintegral_a H hB]
  exact ENNReal.mul_lt_top (H.sq i) ((siDB_sq H hB u i).trans_lt ENNReal.ofReal_lt_top)

lemma si_cross (u : ℝ≥0) {i j : Fin H.r} (hij : i < j) :
    ∫ ω, (H.ξ i ω * siDB H B u i ω) * (H.ξ j ω * siDB H B u j ω) ∂P = 0 := by
  have hti : H.t i.castSucc ≤ H.t j.castSucc :=
    (si_t_le H i).trans (si_t_succ_le_castSucc H hij)
  have hX : Measurable[𝓕 (H.t j.castSucc)]
      (fun ω => H.ξ i ω * siDB H B u i ω * H.ξ j ω) := by
    have h1 : Measurable[𝓕 (H.t j.castSucc)] (H.ξ i) :=
      (si_xi_meas H hB i).mono (𝓕.mono hti) le_rfl
    have h2 : Measurable[𝓕 (H.t j.castSucc)] (siDB H B u i) :=
      (siDB_meas H hB u i).mono (𝓕.mono (si_t_succ_le_castSucc H hij)) le_rfl
    exact (h1.mul h2).mul (si_xi_meas H hB j)
  have hind := siDB_indep H hB u j hX
  have heq : (fun ω => (H.ξ i ω * siDB H B u i ω) * (H.ξ j ω * siDB H B u j ω))
      = fun ω => (H.ξ i ω * siDB H B u i ω * H.ξ j ω) * siDB H B u j ω := by
    funext ω; ring
  rw [heq, hind.integral_fun_mul_eq_mul_integral
    (hX.mono (𝓕.le _) le_rfl).aestronglyMeasurable (siDB_meas' H hB u j).aestronglyMeasurable]
  simp [siDB_mean H hB u j]

/-- Itô isometry bound for simple integrands. -/
lemma si_isometry (u : ℝ≥0) :
    ∫⁻ ω, ‖H.integral B u ω‖ₑ ^ 2 ∂P
      ≤ ∑ i, (∫⁻ ω, ‖H.ξ i ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal ((H.t i.succ : ℝ) - H.t i.castSucc) := by
  set a : Fin H.r → Ω → ℝ := fun i ω => H.ξ i ω * siDB H B u i ω with ha
  have hmem : ∀ i, MemLp (a i) 2 P := fun i => si_a_memLp H hB u i
  have hsum : MemLp (fun ω => ∑ i, a i ω) 2 P := memLp_finsetSum _ (fun i _ => hmem i)
  have hI : ∀ ω, H.integral B u ω = ∑ i, a i ω := fun ω => rfl
  simp_rw [hI]
  rw [lintegral_enorm_sq_eq hsum]
  have hexp : ∫ ω, (∑ i, a i ω) ^ 2 ∂P = ∑ i, ∫ ω, a i ω ^ 2 ∂P := by
    have h1 : (fun ω => (∑ i, a i ω) ^ 2) = fun ω => ∑ i, ∑ j, a i ω * a j ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    have hint : ∀ i j, Integrable (fun ω => a i ω * a j ω) P :=
      fun i j => (hmem i).integrable_mul (hmem j)
    have hint2 : ∀ i, Integrable (fun ω => ∑ j, a i ω * a j ω) P :=
      fun i => integrable_finsetSum _ (fun j _ => hint i j)
    rw [h1, integral_finsetSum _ (fun i _ => hint2 i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    rw [Finset.sum_eq_single i]
    · congr 1; funext ω; ring
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · have := si_cross H hB u h
        rw [show (fun ω => a i ω * a j ω) = fun ω => a j ω * a i ω by funext ω; ring]
        exact this
      · exact si_cross H hB u h
    · simp
  rw [hexp, ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun ω => sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← lintegral_enorm_sq_eq (hmem i), si_lintegral_a H hB]
  exact mul_le_mul_right (siDB_sq H hB u i) _

omit [IsProbabilityMeasure P] hB in
lemma si_eval_on (ω : Ω) (i : Fin H.r) (s : ℝ)
    (hs : s ∈ Set.Ioc (H.t i.castSucc : ℝ) (H.t i.succ)) :
    H.eval s.toNNReal ω = H.ξ i ω := by
  have hs0 : 0 < s := lt_of_le_of_lt (NNReal.coe_nonneg _) hs.1
  unfold SimpleIntegrand.eval
  rw [Finset.sum_eq_single i]
  · rw [if_pos]
    constructor
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0.le]; exact hs.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0.le]; exact hs.2
  · intro j _ hji
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0.le] at h1
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0.le] at h2
    rcases lt_or_gt_of_ne hji with h | h
    · have := si_t_succ_le_castSucc H h
      have : (H.t j.succ : ℝ) ≤ H.t i.castSucc := by exact_mod_cast this
      linarith [hs.1]
    · have := si_t_succ_le_castSucc H h
      have : (H.t i.succ : ℝ) ≤ H.t j.castSucc := by exact_mod_cast this
      linarith [hs.2]
  · simp

omit [IsProbabilityMeasure P] hB in
lemma si_eval_lower (ω : Ω) :
    ∑ i, ‖H.ξ i ω‖ₑ ^ 2 * ENNReal.ofReal ((H.t i.succ : ℝ) - H.t i.castSucc)
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, ‖H.eval s.toNNReal ω‖ₑ ^ 2 := by
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i : Fin H.r => Set.Ioc (H.t i.castSucc : ℝ) (H.t i.succ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases lt_or_gt_of_ne hij with h | h
    · have := si_t_succ_le_castSucc H h
      have : (H.t i.succ : ℝ) ≤ H.t j.castSucc := by exact_mod_cast this
      linarith [hx.2, hx'.1]
    · have := si_t_succ_le_castSucc H h
      have : (H.t j.succ : ℝ) ≤ H.t i.castSucc := by exact_mod_cast this
      linarith [hx.1, hx'.2]
  have hsub : (⋃ i : Fin H.r, Set.Ioc (H.t i.castSucc : ℝ) (H.t i.succ)) ⊆ Set.Icc 0 (T : ℝ) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have h0 : (0 : ℝ) ≤ H.t i.castSucc := NNReal.coe_nonneg _
    have hT : (H.t i.succ : ℝ) ≤ T := by exact_mod_cast si_t_le_T H i.succ
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  calc ∑ i, ‖H.ξ i ω‖ₑ ^ 2 * ENNReal.ofReal ((H.t i.succ : ℝ) - H.t i.castSucc)
      = ∑' i : Fin H.r, ∫⁻ s in Set.Ioc (H.t i.castSucc : ℝ) (H.t i.succ),
          ‖H.eval s.toNNReal ω‖ₑ ^ 2 := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [setLIntegral_congr_fun measurableSet_Ioc
          (fun s hs => by rw [si_eval_on H ω i s hs])]
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
    _ = ∫⁻ s in ⋃ i : Fin H.r, Set.Ioc (H.t i.castSucc : ℝ) (H.t i.succ),
          ‖H.eval s.toNNReal ω‖ₑ ^ 2 :=
        (lintegral_iUnion (fun i => measurableSet_Ioc) hdisj _).symm
    _ ≤ _ := lintegral_mono_set hsub

end Simple

/-- An Itô integral of the zero integrand vanishes almost surely at every time. -/
lemma ito_zero_ae [IsProbabilityMeasure P] (hB : IncHyp 𝓕 P B) {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T B (fun _ _ => 0) J) (t : ℝ≥0) (ht : t ≤ T) :
    J t =ᵐ[P] 0 := by
  obtain ⟨_, hJa, Hs, h1, h2⟩ := hJ
  have h2 := h2 t ht
  simp only [sub_zero] at h1
  -- the simple integrals tend to zero in L²
  have hbound : ∀ m, ∫⁻ ω, ‖(Hs m).integral B t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖(Hs m).eval s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
    intro m
    refine (si_isometry (Hs m) hB t).trans ?_
    calc ∑ i, (∫⁻ ω, ‖(Hs m).ξ i ω‖ₑ ^ 2 ∂P) *
          ENNReal.ofReal (((Hs m).t i.succ : ℝ) - (Hs m).t i.castSucc)
        = ∫⁻ ω, ∑ i, ‖(Hs m).ξ i ω‖ₑ ^ 2 *
          ENNReal.ofReal (((Hs m).t i.succ : ℝ) - (Hs m).t i.castSucc) ∂P := by
          rw [lintegral_finsetSum _ (fun i _ =>
            ((si_xi_meas' (Hs m) i).enorm.pow_const 2).mul_const _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_mul_const _ ((si_xi_meas' (Hs m) i).enorm.pow_const 2)]
      _ ≤ _ := lintegral_mono fun ω => si_eval_lower (Hs m) ω
  have hI : Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral B t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun m => zero_le) hbound
  -- hence `E|J t|² = 0`
  have hle : ∀ m, ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤
      2 * ∫⁻ ω, ‖(Hs m).integral B t ω‖ₑ ^ 2 ∂P
        + 2 * ∫⁻ ω, ‖(Hs m).integral B t ω - J t ω‖ₑ ^ 2 ∂P := by
    intro m
    have hIm : Measurable ((Hs m).integral B t) :=
      Finset.measurable_sum _ (fun i _ => (si_xi_meas' (Hs m) i).mul (siDB_meas' (Hs m) hB t i))
    calc ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, 2 * (‖(Hs m).integral B t ω‖ₑ ^ 2
            + ‖(Hs m).integral B t ω - J t ω‖ₑ ^ 2) ∂P := lintegral_mono fun ω => by
          have h : ‖J t ω‖ₑ ≤ ‖(Hs m).integral B t ω‖ₑ + ‖(Hs m).integral B t ω - J t ω‖ₑ := by
            calc ‖J t ω‖ₑ = ‖(Hs m).integral B t ω - ((Hs m).integral B t ω - J t ω)‖ₑ := by
                  congr 1; ring
              _ ≤ _ := enorm_sub_le
          calc ‖J t ω‖ₑ ^ 2 ≤ (‖(Hs m).integral B t ω‖ₑ + ‖(Hs m).integral B t ω - J t ω‖ₑ) ^ 2 := by
                gcongr
            _ ≤ _ := by
                rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
                have := add_sq_le (a := ‖(Hs m).integral B t ω‖₊) (b := ‖(Hs m).integral B t ω - J t ω‖₊)
                exact_mod_cast this
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hIm.enorm.pow_const 2)]
          ring
  have hlim : Tendsto (fun m => 2 * ∫⁻ ω, ‖(Hs m).integral B t ω‖ₑ ^ 2 ∂P
        + 2 * ∫⁻ ω, ‖(Hs m).integral B t ω - J t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul hI (Or.inr (ENNReal.ofNat_ne_top (n := 2)))).add
      (ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
    simpa using this
  have hzero : ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hmeas : Measurable (J t) := ((hJa t).mono (𝓕.le t)).measurable
  rw [lintegral_eq_zero_iff (hmeas.enorm.pow_const 2)] at hzero
  filter_upwards [hzero] with ω hω
  simpa using hω

end MonotoneMVJump.Compare.CE

namespace MonotoneMVJump.Compare.CE

open Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {T : ℝ≥0} {B : ℝ≥0 → Ω → ℝ}

/-- the two-point partition `0 ≤ T` with a constant coefficient `c` -/
noncomputable def constSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0)
    (c : ℝ) : SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := rfl
  finish := rfl
  ξ := fun _ _ => c
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by
    rw [lintegral_const]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

lemma constSI_eval (c : ℝ) (s : ℝ≥0) (ω : Ω) [IsFiniteMeasure P] :
    (constSI 𝓕 P T c).eval s ω = if 0 < s ∧ s ≤ T then c else 0 := by
  show (∑ i : Fin 1, if (![0, T] : Fin 2 → ℝ≥0) i.castSucc < s ∧ s ≤ (![0, T] : Fin 2 → ℝ≥0) i.succ
    then c else 0) = _
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp

lemma constSI_integral (c : ℝ) (u : ℝ≥0) (ω : Ω) [IsFiniteMeasure P] :
    (constSI 𝓕 P T c).integral B u ω = c * (B (min T u) ω - B 0 ω) := by
  show (∑ i : Fin 1, c * (B (min ((![0, T] : Fin 2 → ℝ≥0) i.succ) u) ω
    - B (min ((![0, T] : Fin 2 → ℝ≥0) i.castSucc) u) ω)) = _
  simp

lemma isStronglyProgressive_det (f : ℝ≥0 → ℝ) (hf : Measurable f) :
    IsStronglyProgressive 𝓕 (fun u (_ : Ω) => f u) := by
  intro i
  exact (hf.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable

lemma isItoIntegral_zero [IsFiniteMeasure P] :
    IsItoIntegral 𝓕 P T B (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const _ _, by simp⟩, stronglyAdapted_const _ _,
    fun _ => constSI 𝓕 P T 0, ?_, ?_⟩
  · simp [constSI_eval]
  · intro t _; simp [constSI_integral]

lemma isItoIntegral_one [IsFiniteMeasure P] (hB : ∀ t, StronglyMeasurable[𝓕 t] (B t)) :
    IsItoIntegral 𝓕 P T B (fun u _ => if 0 < u then 1 else 0)
      (fun u ω => B (min T u) ω - B 0 ω) := by
  refine ⟨⟨isStronglyProgressive_det _ ?_, ?_⟩, ?_, fun _ => constSI 𝓕 P T 1, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · calc ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
          ‖(if 0 < s.toNNReal then (1 : ℝ) else 0)‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, 1 ∂volume ∂P := by
          gcongr with ω s
          split_ifs <;> simp
      _ < ⊤ := by simp [ENNReal.mul_lt_top, measure_lt_top]
  · intro t
    have h1 : StronglyMeasurable[𝓕 t] (B (min T t)) := (hB _).mono (𝓕.mono (min_le_right _ _))
    have h2 : StronglyMeasurable[𝓕 t] (B 0) := (hB _).mono (𝓕.mono (zero_le))
    exact h1.sub h2
  · have : ∀ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(constSI 𝓕 P T 1).eval s.toNNReal ω - (if 0 < s.toNNReal then (1 : ℝ) else 0)‖ₑ ^ 2
          = 0 := by
      intro ω
      rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0)]
      · simp
      · intro s hs
        show ‖(constSI 𝓕 P T 1).eval s.toNNReal ω - _‖ₑ ^ 2 = 0
        rw [constSI_eval]
        have : s.toNNReal ≤ T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
        simp [this]
    exact (tendsto_congr fun m => (lintegral_congr fun ω => this ω).trans lintegral_zero).mpr
      tendsto_const_nhds
  · intro t _
    simp [constSI_integral]


