-- Prove2me | Definitions.hex_54.hex_ab.Def_MonotoneMVJump_CE_DD
-- name    : MonotoneMVJump_CE_DD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:57:57.554526+00:00
-- url     : https://prove2.me/theorems/54aba391-d7b2-53e7-9a2c-3752569a0ab3
-- title:
--   A Doléans-Dade density with heavy-tailed tilt
-- statement:
--   Define
--   $$\mathcal E_s=1-m_1(s\wedge1)+\sum_{\text{atoms }(u,p),\ 0<u\le s\wedge1}|p|,\qquad \phi_u(p)=\frac{|p|}{\mathcal E_{u-}} .$$
--   Then $\mathcal E_{u-}\ge 6/7>0$, the left-limit process is predictable, $\phi$ is (predictable)$\otimes$Borel measurable, $\mathcal E$ solves the Doléans-Dade equation $d\mathcal E_s=\mathcal E_{s-}\int\phi_s(p)\,\tilde N(ds,dp)$ from $\mathcal E_0=1$, and $E[\mathcal E_1]=1$, $E[\mathcal E_1^2]<\infty$, $\mathcal E_1\ge0$. So $(\eta,\phi)=(0,\phi)\in\mathcal M^0$.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_65.hex_10.Def_MonotoneMVJump_CE_MV
import Definitions.hex_3b.hex_97.Def_MonotoneMVJump_CE_Pred

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

lemma tendsto_stepLT_left (a : ℝ≥0) (c : ℝ) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => if a < s then c else 0) (𝓝[<] t) (𝓝 (if a < t then c else 0)) := by
  by_cases hat : a < t
  · rw [if_pos hat]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hat)] with s hs
    rw [if_pos (show a < s from hs)]
  · rw [if_neg hat]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [if_neg (not_lt.mpr (le_trans (le_of_lt hs) (not_lt.mp hat)))]

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

/-- the predictable version of the left limit of `Ed` -/
noncomputable def Lpred (u : ℝ≥0) (ω : Ω0 Ωp) : ℝ :=
  1 - m1 * ((min u 1 : ℝ≥0) : ℝ) +
    ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, if q.1 < u then |q.2| else 0

/-- the density process `ℰ_s = 1 + Σ_{atoms ≤ s∧1} |p| − m₁ (s ∧ 1)` -/
noncomputable def Ed (s : ℝ≥0) (ω : Ω0 Ωp) : ℝ :=
  1 - m1 * ((min s 1 : ℝ≥0) : ℝ) + Ssum K X (min s 1) ω

/-- the Doléans-Dade jump coefficient `ϕ(u, p) = |p| / ℰ_{u−}` -/
noncomputable def phiE (u : ℝ≥0) (ω : Ω0 Ωp) (p : ℝ) : ℝ := |p| / Lpred K X u ω

omit [MeasurableSpace Ωp] in
lemma Lpred_pos (u : ℝ≥0) (ω : Ω0 Ωp) : 0 < Lpred K X u ω := by
  unfold Lpred
  have h1 : ((min u 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right u 1
  have h2 : 0 ≤ ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, (if q.1 < u then |q.2| else 0) :=
    Finset.sum_nonneg fun q _ => by split_ifs <;> simp
  have h3 := m1_eq
  nlinarith

omit [MeasurableSpace Ωp] in
lemma Ed_eq (s : ℝ≥0) (ω : Ω0 Ωp) : Ed K X s ω = 1 - m1 * ((min s 1 : ℝ≥0) : ℝ) +
    ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, if q.1 ≤ s then |q.2| else 0 := by
  rw [Ed, Ssum_min]

omit [MeasurableSpace Ωp] in
lemma tendsto_Lpred (ω : Ω0 Ωp) (u : ℝ≥0) :
    Tendsto (fun v => Lpred K X v ω) (𝓝[<] u) (𝓝 (Lpred K X u ω)) := by
  unfold Lpred
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun q _ => tendsto_stepLT_left q.1 |q.2| u)
  refine (Continuous.tendsto ?_ u).mono_left nhdsWithin_le_nhds
  fun_prop

omit [MeasurableSpace Ωp] in
lemma leftLim_Ed (ω : Ω0 Ωp) (u : ℝ≥0) :
    Function.leftLim (fun v => Ed K X v ω) u = Lpred K X u ω := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with h | h
  · subst h
    rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]
    have h0 : Ssum K X 0 ω = 0 := by
      rw [Ssum, Fs00_zero]; simp
    simp only [Ed, Lpred, min_eq_left (zero_le : (0 : ℝ≥0) ≤ 1), NNReal.coe_zero, mul_zero,
      sub_zero, not_lt_zero', if_false, Finset.sum_const_zero, add_zero, h0]
  · refine leftLim_eq h ?_
    have e : (fun v => Ed K X v ω) = fun v => (1 - m1 * ((min v 1 : ℝ≥0) : ℝ)) +
        ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, (if q.1 ≤ v then |q.2| else 0) :=
      funext fun v => Ed_eq K X v ω
    have hc : Tendsto (fun v : ℝ≥0 => 1 - m1 * ((min v 1 : ℝ≥0) : ℝ)) (𝓝[<] u)
        (𝓝 (1 - m1 * ((min u 1 : ℝ≥0) : ℝ))) := by
      refine (Continuous.tendsto ?_ u).mono_left nhdsWithin_le_nhds
      fun_prop
    have hs := tendsto_finset_sum_step_left (Fs (N00 K X) (hfin00 K X) ω 1)
      (fun q => q.1) (fun q => |q.2|) u
    rw [e]
    exact hc.add hs

omit [MeasurableSpace Ωp] in
lemma jmp_Ed (u : ℝ≥0) (ω : Ω0 Ωp) (p : ℝ) :
    Function.leftLim (fun v => Ed K X v ω) u * phiE K X u ω p = |p| := by
  rw [leftLim_Ed, phiE]
  field_simp [(Lpred_pos K X u ω).ne']

omit [MeasurableSpace Ωp] in
lemma ofReal_Lsum (u : ℝ≥0) (ω : Ω0 Ωp) :
    ENNReal.ofReal (∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, if q.1 < u then |q.2| else 0) =
      ∑' j, ENNReal.ofReal (d j) * cnt (N00 K X) ω ((Set.Ioo 0 u ∩ Set.Iic 1) ×ˢ {d j}) := by
  classical
  rw [← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg (fun q _ => abs_nonneg _)]
  have := sum_eq_tsum_cnt (N00 K X) (N00_mark K X) ω
    ((Fs (N00 K X) (hfin00 K X) ω 1).filter (fun q => q.1 < u))
    (Set.Ioo 0 u ∩ Set.Iic 1)
    (fun q => by rw [Finset.mem_filter, mem_Fs]; simp [Set.mem_Ioo]; tauto)
    (fun p => ENNReal.ofReal |p|)
  rw [this]
  refine tsum_congr fun j => ?_
  rw [abs_of_pos (d_pos j)]

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

lemma measurable_filt_Lpred (u : ℝ≥0) : Measurable[(M0 μp K X).filt u] (Lpred K X u) := by
  have : Lpred K X u = fun ω => 1 - m1 * ((min u 1 : ℝ≥0) : ℝ) +
      (∑' j, ENNReal.ofReal (d j) * cnt (N00 K X) ω ((Set.Ioo 0 u ∩ Set.Iic 1) ×ˢ {d j})).toReal := by
    funext ω
    rw [Lpred, ← ofReal_Lsum, ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)]
  rw [this]
  refine measurable_const.add (Measurable.ennreal_toReal (Measurable.ennreal_tsum fun j => ?_))
  refine (measurable_filt_cnt K X hK hX hd u
    ((measurableSet_Ioo.inter measurableSet_Iic).prod (measurableSet_singleton _)) ?_).const_mul _
  exact Set.prod_mono (fun x hx => le_of_lt hx.1.2) (Set.subset_univ _)

lemma predictable_Lpred :
    Measurable[(M0 μp K X).filt.predictable] (fun q : ℝ≥0 × Ω0 Ωp => Lpred K X q.1 q.2) :=
  predictable_of_leftCont _ _ (measurable_filt_Lpred K X hK hX hd)
    (fun ω u _ => tendsto_Lpred K X ω u)

lemma measurable_filt_Ed (s : ℝ≥0) : Measurable[(M0 μp K X).filt s] (Ed K X s) := by
  have h1 : Measurable[(M0 μp K X).filt s] (Ssum K X (min s 1)) :=
    (measurable_filt_Ssum K X hK hX hd (min s 1)).mono
      ((M0 μp K X).filt.mono (min_le_left s 1)) le_rfl
  exact measurable_const.add h1

lemma solvesDD_Ed :
    (M0 μp K X).SolvesDD 0 1 (fun _ _ => 0) (fun _ _ => 0) (phiE K X) (Ed K X) := by
  refine ⟨fun s => (measurable_filt_Ed K X hK hX hd s).stronglyMeasurable, ?_, ?_⟩
  · refine Eventually.of_forall fun ω => ?_
    have : (fun u => Ed K X u ω) = fun u => (1 - m1 * ((min u 1 : ℝ≥0) : ℝ)) +
        Ssum K X (min u 1) ω := rfl
    rw [this]
    exact IsCadlag.add' (isCadlag_of_continuous' (by fun_prop)) (isCadlag_Ssum_min K X ω)
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩
    · have : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then Ed K X u ω * (fun _ _ => (0 : ℝ)) u ω
          else 0) = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp
      rw [this]; exact isItoIntegral_zero
    · have : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then Ed K X u ω * (fun _ _ => (0 : ℝ)) u ω
          else 0) = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp
      rw [this]; exact isItoIntegral_zero
    · intro s _ hs1
      refine Eventually.of_forall fun ω => ⟨?_, ?_, ?_, ?_⟩
      · exact (hfin00 K X ω (M0 μp K X).T).subset fun q hq => ⟨hq.1, hq.2.2⟩
      · exact integrableOn_zero
      · have : (fun q : ℝ × ℝ => Function.leftLim (fun v => Ed K X v ω) q.1.toNNReal *
            phiE K X q.1.toNNReal ω q.2) = fun q => |q.2| := by
          funext q; exact jmp_Ed K X _ ω _
        rw [this]
        exact integrable_abs.comp_snd _
      · have hH : (fun (ω' : Ω0 Ωp) (u : ℝ≥0) (p : ℝ) => if (0 : ℝ≥0) < u then
            Function.leftLim (fun v => Ed K X v ω') u * phiE K X u ω' p else 0)
            = fun ω' u p => if (0 : ℝ≥0) < u then (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (1 : ℝ)) u ω' * |p|
              else 0 := by
          funext ω' u p; rw [jmp_Ed, one_mul]
        have hs : min s 1 = s := min_eq_left hs1
        have e1 : (M0 μp K X).ν = nu := rfl
        have e2 : (M0 μp K X).N = N00 K X := rfl
        rw [hH, e1, e2, compSum_eval (N00 K X) (hfin00 K X), compSum_eval (N00 K X) (hfin00 K X),
          Fs00_zero]
        simp only [Ed, hs, Finset.sum_empty, NNReal.coe_zero, intervalIntegral.integral_same,
          mul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul, sub_self, add_zero,
          one_mul, zero_add, mul_one]
        unfold Ssum
        ring

lemma inMt_Ed :
    (M0 μp K X).InMt 0 (fun _ _ => 0) (fun _ _ => 0) (phiE K X) (Ed K X) := by
  have hT : (M0 μp K X).T = 1 := rfl
  have hE1 : ∀ ω, Ed K X 1 ω = (1 - m1) + Ssum K X 1 ω := by
    intro ω; simp [Ed]
  have hm := m1_eq
  refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, ?_, solvesDD_Ed K X hK hX hd,
    ?_, ?_, ?_⟩
  · have hm1 : Measurable[MeasurableSpace.prod (M0 μp K X).filt.predictable inferInstance]
        (fun q : (ℝ≥0 × Ω0 Ωp) × ℝ => Lpred K X q.1.1 q.1.2) :=
      (predictable_Lpred K X hK hX hd).comp
        (@measurable_fst _ _ (M0 μp K X).filt.predictable _)
    have hm2 : Measurable[MeasurableSpace.prod (M0 μp K X).filt.predictable inferInstance]
        (fun q : (ℝ≥0 × Ω0 Ωp) × ℝ => |q.2|) :=
      (continuous_abs.measurable).comp (@measurable_snd _ _ (M0 μp K X).filt.predictable _)
    have hdiv : Measurable (fun x : ℝ × ℝ => x.1 / x.2) := measurable_fst.div measurable_snd
    exact hdiv.comp (hm2.prodMk hm1)
  · rw [hT]
    have hb : ∀ ω, ‖Ed K X 1 ω‖ₑ ^ 2 ≤ 2 + 2 * ENNReal.ofReal (Ssum K X 1 ω) ^ 2 := by
      intro ω
      have hS := Ssum_nonneg K X 1 ω
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow hS, sq_abs]
      have : (2 : ℝ≥0∞) + 2 * ENNReal.ofReal (Ssum K X 1 ω ^ 2) =
          ENNReal.ofReal (2 + 2 * Ssum K X 1 ω ^ 2) := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
      rw [this]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hE1]
      nlinarith [sq_nonneg (1 - m1 - Ssum K X 1 ω)]
    calc ∫⁻ ω, ‖Ed K X 1 ω‖ₑ ^ 2 ∂(M0 μp K X).P
        ≤ ∫⁻ ω, 2 + 2 * ENNReal.ofReal (Ssum K X 1 ω) ^ 2 ∂(P0 μp) := lintegral_mono hb
      _ = 2 + 2 * ∫⁻ ω, ENNReal.ofReal (Ssum K X 1 ω) ^ 2 ∂(P0 μp) := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
            ((measurable_Ssum K X hK hX hd 1).ennreal_ofReal.pow_const 2)]
          simp
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.mul_lt_top (by simp)
          (lintegral_Ssum_sq_lt_top K X hK hX hd 1)⟩
  · rw [hT]
    show ∫ ω, Ed K X 1 ω ∂(P0 μp) = 1
    simp_rw [hE1]
    rw [integral_add (integrable_const _) (integrable_Ssum K X hK hX hd 1), integral_const,
      integral_Ssum K X hK hX hd 1]
    simp
  · rw [hT]
    refine Eventually.of_forall fun ω => ?_
    rw [hE1]
    have := Ssum_nonneg K X 1 ω
    linarith

end MonotoneMVJump.Compare.CE


