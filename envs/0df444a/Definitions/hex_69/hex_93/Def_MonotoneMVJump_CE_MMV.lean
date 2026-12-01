-- Prove2me | Definitions.hex_69.hex_93.Def_MonotoneMVJump_CE_MMV
-- name    : MonotoneMVJump_CE_MMV
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:59:55.382158+00:00
-- url     : https://prove2.me/theorems/6993a87b-7028-5613-ac30-7cde5a1c851a
-- title:
--   The MMV value equals the initial wealth
-- statement:
--   For every MMV-admissible pair $(\pi,X)$ in the counterexample market, $X_1=x$ almost surely. Testing the MMV preference against the trivial Doléans-Dade measure ($\mathcal E\equiv1$, $\mathbb Q=\mathbb P$) gives $V_\theta(X_1)\le E[X_1]=x$, so
--   $$\sup_{\pi\in\mathcal A}V^{\mathcal Q^0}_\theta(X^\pi_T)\le x .$$
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_81.hex_2e.Def_MonotoneMVJump_CE_Kill2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)
  (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

/-- an MMV-admissible strategy cannot move the terminal wealth -/
lemma Y_one_eq {x : ℝ} {π Y : ℝ≥0 → Ω0 Ωp → ℝ} (hA : (M0 μp K X).AdmA 0 x Zf π Y) :
    ∀ᵐ ω ∂(P0 μp), Y 1 ω = x := by
  have hI := fpi_zero K X hK hX hd hA
  obtain ⟨hπ, hW, _⟩ := hA
  have hfp := measurable_fpi K X hK hX hd hπ
  have hf' : Measurable (fpi π) := hfp.mono (pred_le_prod _) le_rfl
  have ha : ∀ᵐ ω ∂(P0 μp), ∑' i, ((E00 K X hK hX).act i ∩
      (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' Set.univ).indicator
      (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω = 0 := by
    have hcf := cf (E00 K X hK hX) (M0 μp K X).filt (P0 μp) (isFPoisson_M0 K X hK hX hd)
      MeasurableSet.univ (fpi π) hfp
    rw [hI, mul_zero] at hcf
    refine (lintegral_eq_zero_iff (Measurable.ennreal_tsum fun i =>
      (hf'.comp (((E00 K X hK hX).measA i).fst.prodMk measurable_id)).indicator
        (((E00 K X hK hX).measAct i).inter
          (((E00 K X hK hX).measA i).snd MeasurableSet.univ)))).1 hcf
  have hb : ∀ᵐ ω ∂(P0 μp), ∫⁻ u, fpi π (u, ω) ∂lebPos = 0 := by
    rw [lintegral_prod_symm _ hf'.aemeasurable] at hI
    exact (lintegral_eq_zero_iff hf'.lintegral_prod_left').1 hI
  filter_upwards [ha, hb, rep_ae K X hK hX hd hW 1 le_rfl] with ω hωa hωb hωr
  rw [hωr.1, Rep]
  have hsum : ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, π q.1 ω * |q.2| = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨hN, h0, h1⟩ := (mem_Fs _ _).1 hq
    rw [(E00 K X hK hX).eq] at hN
    obtain ⟨i, hi, rfl⟩ := hN
    have hz := ENNReal.tsum_eq_zero.1 hωa i
    rw [Set.indicator_of_mem (show ω ∈ (E00 K X hK hX).act i ∩
        (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' Set.univ from ⟨hi, trivial⟩), fpi,
      Set.indicator_of_mem (show (((E00 K X hK hX).A i ω).1, ω) ∈
        Set.Ioc (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set (Ω0 Ωp)) from ⟨⟨h0, h1⟩, trivial⟩)] at hz
    have h2 : π ((E00 K X hK hX).A i ω).1 ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
    have h3 : π ((E00 K X hK hX).A i ω).1 ω = 0 := by
      nlinarith [sq_nonneg (π ((E00 K X hK hX).A i ω).1 ω)]
    rw [h3, zero_mul]
  have hint0 : ∫ u in (0 : ℝ)..((1 : ℝ≥0) : ℝ), π u.toNNReal ω = 0 := by
    have hnull : lebPos {v : ℝ≥0 | ¬ fpi π (v, ω) = 0} = 0 := by
      rw [← ae_iff]
      exact (lintegral_eq_zero_iff (hf'.comp (measurable_id.prodMk measurable_const))).1 hωb
    rw [lebPos_apply] at hnull
    have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) ((1 : ℝ≥0) : ℝ) →
        π u.toNNReal ω = (fun _ => (0 : ℝ)) u := by
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro u hu
      simp only [Set.mem_setOf_eq, _root_.not_imp] at hu
      obtain ⟨hu1, hu2⟩ := hu
      rw [NNReal.coe_one, Set.uIoc_of_le zero_le_one] at hu1
      refine ⟨u.toNNReal, ?_, Real.coe_toNNReal _ hu1.1.le⟩
      simp only [Set.mem_setOf_eq, fpi]
      rw [Set.indicator_of_mem (show (u.toNNReal, ω) ∈ Set.Ioc (0 : ℝ≥0) 1 ×ˢ
          (Set.univ : Set (Ω0 Ωp)) from ⟨⟨Real.toNNReal_pos.2 hu1.1,
            Real.toNNReal_le_one.2 hu1.2⟩, trivial⟩)]
      rw [ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hu2))
    rw [intervalIntegral.integral_congr_ae hae]
    simp
  rw [hsum, hint0]
  ring

lemma inMt_one :
    (M0 μp K X).InMt 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 1) := by
  refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, measurable_const, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => stronglyMeasurable_const, Eventually.of_forall fun ω => isCadlag_const' 1,
      fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩
    · have : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then
          (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (1 : ℝ)) u ω * (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ)) u ω
          else 0) = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp
      rw [this]; exact isItoIntegral_zero
    · have : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then
          (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (1 : ℝ)) u ω * (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ)) u ω
          else 0) = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp
      rw [this]; exact isItoIntegral_zero
    · intro s _ _
      refine Eventually.of_forall fun ω => ⟨?_, integrableOn_zero, ?_, ?_⟩
      · exact (hfin00 K X ω (M0 μp K X).T).subset fun q hq => ⟨hq.1, hq.2.2⟩
      · simp only [mul_zero]
        exact integrable_zero _ _ _
      · have : (fun (ω' : Ω0 Ωp) (u : ℝ≥0) (p : ℝ) => if (0 : ℝ≥0) < u then
            Function.leftLim (fun v => (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (1 : ℝ)) v ω') u *
              (fun (_ : ℝ≥0) (_ : Ω0 Ωp) (_ : ℝ) => (0 : ℝ)) u ω' p else 0) =
            fun _ _ _ => (0 : ℝ) := by
          funext ω' u p; simp
        rw [this, compSum_zero, compSum_zero]
        simp
  · simp
  · simp
  · exact Eventually.of_forall fun _ => zero_le_one

lemma mmvQt_le (θ : ℝ) (Z : Ω0 Ωp → ℝ) :
    (M0 μp K X).mmvQt 0 θ Z ≤ ((∫ ω, Z ω ∂(P0 μp) : ℝ) : EReal) := by
  unfold Market.mmvQt
  refine (iInf_le _ (fun _ _ => (0 : ℝ))).trans <| (iInf_le _ (fun _ _ => (0 : ℝ))).trans <|
    (iInf_le _ (fun _ _ _ => (0 : ℝ))).trans <| (iInf_le _ (fun _ _ => (1 : ℝ))).trans <|
    (iInf_le _ (inMt_one K X hK hX hd)).trans (le_of_eq ?_)
  have hQ : (M0 μp K X).Qm (fun _ _ => (1 : ℝ)) = P0 μp := by
    simp only [Market.Qm, ENNReal.ofReal_one]
    exact withDensity_one
  rw [hQ]
  simp

lemma mmvValueQt_le (θ x : ℝ) : (M0 μp K X).mmvValueQt 0 θ x Zf ≤ (x : EReal) := by
  refine iSup_le fun π => iSup_le fun Y => iSup_le fun hA => ?_
  refine (mmvQt_le K X hK hX hd θ (Y (M0 μp K X).T)).trans (le_of_eq ?_)
  have := Y_one_eq K X hK hX hd hA
  rw [show (M0 μp K X).T = 1 from rfl, integral_congr_ae this]
  simp

end MonotoneMVJump.Compare.CE


