-- Prove2me | Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
-- name    : PayPersuade_PPA_BelA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:06:47.152374+00:00
-- url     : https://prove2.me/theorems/b3b724f3-b94c-5e6a-bd18-cf3caff998f3
-- title:
--   Paying and Persuading: basic facts on payoffs, histories and flows
-- statement:
--   Basic proved facts for the formal proof of *Paying and Persuading* (payoffs, histories and flows).
--
--   1. Payoff bounds: $|u(a,\theta)|\le\|u\|$, $|v(a,\theta)|\le\|v\|$, $2\|u\|\le C$, and $C\ge 0$.
--   2. Continuity and measurability of $(\mu,a)\mapsto\mathbb E_\mu u(a,\theta)$ and $(\mu,a)\mapsto\mathbb E_\mu v(a,\theta)$ on $\Delta(\Theta)\times A$, of the static value $\mu\mapsto\max_a\mathbb E_\mu u(a,\theta)$ and of $\theta\mapsto\max_a u(a,\theta)$; existence of a measurable static best response.
--   3. The pullback transfers $t^*$ and $\hat t$ are measurable and take values in $[0,2\|u\|]$.
--   4. Elementary facts about histories (appending a record, the last record, deviation status, the prior after a record) and measurability and bounds of the realized transfer and of the Receiver, Sender and transfer flows along a path.
--
--   These are the elementary lemmas on which the Bellman decompositions and the squeezing argument of Appendix A are built.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S]
namespace BelA
theorem bddAbove_abs_u (E : Env Θ A S) : BddAbove (range fun p : A × Θ => |E.u p.1 p.2|) :=
  (isCompact_range (continuous_abs.comp E.u_continuous)).bddAbove
theorem bddAbove_abs_v (E : Env Θ A S) : BddAbove (range fun p : A × Θ => |E.v p.1 p.2|) :=
  (isCompact_range (continuous_abs.comp E.v_continuous)).bddAbove
theorem integral_prod_dirac (f : Θ × A → ℝ) (hf : Continuous f) (μ : Belief Θ) (a : A) :
    ∫ p, f p ∂((μ.prod (diracProba a) : ProbabilityMeasure (Θ × A)) : Measure (Θ × A)) =
      ∫ θ, f (θ, a) ∂(μ : Measure Θ) := by
  rw [ProbabilityMeasure.toMeasure_prod]
  change ∫ p, f p ∂((μ : Measure Θ).prod (Measure.dirac a)) = _
  rw [Measure.prod_dirac, integral_map (by fun_prop) hf.aestronglyMeasurable]
theorem continuous_integral_param (f : Θ × A → ℝ) (hf : Continuous f) :
    Continuous fun p : Belief Θ × A => ∫ θ, f (θ, p.2) ∂(p.1 : Measure Θ) := by
  have h1 : Continuous fun p : Belief Θ × A =>
      ((p.1.prod (diracProba p.2) : ProbabilityMeasure (Θ × A))) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_fst.prodMk
      (continuous_diracProba.comp continuous_snd))
  have h2 := (ProbabilityMeasure.continuous_integral_continuousMap
    (X := Θ × A) (ContinuousMap.mk f hf)).comp h1
  refine h2.congr fun p => ?_
  simp only [Function.comp_apply, ContinuousMap.coe_mk]
  exact integral_prod_dirac f hf p.1 p.2
theorem abs_integral_le_of_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (B : ℝ) (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  simpa [Real.norm_eq_abs] using this
theorem integrable_of_continuous (μ : Belief Θ) (f : Θ → ℝ) (hf : Continuous f) :
    Integrable f (μ : Measure Θ) := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_abs.comp hf)).bddAbove
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hB (mem_range_self (f := fun x => |f x|) x))
theorem iSup_eq_sSup_image {X : Type*} (g : X → ℝ) : (⨆ x, g x) = sSup (g '' univ) := by
  rw [image_univ]; rfl
end BelA
open BelA
theorem supNorm_nonneg' (f : A → Θ → ℝ) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem abs_u_le (E : Env Θ A S) (a : A) (θ : Θ) : |E.u a θ| ≤ supNorm E.u :=
  le_ciSup (f := fun p : A × Θ => |E.u p.1 p.2|) (bddAbove_abs_u E) (a, θ)
theorem abs_v_le (E : Env Θ A S) (a : A) (θ : Θ) : |E.v a θ| ≤ supNorm E.v :=
  le_ciSup (f := fun p : A × Θ => |E.v p.1 p.2|) (bddAbove_abs_v E) (a, θ)
theorem two_supNorm_le_C (E : Env Θ A S) : 2 * supNorm E.u ≤ E.C := by
  have hδ := E.δ_pos
  have hδ1 := E.δ_lt_one
  have hs : 0 ≤ 2 * supNorm E.u := by have := supNorm_nonneg' E.u; linarith
  have hp : 0 < E.δ * (1 - E.δ) := mul_pos hδ (by linarith)
  have hp1 : E.δ * (1 - E.δ) ≤ 1 := by nlinarith
  calc 2 * supNorm E.u ≤ 2 * supNorm E.u / (E.δ * (1 - E.δ)) := by
        rw [le_div_iff₀ hp]; nlinarith
    _ ≤ E.C := E.C_ge
theorem C_nonneg (E : Env Θ A S) : 0 ≤ E.C := by
  have := two_supNorm_le_C E
  have := supNorm_nonneg' E.u
  linarith
theorem continuous_expU (E : Env Θ A S) : Continuous fun p : Belief Θ × A => E.expU p.1 p.2 :=
  continuous_integral_param (fun q : Θ × A => E.u q.2 q.1)
    (E.u_continuous.comp continuous_swap)
theorem continuous_expV (E : Env Θ A S) : Continuous fun p : Belief Θ × A => E.expV p.1 p.2 :=
  continuous_integral_param (fun q : Θ × A => E.v q.2 q.1)
    (E.v_continuous.comp continuous_swap)
theorem measurable_expU (E : Env Θ A S) : Measurable fun p : Belief Θ × A => E.expU p.1 p.2 :=
  (continuous_expU E).measurable
theorem measurable_expV (E : Env Θ A S) : Measurable fun p : Belief Θ × A => E.expV p.1 p.2 :=
  (continuous_expV E).measurable
theorem abs_expU_le (E : Env Θ A S) (μ : Belief Θ) (a : A) : |E.expU μ a| ≤ supNorm E.u :=
  abs_integral_le_of_bound _ _ _ fun θ => abs_u_le E a θ
theorem abs_expV_le (E : Env Θ A S) (μ : Belief Θ) (a : A) : |E.expV μ a| ≤ supNorm E.v :=
  abs_integral_le_of_bound _ _ _ fun θ => abs_v_le E a θ
theorem BelA.bddAbove_expU (E : Env Θ A S) (μ : Belief Θ) : BddAbove (range fun a => E.expU μ a) :=
  ⟨supNorm E.u, by rintro _ ⟨a, rfl⟩; exact (le_abs_self _).trans (abs_expU_le E μ a)⟩
theorem continuous_staticValue (E : Env Θ A S) : Continuous E.staticValue := by
  have := isCompact_univ.continuous_sSup (f := fun (μ : Belief Θ) (a : A) => E.expU μ a)
    (continuous_expU E)
  refine this.congr fun μ => ?_
  rw [Env.staticValue, iSup_eq_sSup_image]
theorem measurable_staticValue (E : Env Θ A S) : Measurable E.staticValue :=
  (continuous_staticValue E).measurable
theorem expU_le_staticValue (E : Env Θ A S) (μ : Belief Θ) (a : A) :
    E.expU μ a ≤ E.staticValue μ :=
  le_ciSup (bddAbove_expU E μ) a
theorem abs_staticValue_le (E : Env Θ A S) (μ : Belief Θ) : |E.staticValue μ| ≤ supNorm E.u := by
  rw [abs_le]
  constructor
  · have := expU_le_staticValue E μ (Classical.arbitrary A)
    have := neg_abs_le (E.expU μ (Classical.arbitrary A))
    have := abs_expU_le E μ (Classical.arbitrary A)
    linarith
  · exact ciSup_le fun a => (le_abs_self _).trans (abs_expU_le E μ a)
theorem exists_amax (E : Env Θ A S) :
    ∃ am : Belief Θ → A, Measurable am ∧ ∀ μ, E.expU μ (am μ) = E.staticValue μ := by
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc
    (X := Belief Θ) (Y := A) (fun p => ((E.expU p.1 p.2 : ℝ) : EReal))
    (continuous_coe_real_ereal.comp (continuous_expU E)).upperSemicontinuous
  refine ⟨f, hf, fun μ => le_antisymm (expU_le_staticValue E μ _) (ciSup_le fun a => ?_)⟩
  have h1 : ((E.expU μ a : ℝ) : EReal) ≤ ((E.expU μ (f μ) : ℝ) : EReal) := by
    rw [hfmax μ]
    exact le_iSup (fun y => ((E.expU μ y : ℝ) : EReal)) a
  exact EReal.coe_le_coe_iff.mp h1
theorem continuous_supU (E : Env Θ A S) : Continuous (supU E) := by
  have := isCompact_univ.continuous_sSup (f := fun (θ : Θ) (a : A) => E.u a θ)
    (E.u_continuous.comp continuous_swap)
  refine this.congr fun θ => ?_
  rw [supU, iSup_eq_sSup_image]
theorem BelA.bddAbove_u (E : Env Θ A S) (θ : Θ) : BddAbove (range fun a => E.u a θ) :=
  ⟨supNorm E.u, by rintro _ ⟨a, rfl⟩; exact (le_abs_self _).trans (abs_u_le E a θ)⟩
theorem u_le_supU (E : Env Θ A S) (a : A) (θ : Θ) : E.u a θ ≤ supU E θ :=
  le_ciSup (bddAbove_u E θ) a
theorem abs_supU_le (E : Env Θ A S) (θ : Θ) : |supU E θ| ≤ supNorm E.u := by
  rw [abs_le]
  constructor
  · have := u_le_supU E (Classical.arbitrary A) θ
    have := neg_abs_le (E.u (Classical.arbitrary A) θ)
    have := abs_u_le E (Classical.arbitrary A) θ
    linarith
  · exact ciSup_le fun a => (le_abs_self _).trans (abs_u_le E a θ)
theorem staticValue_le_int_supU (E : Env Θ A S) (μ : Belief Θ) :
    E.staticValue μ ≤ ∫ θ, supU E θ ∂(μ : Measure Θ) := by
  refine ciSup_le fun a => ?_
  exact integral_mono (integrable_of_continuous μ _ (E.u_continuous.comp
    (continuous_const.prodMk continuous_id)))
    (integrable_of_continuous μ _ (continuous_supU E)) fun θ => u_le_supU E a θ
theorem BelA.continuous_int_supU (E : Env Θ A S) :
    Continuous fun μ : Belief Θ => ∫ θ, supU E θ ∂(μ : Measure Θ) :=
  ProbabilityMeasure.continuous_integral_continuousMap (ContinuousMap.mk _ (continuous_supU E))
theorem measurable_tStar (E : Env Θ A S) : Measurable (tStar E) := by
  unfold tStar
  exact ((continuous_int_supU E).measurable.comp measurable_fst).sub (measurable_expU E)
theorem tStar_nonneg (E : Env Θ A S) (z : Belief Θ × A) : 0 ≤ tStar E z := by
  unfold tStar
  have := (expU_le_staticValue E z.1 z.2).trans (staticValue_le_int_supU E z.1)
  linarith
theorem BelA.abs_int_supU_le (E : Env Θ A S) (μ : Belief Θ) :
    |∫ θ, supU E θ ∂(μ : Measure Θ)| ≤ supNorm E.u :=
  abs_integral_le_of_bound _ _ _ fun θ => abs_supU_le E θ
theorem tStar_le (E : Env Θ A S) (z : Belief Θ × A) : tStar E z ≤ 2 * supNorm E.u := by
  unfold tStar
  have h1 := abs_int_supU_le E z.1
  have h2 := abs_expU_le E z.1 z.2
  rw [abs_le] at h1 h2
  linarith [h1.2, h2.1]
theorem measurable_tStat (E : Env Θ A S) : Measurable (tStat E) := by
  unfold tStat
  exact ((measurable_staticValue E).comp measurable_fst).sub (measurable_expU E)
theorem tStat_nonneg (E : Env Θ A S) (z : Belief Θ × A) : 0 ≤ tStat E z := by
  unfold tStat
  have := expU_le_staticValue E z.1 z.2
  linarith
theorem tStat_le (E : Env Θ A S) (z : Belief Θ × A) : tStat E z ≤ 2 * supNorm E.u := by
  unfold tStat
  have h1 := abs_staticValue_le E z.1
  have h2 := abs_expU_le E z.1 z.2
  rw [abs_le] at h1 h2
  linarith [h1.2, h2.1]
theorem measurable_diracB : Measurable (diracB (Θ := Θ)) :=
  Measure.measurable_dirac.subtype_mk
theorem expU_diracB (E : Env Θ A S) (θ : Θ) (a : A) : E.expU (diracB θ) a = E.u a θ := by
  simp [Env.expU, diracB]
theorem expV_diracB (E : Env Θ A S) (θ : Θ) (a : A) : E.expV (diracB θ) a = E.v a θ := by
  simp [Env.expV, diracB]
theorem measurable_append (n : ℕ) :
    Measurable fun p : Hist Θ A S n × Rec Θ A S => p.1.append p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold Hist.append
  by_cases hi : (i : ℕ) ≤ n
  · simp only [hi, dite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [hi, dite_false]
    exact measurable_snd
theorem hist_succ (x : Path Θ A S) (n : ℕ) : x.hist (n + 1) = (x.hist n).append (x.rec n) := by
  funext i
  obtain ⟨i, hi⟩ := i
  have hi' : i ≤ n + 1 := Finset.mem_Iic.1 hi
  unfold Hist.append
  by_cases h : i ≤ n
  · simp [h, Path.hist, Preorder.frestrictLe]
  · have : i = n + 1 := by omega
    subst this
    simp [Path.hist, Path.rec, Preorder.frestrictLe]
theorem append_last {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) : (h.append r).last = r := by
  simp [Hist.last, Hist.append]
theorem deviated_append {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) :
    Deviated (h.append r) ↔ Deviated h ∨ r.recAct ≠ r.act := by
  constructor
  · rintro ⟨⟨i, hi⟩, hne⟩
    unfold Hist.append at hne
    by_cases h' : i ≤ n
    · simp only [h', dite_true] at hne
      exact Or.inl ⟨⟨i, Finset.mem_Iic.2 h'⟩, hne⟩
    · simp only [h', dite_false] at hne
      exact Or.inr hne
  · rintro (⟨⟨i, hi⟩, hne⟩ | hne)
    · have h' : i ≤ n := Finset.mem_Iic.1 hi
      refine ⟨⟨i, Finset.mem_Iic.2 (by omega)⟩, ?_⟩
      unfold Hist.append
      simpa [h'] using hne
    · refine ⟨⟨n + 1, Finset.mem_Iic.2 le_rfl⟩, ?_⟩
      unfold Hist.append
      simpa using hne
theorem priorAt_append (E : Env Θ A S) (μ₀ : Belief Θ) {n : ℕ} (h : Hist Θ A S n)
    (r : Rec Θ A S) :
    E.priorAt μ₀ (n + 1) (h.append r) = E.nextPrior (E.bayes r.post r.pubSig) := by
  show E.nextPrior (E.bayes (h.append r).last.post (h.append r).last.pubSig) = _
  rw [append_last]
section FlowsA
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem measurable_experiment (c : Contract E μ₀) (n : ℕ) : Measurable (c.experiment n) := by
  have : c.experiment n = fun h => (Kernel.map (c.stage n) Prod.fst) h := by
    funext h
    rw [Kernel.map_apply _ measurable_fst]
    rfl
  rw [this]
  exact (Kernel.map (c.stage n) Prod.fst).measurable
theorem isProbabilityMeasure_experiment (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) :
    IsProbabilityMeasure (c.experiment n h) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
theorem paidTransfer_nonneg (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S) :
    0 ≤ paidTransfer c n h r := by
  unfold paidTransfer
  split_ifs
  · exact le_rfl
  · exact c.transfer_nonneg _ _
theorem paidTransfer_le (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S) :
    paidTransfer c n h r ≤ E.C := by
  unfold paidTransfer
  split_ifs
  · exact C_nonneg E
  · exact c.transfer_le _ _
theorem measurable_paidTransfer (c : Contract E μ₀) (n : ℕ) :
    Measurable fun p : Hist Θ A S n × Rec Θ A S => paidTransfer c n p.1 p.2 := by
  classical
  unfold paidTransfer
  have hset : MeasurableSet {p : Hist Θ A S n × Rec Θ A S | Deviated p.1 ∨ p.2.recAct ≠ p.2.act} := by
    refine (measurable_fst (measurableSet_deviated n)).union ?_
    have hm : Measurable fun p : Hist Θ A S n × Rec Θ A S => (p.2.recAct, p.2.act) :=
      ((measurable_fst.comp measurable_snd).comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_snd)
    exact (hm measurableSet_diagonal).compl
  refine Measurable.ite hset measurable_const ?_
  exact (c.transfer_measurable n).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_snd).comp measurable_snd)))
theorem BelA.measurable_hist (n : ℕ) : Measurable fun x : Path Θ A S => x.hist n :=
  Preorder.measurable_frestrictLe n
theorem BelA.measurable_rec (n : ℕ) : Measurable fun x : Path Θ A S => x.rec n :=
  measurable_pi_apply _
theorem BelA.measurable_paidTransfer_path (c : Contract E μ₀) (n : ℕ) :
    Measurable fun x : Path Θ A S => paidTransfer c n (x.hist n) (x.rec n) :=
  (measurable_paidTransfer c n).comp ((measurable_hist n).prodMk (measurable_rec n))
theorem BelA.measurable_expU_path (n : ℕ) :
    Measurable fun x : Path Θ A S => E.expU (x.rec n).post (x.rec n).act :=
  (measurable_expU E).comp ((measurable_fst.comp (measurable_rec n)).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_rec n)))
theorem BelA.measurable_expV_path (n : ℕ) :
    Measurable fun x : Path Θ A S => E.expV (x.rec n).post (x.rec n).act :=
  (measurable_expV E).comp ((measurable_fst.comp (measurable_rec n)).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_rec n)))
theorem measurable_receiverFlow (c : Contract E μ₀) (n : ℕ) : Measurable (receiverFlow c n) :=
  (measurable_expU_path n).add (measurable_paidTransfer_path c n)
theorem measurable_senderFlow (c : Contract E μ₀) (n : ℕ) : Measurable (senderFlow c n) :=
  (measurable_expV_path n).sub (measurable_const.mul (measurable_paidTransfer_path c n))
theorem measurable_transferFlow (c : Contract E μ₀) (n : ℕ) : Measurable (transferFlow c n) :=
  measurable_paidTransfer_path c n
end FlowsA
end PPA
end PayPersuade


