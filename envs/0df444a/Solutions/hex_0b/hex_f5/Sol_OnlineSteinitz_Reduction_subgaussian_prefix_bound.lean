-- Prove2me | solution 1 for OnlineSteinitz.Reduction.subgaussian_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:18.813502+00:00
-- url     : https://prove2.me/submissions/e4b8822d-db3e-4550-a490-fa7875280cc1

import Theorems.hex_59.hex_a9.Thm_OnlineSteinitz_Reduction_boundary_path_identity
import Theorems.hex_79.hex_ec.Thm_OnlineSteinitz_Reduction_quota_repair
import Theorems.hex_cc.hex_fd.Thm_OnlineSteinitz_Reduction_conditional_composition
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_c2.hex_31.Thm_OnlineSteinitz_Reduction_tree_facts

open MeasureTheory
open scoped BigOperators
open OnlineSteinitz.Reduction

namespace OnlineSteinitz.Reduction.AsmAux

theorem exists_ofFn_eq {α : Type*} (l : List α) (n : ℕ) (h : l.length = n) :
    ∃ y : Fin n → α, List.ofFn y = l := by
  subst h; exact ⟨l.get, List.ofFn_get l⟩

theorem hist_repr {d m : ℕ} (hist : List (Visit (Vec d))) (v : List (Vec d))
    (hv : ∀ y ∈ v, ‖y‖ ≤ 1) (hlen : hist.length = m)
    (hrep : hist = repair m (proposedHistory hist))
    (hsub : (hist.map Visit.vector).Sublist v) :
    ∃ x : Fin m → Vec d, ∃ ε : Fin m → Bool, (∀ i, ‖x i‖ ≤ 1) ∧
      hist = repair m (List.ofFn (fun i => (x i, ε i))) := by
  obtain ⟨y, hy⟩ := exists_ofFn_eq (proposedHistory hist) m (by simp [proposedHistory, hlen])
  refine ⟨fun i => (y i).1, fun i => (y i).2, ?_, ?_⟩
  · intro i
    have hmem : y i ∈ List.ofFn y := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [hy] at hmem
    simp only [proposedHistory, List.mem_map] at hmem
    obtain ⟨a, ha, hya⟩ := hmem
    show ‖(y i).1‖ ≤ 1
    rw [← hya]
    exact hv _ (hsub.subset (List.mem_map_of_mem ha))
  · conv_lhs => rw [hrep]
    congr 1
    rw [← hy]

end OnlineSteinitz.Reduction.AsmAux

open OnlineSteinitz.Reduction.AsmAux

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (T d : ℕ), 0 < T → 0 < d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Node T → Measure Ω)
        [∀ u, IsProbabilityMeasure (μ u)]
        (r : Node T → Signer (Vec (d + 1)) Ω),
      (∀ u ∈ internalNodes T, MeasurableSigner (r u)) → ∀ sigma : ℝ, 1 ≤ sigma →
      (∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) sigma) →
      ∀ v : Fin T → Vec d, (∀ i, ‖v i‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ENNReal.ofReal (1 - δ) ≤
          (tapeLaw μ) {ω | maxResidual (euclideanRun r v ω) ≤
            C * sigma * (Real.log T + Real.sqrt (Real.log T * (d + Real.log (1 / δ))))} := by
  obtain ⟨C0, hC0, hL24⟩ := conditional_composition
  refine ⟨8 * C0 + 3, by positivity, ?_⟩
  intro T d hT hd Ω _ μ _ r hr sigma hsig hscale v hv δ hδ0 hδ1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set s : ℝ := Real.log (2 * (T + 1) / δ) with hs
  have hspos : 0 < s := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    linarith
  -- pathwise decomposition of each residual
  have hpath : ∀ (η : Node T → Ω) (k : ℕ), k ≤ T →
      ‖residual T (output (euclideanRun r v η)) k‖ ≤
        ‖centeredPath (euclideanRun r v η) k‖ + countPath (euclideanRun r v η) k +
          (height T : ℝ) := by
    intro η k hk
    set R := euclideanRun r v η with hR
    have hRdef : R = execute (fun u => augmentedRule (r u)) η (List.ofFn v) := rfl
    have hcomp := (router_completion hT (fun u => augmentedRule (r u)) η v).2
    have hsum : residual T (output R) k = centeredPath R k +
        ∑ u ∈ boundaryPath T k, alpha u k • remainder u.2.val (R.localHistory u) := by
      rw [boundary_path_identity T hT (output R) k hk]
      unfold centeredPath
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have huI : u ∈ internalNodes T := (Finset.mem_filter.mp hu).1
      rw [hRdef, (hcomp u huI).2.2]
      unfold remainder
      rw [smul_comm (1 / 2 : ℝ) (alpha u k), ← smul_add, add_sub_cancel]
    have hrem : ∀ u ∈ boundaryPath T k, ‖alpha u k • remainder u.2.val (R.localHistory u)‖ ≤
        alpha u k * |signedCount (proposedHistory (R.localHistory u))| + 1 := by
      intro u hu
      have huI : u ∈ internalNodes T := (Finset.mem_filter.mp hu).1
      obtain ⟨hα0, hα1⟩ := (tree_facts T).2.2 k u hu
      have hm2 := ((tree_facts T).1 u huI).1
      obtain ⟨-, hrep, hsubl⟩ :=
        router_history_facts (fun u => augmentedRule (r u)) η (List.ofFn v) u huI
      have hlen := (hcomp u huI).1
      obtain ⟨x, ε, hx, hhx⟩ := hist_repr _ (List.ofFn v)
        (by intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨j, rfl⟩ := hy; exact hv j)
        hlen hrep hsubl
      obtain ⟨-, hb⟩ := quota_repair.1 d u.2.val hd hm2 x ε hx
      rw [hRdef, hhx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
      have hb' : ‖remainder u.2.val (repair u.2.val (List.ofFn fun i => (x i, ε i)))‖ ≤
          |signedCount (proposedHistory (repair u.2.val (List.ofFn fun i => (x i, ε i))))| + 1 := hb
      nlinarith [norm_nonneg (remainder u.2.val (repair u.2.val (List.ofFn fun i => (x i, ε i)))),
        abs_nonneg (signedCount (proposedHistory (repair u.2.val (List.ofFn fun i => (x i, ε i)))))]
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ u ∈ boundaryPath T k, alpha u k • remainder u.2.val (R.localHistory u)‖ ≤
        countPath R k + ((boundaryPath T k).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hrem).trans ?_
      rw [Finset.sum_add_distrib]
      unfold countPath
      simp
    have h2 : ((boundaryPath T k).card : ℝ) ≤ height T := by
      exact_mod_cast (tree_facts T).2.1 k
    linarith
  -- arithmetic
  have harith : C0 * sigma * Real.sqrt ((height T : ℝ) * (d + s)) +
      C0 * sigma * Real.sqrt ((height T : ℝ) * (height T + s)) + (height T : ℝ) ≤
      (8 * C0 + 3) * sigma * (Real.log T + Real.sqrt (Real.log T * (d + Real.log (1 / δ)))) := by
    rcases Nat.lt_or_ge T 2 with hT2 | hT2
    · have hT1 : T = 1 := by omega
      subst hT1
      simp [height, Nat.clog_one_right]
    · set L := Real.log T with hLdef
      set ℓ := Real.log (1 / δ) with hℓdef
      have hTr2 : (2 : ℝ) ≤ T := by exact_mod_cast hT2
      have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hTr2
      have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
        have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
      have hLpos : 0 < L := by linarith
      have hℓpos : 0 < ℓ := by
        apply Real.log_pos; rw [lt_div_iff₀ hδ0]; linarith
      have hh : (height T : ℝ) ≤ 3 * L := by
        have hpow := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < T by omega)
        have hpowr : (2 : ℝ) ^ (height T).pred < T := by
          unfold height; exact_mod_cast hpow
        have hlogp : ((height T).pred : ℝ) * Real.log 2 < L := by
          rw [← Real.log_pow]
          exact Real.log_lt_log (by positivity) hpowr
        have hpred : (height T : ℝ) ≤ ((height T).pred : ℝ) + 1 := by
          have : height T ≤ (height T).pred + 1 := by
            generalize height T = n; cases n <;> simp
          exact_mod_cast this
        have hh0 : (0 : ℝ) ≤ height T := by positivity
        nlinarith
      have hsle : s ≤ 3 * L + ℓ := by
        have h1 : s = Real.log (2 * (T + 1)) + ℓ := by
          rw [hs, hℓdef, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
        have h2 : Real.log (2 * (T + 1)) ≤ 3 * L := by
          rw [hLdef, show (3 : ℝ) * Real.log T = Real.log ((T : ℝ) ^ 3) by
            rw [Real.log_pow]; norm_num]
          apply Real.log_le_log (by positivity)
          have h4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
          have h5 : (T : ℝ) * 4 ≤ (T : ℝ) * (T : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          nlinarith
        linarith
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      set Q := Real.sqrt (L * (d + ℓ)) with hQ
      have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
      have hQ2 : Q ^ 2 = L * (d + ℓ) := Real.sq_sqrt (by positivity)
      have hh0 : (0 : ℝ) ≤ height T := by positivity
      have hA : Real.sqrt ((height T : ℝ) * (d + s)) ≤ 3 * L + 2 * Q := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : (height T : ℝ) * (d + s) ≤ 3 * L * (d + 3 * L + ℓ) :=
          mul_le_mul hh (by linarith) (by linarith) (by positivity)
        nlinarith
      have hB : Real.sqrt ((height T : ℝ) * (height T + s)) ≤ 5 * L + 2 * Q := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : (height T : ℝ) * (height T + s) ≤ 3 * L * (3 * L + 3 * L + ℓ) :=
          mul_le_mul hh (by linarith) (by linarith) (by positivity)
        have hLℓ : L * ℓ ≤ Q ^ 2 := by rw [hQ2]; nlinarith
        nlinarith
      have hCs : 0 ≤ C0 * sigma := by positivity
      have e1 := mul_le_mul_of_nonneg_left hA hCs
      have e2 := mul_le_mul_of_nonneg_left hB hCs
      nlinarith [mul_nonneg hC0.le hQ0, mul_nonneg (sub_nonneg.mpr hsig) hLpos.le,
        mul_nonneg (sub_nonneg.mpr hsig) hQ0, mul_nonneg hCs hQ0]
  -- probability
  have : IsProbabilityMeasure (tapeLaw μ) := by unfold tapeLaw; infer_instance
  set A : ℕ → Set (Node T → Ω) := fun k => {ω | ‖centeredPath (euclideanRun r v ω) k‖ >
    C0 * sigma * Real.sqrt ((height T : ℝ) * (d + s))} with hA
  set B : ℕ → Set (Node T → Ω) := fun k => {ω | countPath (euclideanRun r v ω) k >
    C0 * sigma * Real.sqrt ((height T : ℝ) * (height T + s))} with hB
  have hAB : ∀ k, k ≤ T → tapeLaw μ (A k) ≤ ENNReal.ofReal (Real.exp (-s)) ∧
      tapeLaw μ (B k) ≤ ENNReal.ofReal (Real.exp (-s)) :=
    fun k hk => hL24 T d hT hd Ω μ r hr sigma hsig hscale v hv k hk s hspos
  set target := {ω | maxResidual (euclideanRun r v ω) ≤
    (8 * C0 + 3) * sigma * (Real.log T + Real.sqrt (Real.log T * (d + Real.log (1 / δ))))}
    with htarget
  have hsub : targetᶜ ⊆ ⋃ k ∈ Finset.range (T + 1), (A k ∪ B k) := by
    intro ω hω
    by_contra hc
    apply hω
    simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hc
    show maxResidual (euclideanRun r v ω) ≤ _
    unfold maxResidual
    apply Finset.sup'_le
    intro k hk
    have hkT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨hAk, hBk⟩ := hc k hk
    simp only [hA, hB, Set.mem_ofPred_eq, gt_iff_lt, not_lt] at hAk hBk
    linarith [hpath ω k hkT]
  have hexp : Real.exp (-s) = δ / (2 * (T + 1)) := by
    rw [Real.exp_neg, hs, Real.exp_log (by positivity), inv_div]
  have hfail : tapeLaw μ targetᶜ ≤ ENNReal.ofReal δ := by
    calc tapeLaw μ targetᶜ ≤ tapeLaw μ (⋃ k ∈ Finset.range (T + 1), (A k ∪ B k)) :=
          measure_mono hsub
      _ ≤ ∑ k ∈ Finset.range (T + 1), tapeLaw μ (A k ∪ B k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (T + 1), ENNReal.ofReal (2 * Real.exp (-s)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine (measure_union_le _ _).trans ?_
          rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (hAB k hkT).1 (hAB k hkT).2
      _ = ENNReal.ofReal (∑ k ∈ Finset.range (T + 1), 2 * Real.exp (-s)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ = ENNReal.ofReal δ := by
          congr 1
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hexp]
          push_cast
          field_simp
  have h1 : (1 : ENNReal) ≤ tapeLaw μ target + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = tapeLaw μ Set.univ := measure_univ.symm
      _ = tapeLaw μ (target ∪ targetᶜ) := by rw [Set.union_compl_self]
      _ ≤ tapeLaw μ target + tapeLaw μ targetᶜ := measure_union_le _ _
      _ ≤ tapeLaw μ target + ENNReal.ofReal δ := by gcongr
  rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr h1
