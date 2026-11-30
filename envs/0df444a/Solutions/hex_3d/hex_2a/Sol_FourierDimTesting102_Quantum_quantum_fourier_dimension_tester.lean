-- Prove2me | solution 1 for FourierDimTesting102.Quantum.quantum_fourier_dimension_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:47:11.899131+00:00
-- url     : https://prove2.me/submissions/cb9994e8-3d95-42b4-972a-f1541c25c893

import Theorems.hex_1e.hex_ab.Thm_FourierDimTesting102_Quantum_amplified_measurement
import Theorems.hex_10.hex_2f.Thm_FourierDimTesting102_Quantum_amp_average_lower
import Theorems.hex_7e.hex_97.Thm_FourierDimTesting102_Quantum_far_outside_mass

namespace FourierDimTesting102.Quantum
namespace MainGlue

open QAlgorithms

theorem prob_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (z : ι) :
    0 ≤ prob ψ z := by
  unfold prob; positivity

theorem prob_eq_norm {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (z : ι) :
    prob ψ z = ‖ψ z‖ ^ 2 := by
  simp [prob, ket, EuclideanSpace.inner_single_left]

theorem coin_finalState (n L : ℕ) (x : BoolFn n) :
    (coinAlg n L).finalState (xorOracle x) = (coinAlg n L).start := by
  simp [QueryAlg.finalState, QueryAlg.stateAt, coinAlg, act]

theorem coin_sum (n L : ℕ) (x : BoolFn n) (F : (V n × Bool) × Fin (2 * (L + 1)) → ℝ) :
    ∑ z, prob ((coinAlg n L).finalState (xorOracle x)) z * F z =
      (1 / (2 * ((L : ℝ) + 1))) * ∑ t : Fin (2 * (L + 1)), F ((0, false), t) := by
  rw [coin_finalState, Fintype.sum_prod_type, Finset.sum_eq_single ((0 : V n), false)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prob_eq_norm]
    simp only [coinAlg, tensorVec, uniformState, ket, Fintype.card_fin, PiLp.single_apply]
    simp only [if_true, one_mul]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  · intro p _ hp
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [prob_eq_norm]
    simp [coinAlg, tensorVec, ket, hp]
  · simp

theorem iterCount_sum (L : ℕ) (g : ℕ → ℝ) :
    ∑ t : Fin (2 * (L + 1)), g (iterCount L t) =
      ((L : ℝ) + 1) * g 0 + ∑ j ∈ Finset.range (L + 1), g j := by
  simp only [iterCount]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (if i < L + 1 then 0 else i - (L + 1))),
    show 2 * (L + 1) = (L + 1) + (L + 1) by ring, Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]]
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (by omega)]
    congr 1
    omega

theorem finrank_sup_span_of_not_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (s : V n)
    (hs : s ∉ W) :
    Module.finrank (ZMod 2) (W ⊔ Submodule.span (ZMod 2) {s} : Submodule (ZMod 2) (V n)) =
      Module.finrank (ZMod 2) W + 1 := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ W.zero_mem)
  have hdis : Disjoint W (Submodule.span (ZMod 2) {s}) :=
    Submodule.disjoint_span_singleton.mpr fun h => absurd h hs
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) {s})
  rw [hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hs0] at h
  exact h

theorem sup_span_of_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (s : V n) (hs : s ∈ W) :
    (W ⊔ Submodule.span (ZMod 2) {s} : Submodule (ZMod 2) (V n)) = W :=
  sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem s W).mpr hs)

/-! ### Query counts -/

theorem maxQueries_le_worstCase {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (t : AdaptiveQueryAlg ι α) (x : ι → Bool) : t.maxQueries x ≤ worstCaseQueries t := by
  induction t with
  | halt a => simp [AdaptiveQueryAlg.maxQueries, worstCaseQueries]
  | round T w A next ih =>
    simp only [AdaptiveQueryAlg.maxQueries, worstCaseQueries]
    refine Nat.add_le_add_left ?_ T
    refine Finset.sup_le fun z _ => ?_
    exact (ih z).trans (Finset.le_sup (f := fun z => worstCaseQueries (next z))
      (Finset.mem_univ z))

theorem worstCase_loop (n k L : ℕ) :
    ∀ (r : ℕ) (W : Submodule (ZMod 2) (V n)),
      worstCaseQueries (testerLoop n k L r W) ≤ r * (2 * L + 1) := by
  intro r
  induction r with
  | zero => intro W; simp [testerLoop, worstCaseQueries]
  | succ r ih =>
    intro W
    simp only [testerLoop, worstCaseQueries, zero_add]
    refine Finset.sup_le fun c _ => ?_
    have hic : iterCount L c.2 ≤ L := by unfold iterCount; split_ifs <;> omega
    have : (Finset.univ.sup fun z : (V n × Bool) × Fin 1 => worstCaseQueries
        (if k < Module.finrank (ZMod 2)
            (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n))
          then AdaptiveQueryAlg.halt false
          else testerLoop n k L r (W ⊔ Submodule.span (ZMod 2) {z.1.1}))) ≤ r * (2 * L + 1) := by
      refine Finset.sup_le fun z _ => ?_
      split_ifs
      · simp [worstCaseQueries]
      · exact ih _
    calc 2 * iterCount L c.2 + 1 + _ ≤ (2 * L + 1) + r * (2 * L + 1) := by
          exact Nat.add_le_add (by omega) this
      _ = (r + 1) * (2 * L + 1) := by ring

/-! ### Completeness -/

theorem complete_loop (n k L : ℕ) (f : BoolFn n) (hdim : fourierDim f ≤ k) :
    ∀ (r : ℕ) (W : Submodule (ZMod 2) (V n)), W ≤ fourierSpan f →
      (testerLoop n k L r W).outProb f true = 1 := by
  intro r
  induction r with
  | zero => intro W _; simp [testerLoop, AdaptiveQueryAlg.outProb]
  | succ r ih =>
    intro W hW
    simp only [testerLoop, AdaptiveQueryAlg.outProb]
    have hinner : ∀ c : (V n × Bool) × Fin (2 * (L + 1)),
        (∑ z, prob ((amplifiedAlg W (iterCount L c.2)).finalState (xorOracle f)) z *
          (if k < Module.finrank (ZMod 2)
              (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n))
            then AdaptiveQueryAlg.halt false
            else testerLoop n k L r (W ⊔ Submodule.span (ZMod 2) {z.1.1})).outProb f true) = 1 := by
      intro c
      obtain ⟨hsum, hsupp, -, -⟩ := amplified_measurement f W (iterCount L c.2)
      rw [← hsum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases (prob_nonneg' ((amplifiedAlg W (iterCount L c.2)).finalState (xorOracle f)) z).lt_or_eq
        with hp | hp
      · have hz : z.1.1 ∈ fourierSpan f :=
          Submodule.subset_span (show z.1.1 ∈ fourierSupport f from hsupp z hp)
        have hW' : (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n)) ≤
            fourierSpan f :=
          sup_le hW ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
        have hk : ¬ k < Module.finrank (ZMod 2)
            (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n)) := by
          have := Submodule.finrank_mono hW'
          unfold fourierDim at hdim
          omega
        rw [if_neg hk, ih _ hW', mul_one]
      · rw [← hp]; simp
    rw [Finset.sum_congr rfl fun c _ => by rw [hinner c], coin_sum]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-! ### Soundness -/

theorem round_value_lower {n k L r : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n))
    (hW : Module.finrank (ZMod 2) W ≤ k) (D B : ℝ)
    (hD : D = 2 ^ (k + 1 - Module.finrank (ZMod 2) W)) (hB : B = (15 / 16 : ℝ) ^ r)
    (ih : ∀ W' : Submodule (ZMod 2) (V n), Module.finrank (ZMod 2) W' ≤ k →
      1 - 2 ^ (k + 1 - Module.finrank (ZMod 2) W') * (15 / 16 : ℝ) ^ r ≤
        (testerLoop n k L r W').outProb f false)
    (z : (V n × Bool) × Fin 1) :
    open Classical in
    1 - D * B + (if z.1.1 ∉ W then D / 2 * B else 0) ≤
      (if k < Module.finrank (ZMod 2)
          (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n))
        then AdaptiveQueryAlg.halt false
        else testerLoop n k L r (W ⊔ Submodule.span (ZMod 2) {z.1.1})).outProb f false := by
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  by_cases hz : z.1.1 ∈ W
  · rw [sup_span_of_mem W _ hz, if_neg (by simpa using hz), if_neg (by omega), add_zero]
    have := ih W hW
    rw [hD, hB]; exact this
  · rw [if_pos hz]
    have hr := finrank_sup_span_of_not_mem W _ hz
    have hD2 : D / 2 = 2 ^ (k + 1 - Module.finrank (ZMod 2)
        (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n))) := by
      rw [hr, hD, show k + 1 - Module.finrank (ZMod 2) W =
        (k + 1 - (Module.finrank (ZMod 2) W + 1)) + 1 by omega, pow_succ]
      ring
    split_ifs with hk
    · simp only [AdaptiveQueryAlg.outProb, if_true]
      nlinarith
    · have := ih (W ⊔ Submodule.span (ZMod 2) {z.1.1}) (by omega)
      rw [← hD2, ← hB] at this
      linarith

theorem sound_loop (n k L : ℕ) (f : BoolFn n) (ε : ℝ) (hε : 0 < ε)
    (hL : 2 / Real.sqrt ε ≤ L) (hfar : ε ≤ distToSet f (Dk n k)) :
    ∀ (r : ℕ) (W : Submodule (ZMod 2) (V n)), Module.finrank (ZMod 2) W ≤ k →
      1 - 2 ^ (k + 1 - Module.finrank (ZMod 2) W) * (15 / 16 : ℝ) ^ r ≤
        (testerLoop n k L r W).outProb f false := by
  classical
  intro r
  induction r with
  | zero =>
    intro W _
    simp only [testerLoop, AdaptiveQueryAlg.outProb, pow_zero, mul_one]
    have : (1 : ℝ) ≤ 2 ^ (k + 1 - Module.finrank (ZMod 2) W) := one_le_pow₀ (by norm_num)
    simp; linarith
  | succ r ih =>
    intro W hW
    set D : ℝ := 2 ^ (k + 1 - Module.finrank (ZMod 2) W) with hD
    set B : ℝ := (15 / 16 : ℝ) ^ r with hB
    have hB0 : 0 ≤ B := by positivity
    have hD0 : 0 ≤ D := by positivity
    simp only [testerLoop, AdaptiveQueryAlg.outProb]
    -- per-iteration-count success probability
    set p : ℝ := wtOut f W with hp
    set θ : ℝ := Real.arcsin (Real.sqrt p) with hθ
    have hp2 : 2 * ε ≤ p := far_outside_mass f hfar W hW
    have hp1 : p ≤ 1 := (amplified_measurement f W 0).2.2.1
    have hq : ∀ j : ℕ, (∑ z ∈ Finset.univ.filter (fun z : Reg n => z.1.1 ∉ W),
        prob ((amplifiedAlg W j).finalState (xorOracle f)) z) =
        Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := fun j => (amplified_measurement f W j).2.2.2
    -- inner lower bound for each coin outcome
    have hinner : ∀ c : (V n × Bool) × Fin (2 * (L + 1)),
        1 - D * B + D / 2 * B * Real.sin ((2 * ((iterCount L c.2 : ℕ) : ℝ) + 1) * θ) ^ 2 ≤
        ∑ z, prob ((amplifiedAlg W (iterCount L c.2)).finalState (xorOracle f)) z *
          (if k < Module.finrank (ZMod 2)
              (W ⊔ Submodule.span (ZMod 2) {z.1.1} : Submodule (ZMod 2) (V n))
            then AdaptiveQueryAlg.halt false
            else testerLoop n k L r (W ⊔ Submodule.span (ZMod 2) {z.1.1})).outProb f false := by
      intro c
      set ψ := (amplifiedAlg W (iterCount L c.2)).finalState (xorOracle f)
      have hsum : ∑ z, prob ψ z = 1 := (amplified_measurement f W (iterCount L c.2)).1
      calc 1 - D * B + D / 2 * B * Real.sin ((2 * ((iterCount L c.2 : ℕ) : ℝ) + 1) * θ) ^ 2
          = ∑ z, prob ψ z * (1 - D * B + (if z.1.1 ∉ W then D / 2 * B else 0)) := by
            rw [← hq (iterCount L c.2)]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
              mul_ite, mul_zero]
            rw [← Finset.sum_filter, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun z _ => ?_
            exact mul_le_mul_of_nonneg_left
              (round_value_lower f W hW D B hD hB ih z) (prob_nonneg' ψ z)
    calc 1 - 2 ^ (k + 1 - Module.finrank (ZMod 2) W) * (15 / 16 : ℝ) ^ (r + 1)
        ≤ 1 - D * B + D / 2 * B * (p / 2 + (1 / (2 * ((L : ℝ) + 1))) *
            ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) := by
          have hav := amp_average_lower p ε L hε hp2 hp1 hL
          rw [← hθ] at hav
          have : D * B / 16 ≤ D / 2 * B * (p / 2 + (1 / (2 * ((L : ℝ) + 1))) *
            ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) := by
            have hDB : 0 ≤ D * B := mul_nonneg hD0 hB0
            nlinarith
          rw [pow_succ, ← hD, ← hB]
          linarith
      _ = (1 / (2 * ((L : ℝ) + 1))) * ∑ t : Fin (2 * (L + 1)),
            (1 - D * B + D / 2 * B * Real.sin ((2 * ((iterCount L t : ℕ) : ℝ) + 1) * θ) ^ 2) := by
          rw [iterCount_sum L (fun j => 1 - D * B + D / 2 * B *
            Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2)]
          have hs0 : Real.sin ((2 * ((0 : ℕ) : ℝ) + 1) * θ) ^ 2 = p := by
            rw [hθ]; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
            rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp1)]
            exact Real.sq_sqrt (by linarith)
          rw [hs0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
          generalize (∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) = S
          push_cast
          field_simp
          ring
      _ ≤ _ := by
          rw [← coin_sum n L f (fun c => 1 - D * B + D / 2 * B *
            Real.sin ((2 * ((iterCount L c.2 : ℕ) : ℝ) + 1) * θ) ^ 2)]
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_left (hinner c) (prob_nonneg' _ c)

/-! ### Distance to `D_k` is at most `1/2` -/

theorem distToSet_Dk_le_half {n k : ℕ} (f : BoolFn n) : distToSet f (Dk n k) ≤ 1 / 2 := by
  have hbdd : BddBelow (boolDist f '' Dk n k) := ⟨0, by
    rintro _ ⟨g, -, rfl⟩; unfold boolDist; positivity⟩
  have h0 : distToSet f (Dk n k) ≤ boolDist f (fun _ => false) :=
    csInf_le hbdd ⟨_, const_mem_Dk n k false, rfl⟩
  have h1 : distToSet f (Dk n k) ≤ boolDist f (fun _ => true) :=
    csInf_le hbdd ⟨_, const_mem_Dk n k true, rfl⟩
  have hsum : boolDist f (fun _ => false) + boolDist f (fun _ => true) = 1 := by
    unfold boolDist
    rw [← add_div]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V n)))
      (fun x => f x ≠ false)
    have hcard : (Finset.univ : Finset (V n)).card = 2 ^ n := by
      simp [Finset.card_univ, Fintype.card_fun, ZMod.card]
    have e : (Finset.univ.filter fun x => ¬ f x ≠ false) =
        (Finset.univ.filter fun x => f x ≠ true) := by
      ext x; cases f x <;> simp
    rw [e, hcard] at hc
    rw [div_eq_one_iff_eq (by positivity)]
    exact_mod_cast hc
  linarith

end MainGlue
end FourierDimTesting102.Quantum

open FourierDimTesting102.Quantum FourierDimTesting102.Quantum.MainGlue QAlgorithms in
theorem solution (n k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (worstCaseQueries (tester n k ε) : ℝ) ≤ 448 * ((k : ℝ) + 1) / Real.sqrt ε ∧
    (1 ≤ k → (worstCaseQueries (tester n k ε) : ℝ) ≤ 896 * (k : ℝ) / Real.sqrt ε) ∧
    ∀ f : BoolFn n,
      (tester n k ε).maxQueries f ≤ worstCaseQueries (tester n k ε) ∧
      (fourierDim f ≤ k → (tester n k ε).outProb f true = 1) ∧
      (ε ≤ distToSet f (Dk n k) → 2 / 3 ≤ (tester n k ε).outProb f false) := by
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hbound : (worstCaseQueries (tester n k ε) : ℝ) ≤ 448 * ((k : ℝ) + 1) / Real.sqrt ε := by
    unfold tester
    split_ifs with h
    · simp only [worstCaseQueries, Nat.cast_zero]; positivity
    · have hw := worstCase_loop n k (ampCap ε) (roundCount k) ⊥
      have hw' : (worstCaseQueries (testerLoop n k (ampCap ε) (roundCount k) ⊥) : ℝ) ≤
          (64 * ((k : ℝ) + 1)) * (2 * (ampCap ε : ℝ) + 1) := by
        have := (Nat.cast_le (α := ℝ)).mpr hw
        simp only [roundCount] at this ⊢
        push_cast at this
        linarith
      have hL : (ampCap ε : ℝ) < 2 / Real.sqrt ε + 1 := by
        unfold ampCap
        exact Nat.ceil_lt_add_one (by positivity)
      have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      rw [le_div_iff₀ hsq]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (2 / Real.sqrt ε) * Real.sqrt ε = 2 := div_mul_cancel₀ 2 hsq.ne'
      calc (worstCaseQueries (testerLoop n k (ampCap ε) (roundCount k) ⊥) : ℝ) * Real.sqrt ε
          ≤ (64 * ((k : ℝ) + 1)) * (2 * (ampCap ε : ℝ) + 1) * Real.sqrt ε :=
            mul_le_mul_of_nonneg_right hw' hsq.le
        _ ≤ (64 * ((k : ℝ) + 1)) * (2 * (2 / Real.sqrt ε + 1) + 1) * Real.sqrt ε := by
            gcongr
        _ = (64 * ((k : ℝ) + 1)) * (4 + 3 * Real.sqrt ε) := by
            rw [mul_assoc, show (2 * (2 / Real.sqrt ε + 1) + 1) * Real.sqrt ε =
              2 * ((2 / Real.sqrt ε) * Real.sqrt ε) + 3 * Real.sqrt ε by ring, h2]
            ring
        _ ≤ 448 * ((k : ℝ) + 1) := by nlinarith
  refine ⟨hbound, fun hk => ?_, fun f => ⟨maxQueries_le_worstCase _ _, fun hdim => ?_,
    fun hfar => ?_⟩⟩
  · refine hbound.trans ?_
    rw [div_le_div_iff_of_pos_right hsq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · unfold tester
    split_ifs with h
    · simp [AdaptiveQueryAlg.outProb]
    · exact complete_loop n k _ f hdim _ ⊥ bot_le
  · unfold tester
    split_ifs with h
    · have := distToSet_Dk_le_half (k := k) f
      linarith
    · have hL : 2 / Real.sqrt ε ≤ (ampCap ε : ℝ) := Nat.le_ceil _
      have hs := sound_loop n k (ampCap ε) f ε hε hL hfar (roundCount k) ⊥ (by simp)
      simp only [finrank_bot, Nat.sub_zero, roundCount] at hs ⊢
      have hx : (2 : ℝ) ^ (k + 1) * (15 / 16 : ℝ) ^ (64 * (k + 1)) =
          (2 * (15 / 16 : ℝ) ^ 64) ^ (k + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm 64 (k + 1)]
      have h0 : (0 : ℝ) ≤ 2 * (15 / 16 : ℝ) ^ 64 := by positivity
      have h1 : 2 * (15 / 16 : ℝ) ^ 64 ≤ 1 / 3 := by norm_num
      have h2 : (2 * (15 / 16 : ℝ) ^ 64) ^ (k + 1) ≤ 2 * (15 / 16 : ℝ) ^ 64 :=
        pow_le_of_le_one h0 (by linarith) (by omega)
      linarith
