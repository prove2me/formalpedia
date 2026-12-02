-- Prove2me | solution 1 for IntegerSumAmplification.Main.theorem_1_1
-- status  : ACCEPTED   (disprove)
-- author  : @Mr Robbins
-- created : 2026-12-02T15:14:26.85747+00:00
-- url     : https://prove2.me/submissions/a45cfd4a-54a3-46fe-bf47-296f666d6c6c

import Definitions.hex_4b.hex_a2.Def_IntegerSumAmplification_Main_CircuitPrediction
open MeasureTheory
namespace IntegerSumAmplification.Main

set_option maxHeartbeats 800000

/-- Helper: number of gates equals queries + booleanGates. -/
theorem gates_eq_queries_add_booleanGates {oa ob n w : ℕ}
    (C : LowDepthPRF.Circuit oa ob n w) :
    C.size = C.queries + booleanGates C := by
  unfold LowDepthPRF.Circuit.size LowDepthPRF.Circuit.queries booleanGates
  rw [List.length_eq_countP_add_countP (fun g => LowDepthPRF.Instr.isOracle g)]
  congr 1
  apply List.countP_congr
  intro g _
  unfold LowDepthPRF.Instr.isOracle
  cases g <;> simp

theorem emptyCircuit_wireCount {oa ob n m : ℕ} (C : LowDepthPRF.Circuit oa ob n m)
    (hgates : C.gates = []) : LowDepthPRF.Circuit.wireCount n C.gates = n := by
  rw [hgates]
  rfl

theorem emptyCircuit_out_eq_zero {oa ob m : ℕ} (C : LowDepthPRF.Circuit oa ob 1 m)
    (hC : C.WF) (hgates : C.gates = []) (j : Fin m) : C.out j = 0 := by
  have hout : C.out j < LowDepthPRF.Circuit.wireCount 1 C.gates := hC.2 j
  have hwc : LowDepthPRF.Circuit.wireCount 1 C.gates = 1 := emptyCircuit_wireCount C hgates
  rw [hwc] at hout
  omega

/-- A well-formed empty-gate circuit with one input wire and one output wire
selects wire 0, so evaluation returns the unique input bit for every oracle. -/
theorem emptyCircuit_eval_eq_input
    {oa ob : ℕ} (C : LowDepthPRF.Circuit oa ob 1 1) (hC : C.WF) (hgates : C.gates = [])
    (O : (Fin oa → Bool) → (Fin ob → Bool)) (x : Fin 1 → Bool) :
    C.eval O x = x := by
  have hout0 : C.out 0 = 0 := emptyCircuit_out_eq_zero C hC hgates 0
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  unfold LowDepthPRF.Circuit.eval LowDepthPRF.Circuit.wires
  rw [hgates]
  simp only [List.foldl_nil, List.getD_eq_getElem?_getD]
  have hout0' : C.out 0 = 0 := hout0
  rw [hout0']
  rfl

theorem emptyCircuit_size {oa ob n m : ℕ} (C : LowDepthPRF.Circuit oa ob n m)
    (hgates : C.gates = []) : C.size = 0 := by
  unfold LowDepthPRF.Circuit.size
  rw [hgates]
  rfl

/-- A one-gate constant-true circuit on `N` input wires: the gate creates wire `N`,
all outputs select that wire. -/
def trueCircuit (N w : ℕ) : LowDepthPRF.Circuit 0 0 N w where
  gates := [LowDepthPRF.Instr.const true]
  out := fun _ => N

theorem trueCircuit_wireCount (N w : ℕ) :
    LowDepthPRF.Circuit.wireCount N (trueCircuit N w).gates = N + 1 := by
  unfold trueCircuit LowDepthPRF.Circuit.wireCount LowDepthPRF.Instr.width
  rfl

theorem trueCircuit_WF (N w : ℕ) : (trueCircuit N w).WF := by
  refine ⟨?_, ?_⟩
  · show LowDepthPRF.Circuit.GatesWF N [LowDepthPRF.Instr.const true]
    exact ⟨trivial, trivial⟩
  · intro j
    show N < LowDepthPRF.Circuit.wireCount N (trueCircuit N w).gates
    rw [trueCircuit_wireCount]
    exact Nat.lt_succ_self N

theorem trueCircuit_size (N w : ℕ) : (trueCircuit N w).size = 1 := rfl

theorem trueCircuit_eval (N w : ℕ) (O : (Fin 0 → Bool) → (Fin 0 → Bool)) (x : Fin N → Bool) :
    ∀ j, (trueCircuit N w).eval O x j = true := by
  intro j
  have hwires : (trueCircuit N w).wires O x = List.ofFn x ++ [true] := by
    unfold LowDepthPRF.Circuit.wires trueCircuit
    simp [LowDepthPRF.Instr.step]
  unfold LowDepthPRF.Circuit.eval
  rw [hwires]
  have hlen : (List.ofFn x).length = N := by simp
  have hnj : (trueCircuit N w).out j = N := rfl
  rw [hnj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  · rw [hlen]
    simp
  · omega

theorem trueCircuit_evalPlain (N w : ℕ) (x : Fin N → Bool) :
    ∀ j, (trueCircuit N w).evalPlain x j = true := by
  intro j
  exact trueCircuit_eval N w (fun _ i => i.elim0) x j

/-- Finite helper: length-checked evaluation of `trueCircuit`. -/
theorem trueCircuit_eval_any (N w : ℕ) (O : (Fin 0 → Bool) → (Fin 0 → Bool)) (x : Fin N → Bool) :
    ∀ j, (trueCircuit N w).eval O x j = true := trueCircuit_eval N w O x

/-- Number of wires of the list of gates of `trueCircuit` is the input width plus one. -/
theorem trueCircuit_gates_length (N w : ℕ) : (trueCircuit N w).gates.length = 1 := rfl

/-- A well-formed circuit with no ordinary input wires, no gates, and positive output width cannot exist. -/
theorem no_emptyCircuit_zeroInputs {oa ob m : ℕ} (C : LowDepthPRF.Circuit oa ob 0 m)
    (hC : C.WF) (hgates : C.gates = []) (hm : 0 < m) : False := by
  have hwc : LowDepthPRF.Circuit.wireCount 0 C.gates = 0 := by
    rw [hgates]; rfl
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp hm
  have hout : C.out j < LowDepthPRF.Circuit.wireCount 0 C.gates := hC.2 j
  rw [hwc] at hout
  exact Nat.not_lt_zero _ hout

/-- The impossible-output-width counterexample values. -/
theorem sumRange_511_2 : sumRange 511 2 = 512 := by
  unfold sumRange; norm_num

theorem wordWidth_512 : wordWidth 512 = 9 := by
  unfold wordWidth
  have h : Nat.clog 2 512 = 9 := by decide
  rw [h]

theorem wordWidth_2 : wordWidth 2 = 1 := by
  unfold wordWidth
  have h : Nat.clog 2 2 = 1 := by decide
  rw [h]

/-- Decoding nine true bits yields 511. -/
theorem decode_nine_true :
    (∑ i : Fin 9, if (true : Bool) then 2 ^ i.val else 0) = 511 := by
  decide

theorem sum_const_one_511 :
    (∑ _i : Fin 511, ((⟨1, by decide⟩ : Fin 2).val : ℕ)) = 511 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem decode_511_labels_sum :
    (∑ _i : Fin 511, ((⟨1, by decide⟩ : Fin 2).val : ℕ)) =
      (∑ i : Fin 9, if (true : Bool) then 2 ^ i.val else 0) := by
  rw [sum_const_one_511, decode_nine_true]

/-- The finite counterexample circuit: the constant-true circuit on `511 * 0 = 0` input
wires and `wordWidth (sumRange 511 2) = 9` output wires. -/
def counterCircuit : LowDepthPRF.Circuit 0 0 (511 * 0) (wordWidth (sumRange 511 2)) :=
  trueCircuit (511 * 0) (wordWidth (sumRange 511 2))

theorem counterCircuit_WF : counterCircuit.WF := by
  unfold counterCircuit
  exact trueCircuit_WF _ _

theorem counterCircuit_size : counterCircuit.size = 1 := by
  unfold counterCircuit
  exact trueCircuit_size _ _

theorem counterCircuit_evalPlain (x : Fin (511 * 0) → Bool) :
    ∀ j, counterCircuit.evalPlain x j = true := by
  intro j
  unfold counterCircuit
  exact trueCircuit_evalPlain _ _ x j

theorem decode_counterCircuit (x : Fin (511 * 0) → Bool) :
    decode (counterCircuit.evalPlain x) = 511 := by
  have hfun : counterCircuit.evalPlain x = fun _ => true := by
    funext j
    exact counterCircuit_evalPlain x j
  rw [hfun]
  unfold decode
  have hw : wordWidth (sumRange 511 2) = 9 := by
    rw [sumRange_511_2]
    exact wordWidth_512
  rw [hw]
  exact decode_nine_true

end IntegerSumAmplification.Main

namespace IntegerSumAmplification.Main

open scoped Classical

/-- The negated public existential, with the existential variables introduced. -/
private lemma scalar_budget_bounds (Q eta ell : ℝ) (hQ : 0 < Q) (heta : 0 ≤ eta)
    (hell : 0 ≤ ell) (hscale : eta * (8 * Q * (1 + ell)) ≤ 1) :
    Q / (1 / 2 : ℝ) ^ 2 * eta < 1 ∧ Q / (1 / 2 : ℝ) ^ 2 * eta * ell < 1 := by
  have h4 : Q / (1 / 2 : ℝ) ^ 2 = 4 * Q := by
    norm_num [div_eq_mul_inv]
    ring
  have hq_nonneg : 0 ≤ 4 * Q * eta := by positivity
  have hqe : 4 * Q * eta * (1 + ell) ≤ 1 / 2 := by
    have he : 4 * Q * eta * (1 + ell) = eta * (8 * Q * (1 + ell)) / 2 := by ring
    rw [he]
    linarith
  have hone : (1 : ℝ) ≤ 1 + ell := by linarith
  have hell_le : ell ≤ 1 + ell := by linarith
  have hq_le : 4 * Q * eta ≤ 1 / 2 := by
    have hmono : 4 * Q * eta ≤ 4 * Q * eta * (1 + ell) := by
      calc 4 * Q * eta = 4 * Q * eta * 1 := by ring
        _ ≤ 4 * Q * eta * (1 + ell) := by
          apply mul_le_mul_of_nonneg_left hone hq_nonneg
    linarith
  have hb_le : 4 * Q * eta * ell ≤ 1 / 2 := by
    have hmono : 4 * Q * eta * ell ≤ 4 * Q * eta * (1 + ell) := by
      apply mul_le_mul_of_nonneg_left hell_le hq_nonneg
    linarith
  constructor
  · rw [h4]
    linarith
  · rw [h4]
    linarith

theorem theorem_1_1_false_archived :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) := by
  rintro ⟨c, C, Q, hc, hC, hQ, hmain⟩
  have hQpos : (0 : ℝ) < Q := hQ
  set ell : ℝ := Real.log 1022 with hell
  have h1022 : (0 : ℝ) < 1022 := by norm_num
  have hellpos : 0 < ell := by
    rw [hell]
    exact Real.log_pos (by norm_num)
  set eta : ℝ := min (Real.log 2) (1 / (8 * Q * (1 + ell))) with heta
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < 8 * Q * (1 + ell) := by positivity
  have hsecpos : 0 < 1 / (8 * Q * (1 + ell)) := by positivity
  have hetapos : 0 < eta := by
    rw [heta]
    exact lt_min hlog2pos hsecpos
  have heta_le_log2 : eta ≤ Real.log 2 := by
    rw [heta]
    exact min_le_left _ _
  have heta_le_sec : eta ≤ 1 / (8 * Q * (1 + ell)) := by
    rw [heta]
    exact min_le_right _ _
  set δ : ℝ := Real.exp (-eta) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  have hδlt : δ < 1 := by
    rw [hδ]
    have : Real.exp (-eta) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using this
  have hδη : δ = Real.exp (-eta) := hδ
  have hloginv : Real.log (1 / δ) = eta := by
    rw [hδ]
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have hδhalf : (1 / 2 : ℝ) ≤ δ := by
    rw [hδ]
    have hexp : Real.exp (-eta) ≥ Real.exp (-(Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.exp (-(Real.log 2)) = 1 / 2 := by
      rw [show -(Real.log 2) = Real.log (1 / 2) by
        rw [Real.log_div one_ne_zero two_ne_zero]
        rw [Real.log_one]
        ring]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h2] at hexp
    exact hexp
  have h128 : (128 : ℝ) / δ ≤ 256 := by
    rw [div_le_iff₀ hδpos]
    nlinarith [hδhalf]
  have h128_511 : (128 : ℝ) / δ ≤ 511 := by linarith
  have hspec : (0 < δ ∧ δ < 1) ∧ (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) := by
    refine ⟨⟨hδpos, hδlt⟩, ?_, ?_⟩ <;> norm_num
  have hcopy : 32 / (δ * (1 / 2 : ℝ) ^ 2) ≤ (511 : ℝ) := by
    have : 32 / (δ * (1 / 2 : ℝ) ^ 2) = 128 / δ := by
      field_simp
      ring
    rw [this]
    exact h128_511
  set x0 : Bits 0 := fun i => i.elim0 with hx0
  set D : Measure (Bits 0) := Measure.dirac x0 with hD
  have hDprob : IsProbabilityMeasure D := by
    rw [hD]
    infer_instance
  set f : Bits 0 → Fin 2 := fun _ => ⟨1, by decide⟩ with hf
  have hprod : IsProbabilityMeasure (productLaw D 511) := by
    unfold productLaw
    infer_instance
  have hsum_eq : ∀ (x : Fin 511 → Bits 0),
      (∑ i, (f (x i)).val) = 511 := by
    intro x
    have hconst : (fun i : Fin 511 => (f (x i)).val) =
        (fun _ => ((⟨1, by decide⟩ : Fin 2).val)) := by
      funext i
      rw [hf]
    rw [hconst]
    exact sum_const_one_511
  have hsuccess : (productLaw D 511).real
      {x | decode (counterCircuit.evalPlain (pack x)) = ∑ i, (f (x i)).val} = 1 := by
    have hset : {x : Fin 511 → Bits 0 | decode (counterCircuit.evalPlain (pack x)) =
        ∑ i, (f (x i)).val} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      simp only [Set.mem_ofPred_eq]
      rw [hsum_eq x]
      exact decode_counterCircuit (pack x)
    rw [hset]
    have hprod' := hprod
    rw [Measure.real, measure_univ]
    norm_num
  have hsuccess_ge : (1 / 2 : ℝ) ≤ (productLaw D 511).real
      {x | decode (counterCircuit.evalPlain (pack x)) = ∑ i, (f (x i)).val} := by
    rw [hsuccess]
    norm_num
  have hspec' := hmain 0 2 δ (1 / 2) 0 511 hspec.1 hspec.2 hcopy
  have hspec'' := hspec' D hDprob
  have hspec''' := hspec'' f
  have hrec := hspec'''.2 counterCircuit counterCircuit_WF hsuccess_ge
  obtain ⟨B, hBWF, hBq, hBbg, hBout, hBer⟩ := hrec
  rw [hloginv] at hBq hBbg
  have hcast : ((511 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 1022 := by norm_num
  have hell_eq : Real.log (((511 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = ell := by
    rw [hcast, hell]
  rw [hell_eq] at hBbg
  have hellnonneg : 0 ≤ ell := by
    rw [hell]
    exact Real.log_nonneg (by norm_num)
  have h2 : eta * (8 * Q * (1 + ell)) ≤ 1 := by
    have := heta_le_sec
    rw [le_div_iff₀ hdenpos] at this
    linarith
  obtain ⟨hq_lt, hbg_lt⟩ := scalar_budget_bounds Q eta ell hQ (le_of_lt hetapos) hellnonneg h2
  have hBq' : (B.queries : ℝ) < 1 := by linarith
  have hBbg' : (booleanGates B : ℝ) < 1 := by linarith
  have hBq0 : B.queries = 0 := by
    have : B.queries < 1 := by exact_mod_cast hBq'
    omega
  have hBbg0 : booleanGates B = 0 := by
    have : booleanGates B < 1 := by exact_mod_cast hBbg'
    omega
  have hBsize : B.size = 0 := by
    rw [gates_eq_queries_add_booleanGates]
    rw [hBq0, hBbg0]
  have hBgates : B.gates = [] := by
    have : B.gates.length = 0 := by
      unfold LowDepthPRF.Circuit.size at hBsize
      exact hBsize
    exact List.eq_nil_of_length_eq_zero this
  have hw : wordWidth 2 = 1 := wordWidth_2
  have hpos : 0 < wordWidth 2 := by rw [hw]; norm_num
  exact no_emptyCircuit_zeroInputs B hBWF hBgates hpos

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

theorem theorem_1_1_neg_archived :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_false_archived

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

theorem theorem_1_1_neg_round022_archived :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_false_archived

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

theorem theorem_1_1_neg_round023_archived :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_false_archived

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

/-- In a well-formed circuit with no input wires and no gates, the wire count is zero. -/
theorem empty_gates_zero_wireCount_zero_inputs {oa ob m : ℕ}
    (C : LowDepthPRF.Circuit oa ob 0 m) (hgates : C.gates = []) :
    LowDepthPRF.Circuit.wireCount 0 C.gates = 0 := by
  rw [hgates]
  rfl

/-- An all-true output word decodes to 511 once the output width is nine. -/
theorem decode_true_word_width_nine (x : Bits 9) (hx : ∀ i, x i = true) :
    decode x = 511 := by
  have hfun : x = fun _ => true := by
    funext i
    exact hx i
  rw [hfun]
  exact decode_nine_true

end IntegerSumAmplification.Main

namespace IntegerSumAmplification.Main

theorem theorem_1_1_neg_round027_alias_check :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_false_archived

theorem theorem_1_1_neg_round027_archived :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_false_archived

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

/-- The literal public theorem is false: the target's query and gate budgets
`Q / ε ^ 2 * Real.log (1 / δ)` tend to zero with `Real.log (1 / δ)` as `δ → 1`,
whereas the source reconstruction needs `Ω(ε⁻² log(8/δ))` oracle calls.  The
counterexample uses `n = 0`, `m = 2`, `ε = 1 / 2`, `s = 0`, `k = 511`, a Dirac
input law, constant label `1`, and an explicit well-formed one-gate circuit
whose decoded output is the exact sum `511` everywhere. -/
theorem theorem_1_1_disproof_check :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) := by
  rintro ⟨c, C, Q, hc, hC, hQ, hmain⟩
  have hQpos : (0 : ℝ) < Q := hQ
  set ell : ℝ := Real.log 1022 with hell
  have hellpos : 0 < ell := by
    rw [hell]
    exact Real.log_pos (by norm_num)
  set eta : ℝ := min (Real.log 2) (1 / (8 * Q * (1 + ell))) with heta
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < 8 * Q * (1 + ell) := by positivity
  have hsecpos : 0 < 1 / (8 * Q * (1 + ell)) := by positivity
  have hetapos : 0 < eta := by
    rw [heta]
    exact lt_min hlog2pos hsecpos
  have heta_le_log2 : eta ≤ Real.log 2 := by
    rw [heta]
    exact min_le_left _ _
  have heta_le_sec : eta ≤ 1 / (8 * Q * (1 + ell)) := by
    rw [heta]
    exact min_le_right _ _
  set δ : ℝ := Real.exp (-eta) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  have hδlt : δ < 1 := by
    rw [hδ]
    have : Real.exp (-eta) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using this
  have hloginv : Real.log (1 / δ) = eta := by
    rw [hδ]
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have hδhalf : (1 / 2 : ℝ) ≤ δ := by
    rw [hδ]
    have hexp : Real.exp (-eta) ≥ Real.exp (-(Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.exp (-(Real.log 2)) = 1 / 2 := by
      rw [show -(Real.log 2) = Real.log (1 / 2) by
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
        ring]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h2] at hexp
    exact hexp
  have h128 : (128 : ℝ) / δ ≤ 256 := by
    rw [div_le_iff₀ hδpos]
    nlinarith [hδhalf]
  have hspec : (0 < δ ∧ δ < 1) ∧ (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) := by
    refine ⟨⟨hδpos, hδlt⟩, ?_, ?_⟩ <;> norm_num
  have hcopy : 32 / (δ * (1 / 2 : ℝ) ^ 2) ≤ (511 : ℝ) := by
    have h32 : 32 / (δ * (1 / 2 : ℝ) ^ 2) = 128 / δ := by
      field_simp
      ring
    rw [h32]
    linarith
  set x0 : Bits 0 := fun i => i.elim0 with hx0
  set D : Measure (Bits 0) := Measure.dirac x0 with hD
  have hDprob : IsProbabilityMeasure D := by
    rw [hD]
    infer_instance
  set f : Bits 0 → Fin 2 := fun _ => ⟨1, by decide⟩ with hf
  have hprod : IsProbabilityMeasure (productLaw D 511) := by
    unfold productLaw
    infer_instance
  have hsum_eq : ∀ (x : Fin 511 → Bits 0),
      (∑ i, (f (x i)).val) = 511 := by
    intro x
    have hconst : (fun i : Fin 511 => (f (x i)).val) =
        (fun _ => ((⟨1, by decide⟩ : Fin 2).val)) := by
      funext i
      rw [hf]
    rw [hconst]
    exact sum_const_one_511
  have hsuccess : (productLaw D 511).real
      {x | decode (counterCircuit.evalPlain (pack x)) = ∑ i, (f (x i)).val} = 1 := by
    have hset : {x : Fin 511 → Bits 0 | decode (counterCircuit.evalPlain (pack x)) =
        ∑ i, (f (x i)).val} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      simp only [Set.mem_ofPred_eq]
      rw [hsum_eq x]
      exact decode_counterCircuit (pack x)
    rw [hset]
    rw [Measure.real, measure_univ]
    norm_num
  have hsuccess_ge : (1 / 2 : ℝ) ≤ (productLaw D 511).real
      {x | decode (counterCircuit.evalPlain (pack x)) = ∑ i, (f (x i)).val} := by
    rw [hsuccess]
    norm_num
  have hrec := (((hmain 0 2 δ (1 / 2) 0 511 hspec.1 hspec.2 hcopy) D hDprob) f).2
    counterCircuit counterCircuit_WF hsuccess_ge
  obtain ⟨B, hBWF, hBq, hBbg, hBout, hBer⟩ := hrec
  rw [hloginv] at hBq hBbg
  have hell_eq : Real.log (((511 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = ell := by
    rw [show ((511 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 1022 by norm_num, hell]
  rw [hell_eq] at hBbg
  have hellnonneg : 0 ≤ ell := by
    rw [hell]
    exact Real.log_nonneg (by norm_num)
  have h2 : eta * (8 * Q * (1 + ell)) ≤ 1 := by
    have := heta_le_sec
    rw [le_div_iff₀ hdenpos] at this
    linarith
  obtain ⟨hq_lt, hbg_lt⟩ := scalar_budget_bounds Q eta ell hQ (le_of_lt hetapos) hellnonneg h2
  have hBq' : (B.queries : ℝ) < 1 := by linarith
  have hBbg' : (booleanGates B : ℝ) < 1 := by linarith
  have hBq0 : B.queries = 0 := by
    have : B.queries < 1 := by exact_mod_cast hBq'
    omega
  have hBbg0 : booleanGates B = 0 := by
    have : booleanGates B < 1 := by exact_mod_cast hBbg'
    omega
  have hBsize : B.size = 0 := by
    rw [gates_eq_queries_add_booleanGates, hBq0, hBbg0]
  have hBgates : B.gates = [] := by
    have hlen : B.gates.length = 0 := by
      unfold LowDepthPRF.Circuit.size at hBsize
      exact hBsize
    exact List.eq_nil_of_length_eq_zero hlen
  have hw : wordWidth 2 = 1 := wordWidth_2
  have hpos : 0 < wordWidth 2 := by rw [hw]; norm_num
  exact no_emptyCircuit_zeroInputs B hBWF hBgates hpos

end IntegerSumAmplification.Main


namespace IntegerSumAmplification.Main

/-- The literal public theorem is false, addressed by its official name `solution` as a disproof:
the negation of the entire quantified target, using only Mathlib and the mission definitions. -/
theorem _root_.solution :
    ¬ (∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ (n m : ℕ) (δ ε : ℝ) (s k : ℕ), (0 < δ ∧ δ < 1) → (0 < ε ∧ ε < 1) →
      32 / (δ * ε ^ 2) ≤ (k : ℝ) →
      ∀ D : Measure (Bits n), IsProbabilityMeasure D → ∀ f : Bits n → Fin m,
      (HardAt m D (fun x => (f x).val) (s : ℝ) δ →
        ∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
          (A.size : ℝ) ≤ c * ε ^ 2 * s / Real.log (1 / δ) - C * Real.log ((k : ℝ) * m) →
          (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} ≤ ε) ∧
      (∀ A : LowDepthPRF.Circuit 0 0 (k * n) (wordWidth (sumRange k m)), A.WF →
        ε ≤ (productLaw D k).real {x | decode (A.evalPlain (pack x)) = ∑ i, (f (x i)).val} →
        ∃ B : LowDepthPRF.Circuit (k * n) (wordWidth (sumRange k m)) n (wordWidth m),
          B.WF ∧ (B.queries : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) ∧
          (booleanGates B : ℝ) ≤ Q / ε ^ 2 * Real.log (1 / δ) * Real.log ((k : ℝ) * m) ∧
          (∀ x, decode (B.eval A.evalPlain x) < m) ∧
          D.real {x | decode (B.eval A.evalPlain x) ≠ (f x).val} < δ)) :=
  theorem_1_1_disproof_check

end IntegerSumAmplification.Main
