-- Prove2me | solution 1 for HSElemKernel.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:52.203283+00:00
-- url     : https://prove2.me/submissions/d610964d-27c9-4a39-bc7e-57741bbb0f64

import Definitions.hex_74.hex_26.Def_HSK784_U6
import Definitions.hex_76.hex_64.Def_HSK784_U2
import Definitions.hex_e4.hex_4f.Def_HSK784P_U2
import Definitions.hex_9f.hex_b2.Def_HSK784P_U4
import Definitions.hex_a7.hex_8b.Def_HSK784_U0

section
open HSElemKernel Turing.MultiTapeTM MeasureTheory
open scoped ENNReal
namespace HSK
lemma length_le_Xof (d : ℕ) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I)
    (hc : IsInstCode I c) : c.length ≤ Xof d c := by
  obtain ⟨L, hnd, -, hS, rfl⟩ := hc
  have hlen : ∀ l ∈ L, l.length ≤ d := by
    intro l hl
    have hmem : l.toFinset ∈ I.S := by
      rw [← hS]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨l, hl, rfl⟩
    have := hI _ hmem
    rwa [List.toFinset_card_of_nodup (hnd l hl)] at this
  have key : ∀ L : List (List (Fin I.n)), (∀ l ∈ L, l.length ≤ d) →
      (L.flatMap (fun l => l.length :: l.map Fin.val)).length ≤ (d + 1) * L.length := by
    intro L h
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map]
      have h1 := h a (by simp)
      have h2 := ih (fun l hl => h l (by simp [hl]))
      nlinarith
  have hk := key L hlen
  simp only [Xof, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    List.length_cons]
  split_ifs with h0
  · rw [h0] at hk; omega
  · have : 1 ≤ L.length := Nat.one_le_iff_ne_zero.mpr h0
    nlinarith
lemma getD_two_eq (I : HSInstance) (c : List ℕ) (hc : IsInstCode I c) : c.getD 2 0 = I.k := by
  obtain ⟨L, -, -, -, rfl⟩ := hc
  simp
lemma size_le_self' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
lemma pow_le_pow_of_one_le {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right hN h
lemma cost_arith (J KS KQ cT eT N T k1 k2 k3 M O : ℕ) (hN : 1 ≤ N)
    (hk1 : k1 ≤ N * (J + 1)) (hM : M ≤ N) (hT : T + 1 ≤ (cT + 1) * N ^ eT)
    (hO : O ≤ T)
    (hk2 : k2 ≤ KS * (T + 1) * (M + T + J + 1))
    (hk3 : k3 ≤ KQ * (O + 1) ^ 2 * (M + J + 1)) :
    k1 + (k2 + (k3 + 0)) + 1 ≤
      ((J + 1) + KS * (cT + 1) * (cT + J + 3) + KQ * (cT + 1) ^ 2 * (J + 2) + 1) *
        (N ^ (eT + 1)) ^ 3 := by
  set L := N ^ (eT + 1) with hL
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hN
  have hNL : N ≤ L := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ L := Nat.pow_le_pow_right hN (by omega)
  have hNeL : N ^ eT ≤ L := Nat.pow_le_pow_right hN (by omega)
  have hT' : T + 1 ≤ (cT + 1) * L := hT.trans (Nat.mul_le_mul_left _ hNeL)
  have hO' : O + 1 ≤ (cT + 1) * L := by omega
  have e1 : k1 ≤ (J + 1) * L ^ 3 := by
    calc k1 ≤ N * (J + 1) := hk1
      _ ≤ L * (J + 1) := Nat.mul_le_mul_right _ hNL
      _ = (J + 1) * L := Nat.mul_comm _ _
      _ ≤ (J + 1) * L ^ 3 := Nat.mul_le_mul_left _ (by
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega))
  have hsum2 : M + T + J + 1 ≤ (cT + J + 3) * L := by
    have : T ≤ (cT + 1) * L := by omega
    have hJ : J + 1 ≤ (J + 1) * L := Nat.le_mul_of_pos_right _ hL1
    nlinarith
  have e2 : k2 ≤ KS * (cT + 1) * (cT + J + 3) * L ^ 3 := by
    calc k2 ≤ KS * (T + 1) * (M + T + J + 1) := hk2
      _ ≤ KS * ((cT + 1) * L) * ((cT + J + 3) * L) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hT') hsum2
      _ = KS * (cT + 1) * (cT + J + 3) * (L * L) := by ring
      _ ≤ KS * (cT + 1) * (cT + J + 3) * L ^ 3 := Nat.mul_le_mul_left _ (by
          calc L * L = L ^ 2 := (sq L).symm
            _ ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega))
  have hsum3 : M + J + 1 ≤ (J + 2) * L := by
    have hJ : J + 1 ≤ (J + 1) * L := Nat.le_mul_of_pos_right _ hL1
    nlinarith
  have e3 : k3 ≤ KQ * (cT + 1) ^ 2 * (J + 2) * L ^ 3 := by
    calc k3 ≤ KQ * (O + 1) ^ 2 * (M + J + 1) := hk3
      _ ≤ KQ * ((cT + 1) * L) ^ 2 * ((J + 2) * L) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hO' 2)) hsum3
      _ = KQ * (cT + 1) ^ 2 * (J + 2) * L ^ 3 := by ring
  have e4 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL1
  nlinarith
lemma scaleC {C1 C2 x y : ℝ} (h : C1 ≤ C2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C1 * x * y ≤ C2 * x * y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy
lemma logb_nonneg' (k : ℕ) : 0 ≤ Real.logb 2 ((k : ℝ) + 2) :=
  Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
lemma ennreal_quarter (R n : ℕ) (h : 3 * 2 ^ R ≤ 4 * n) :
    (3 / 4 : ℝ≥0∞) ≤ (n : ℝ≥0∞) / 2 ^ R := by
  have h' : ((3 * 2 ^ R : ℕ) : ℝ≥0∞) ≤ ((n * 4 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 3 * 2 ^ R ≤ n * 4 by omega)
  push_cast at h'
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
  calc (3 / 4 : ℝ≥0∞) * 2 ^ R = (3 * 2 ^ R) / 4 := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ n := ENNReal.div_le_of_le_mul h'
end HSK
namespace HSElemKernel
open HSK HSK.RAM
theorem theorem_1_1_main (d : ℕ) (hd : 3 ≤ d) :
    ∃ (P : TimeSpaceMA.Program) (C : ℝ) (K : ℕ), 0 < C ∧
      ∀ I : HSInstance, IsDHS d I → ∀ c : List ℕ, IsInstCode I c →
        SoftmaxAttnFD.LasVegasWithin P (TimeSpaceMA.memOf c)
          (fun mem => ∃ I' : HSInstance, outputOf mem = some I' ∧ IsDHS d I' ∧
            (I'.n : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
            (I'.S.card : ℝ) ≤
              C * ((I.k : ℝ) + 2) ^ d * Real.logb 2 ((I.k : ℝ) + 2) ^ (2 * d - 2) ∧
            (I'.k : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
            (¬ IsYes I → ¬ IsYes I'))
          (C * ((bitLen c : ℝ) + 2) ^ K) ∧
        (IsYes I →
          MeasurableSet {τ : ℕ → Bool | SoftmaxAttnFD.cost P (TimeSpaceMA.memOf c) τ < ⊤ ∧
            ∃ I' : HSInstance,
              outputOf (SoftmaxAttnFD.final P (TimeSpaceMA.memOf c) τ) = some I' ∧ IsYes I'} ∧
          (3 / 4 : ℝ≥0∞) ≤ SoftmaxAttnFD.coinTape
            {τ : ℕ → Bool | SoftmaxAttnFD.cost P (TimeSpaceMA.memOf c) τ < ⊤ ∧
              ∃ I' : HSInstance,
                outputOf (SoftmaxAttnFD.final P (TimeSpaceMA.memOf c) τ) = some I' ∧
                IsYes I'}) := by
  classical
  obtain ⟨tf, sf, ht, -, kk, State, hfin, tm, htm⟩ := F_polytime d
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨cT, eT, hcT⟩ := ht.exists_le
  obtain ⟨KS, hKS⟩ := sim_correct tm
  obtain ⟨KP, EP, hKP⟩ := prep_correct d (64 + simRegs tm) (by omega)
  obtain ⟨KQ, hKQ⟩ := post_correct kk
  obtain ⟨C1, hC1, hF⟩ := F_output d hd
  set Rtot := 64 + simRegs tm with hRtot
  set c0 : Cmd := Cmd.seqs [prepCmd d Rtot, simCmd tm, postCmd kk] with hc0
  set J := (c0.len + 1).size with hJ
  have hwf : c0.WF := ⟨prepCmd_wf d Rtot, simCmd_wf tm, postCmd_wf kk, trivial⟩
  set Ccost : ℕ := ((J + 1) + KS * (cT + 1) * (cT + J + 3) + KQ * (cT + 1) ^ 2 * (J + 2) + 1) *
    (KP + 1) ^ (3 * (eT + 1)) with hCcost
  set Kc : ℕ := EP * (3 * (eT + 1)) with hKc
  have key : ∀ I c, IsDHS d I → IsInstCode I c → ∀ τ : ℕ → Bool,
      ∃ t k, Exec τ J c0 ⟨TimeSpaceMA.memOf c, 0⟩ t k ∧ k + 1 ≤ Ccost * (bitLen c + 2) ^ Kc ∧
        outputList t.mem = F d (coinsOf τ (Rof d c)) (Lraw c (Xof d c)) := by
    intro I c hI hc τ
    obtain ⟨t1, k1, hE1, hk1, hTB, hR1, h01, h21, h31, hin1, hz1⟩ := hKP I c hI hc τ J
    obtain ⟨a, ha⟩ : ∃ a : List Bool × List ℕ, a = (coinsOf τ (Rof d c), Lraw c (Xof d c)) :=
      ⟨_, rfl⟩
    rw [← ha] at h21 h31 hin1
    have hFa : F d (coinsOf τ (Rof d c)) (Lraw c (Xof d c)) = F d a.1 a.2 := by rw [ha]
    rw [hFa]
    obtain ⟨p, hph, hpl, hpt, -⟩ := computesTidily_iff.mp (htm a)
    have hrun : tm.runFrom (tm.initCfg (encIn a)) p.time =
        Turing.wordsCfg (encIn a) none (fun _ => []) (encOut (F d a.1 a.2)) := by
      rw [initCfg_eq_wordsCfg, ← hph, ← runPath_last_eq_runFrom, hpl]
    have hst : (tm.runFrom (tm.initCfg (encIn a)) p.time).state = none := by rw [hrun]; rfl
    have hout : (tm.runFrom (tm.initCfg (encIn a)) p.time).output = encOut (F d a.1 a.2) := by
      rw [hrun]; rfl
    have hOle : (encOut (F d a.1 a.2)).length ≤ p.time := by
      have := tm.length_output_runFrom_le (tm.initCfg (encIn a)) p.time
      have h0 : (tm.initCfg (encIn a)).output = [] := by rw [initCfg_eq_wordsCfg]; rfl
      rw [hout, h0] at this
      simpa using this
    obtain ⟨t2, k2, hE2, hk2, h02, h32, h42, hout2⟩ :=
      hKS τ J (encIn a) p.time t1 hst (by omega) h01 h21 h31 hin1 hz1
    rw [hout] at h42 hout2
    obtain ⟨t3, k3, hE3, hk3, hol⟩ := hKQ τ J (F d a.1 a.2) t2 h02 h42
      (by intro j hj; rw [h32]; exact hout2 j hj)
    refine ⟨t3, k1 + (k2 + (k3 + 0)), Exec.seq hE1 (Exec.seq hE2 (Exec.seq hE3 (Exec.skip _))),
      ?_, hol⟩
    obtain ⟨N, hN⟩ : ∃ N, N = (KP + 1) * (bitLen c + 2) ^ EP := ⟨_, rfl⟩
    have hN1 : 1 ≤ N := by
      rw [hN]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    have hTBN : t1.mem 3 ≤ N := hTB.trans (by rw [hN]; exact Nat.mul_le_mul_right _ (by omega))
    have hk1' : k1 ≤ N * (J + 1) := hk1.trans (by
      rw [hN]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have hT : p.time + 1 ≤ (cT + 1) * N ^ eT := by
      have h1 : p.time ≤ cT * ((encIn a).length + 1) ^ eT := hpt.trans (hcT a)
      have h2 : (encIn a).length + 1 ≤ N := by omega
      have h3 : ((encIn a).length + 1) ^ eT ≤ N ^ eT := Nat.pow_le_pow_left h2 eT
      have h4 : 1 ≤ N ^ eT := Nat.one_le_pow _ _ hN1
      calc p.time + 1 ≤ cT * N ^ eT + N ^ eT :=
            Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ h3)) h4
        _ = (cT + 1) * N ^ eT := by ring
    have hM : Nat.size (t1.mem 3) ≤ N := le_trans (size_le_self' (t1.mem 3)) hTBN
    have hk2' : k2 ≤ KS * (p.time + 1) * (Nat.size (t1.mem 3) + p.time + J + 1) := by
      refine hk2.trans ?_
      apply Nat.mul_le_mul_left
      have := size_le_self' p.time
      omega
    have hk3' : k3 ≤ KQ * ((encOut (F d a.1 a.2)).length + 1) ^ 2 *
        (Nat.size (t1.mem 3) + J + 1) := by
      rw [h32] at hk3; exact hk3
    have := cost_arith J KS KQ cT eT N p.time k1 k2 k3 (Nat.size (t1.mem 3))
      (encOut (F d a.1 a.2)).length hN1 hk1' hM hT hOle hk2' hk3'
    refine this.trans (le_of_eq ?_)
    rw [hN, hCcost, hKc, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  haveI : IsProbabilityMeasure SoftmaxAttnFD.coinTape := by
    unfold SoftmaxAttnFD.coinTape; infer_instance
  set Cm : ℝ := max C1 (Ccost : ℝ) with hCm
  refine ⟨c0.program, Cm, Kc, lt_max_of_lt_left hC1, ?_⟩
  intro I hI c hc
  have hrun : ∀ τ, SoftmaxAttnFD.cost c0.program (TimeSpaceMA.memOf c) τ ≤
        ENNReal.ofReal (Cm * ((bitLen c : ℝ) + 2) ^ Kc) ∧
      outputOf (SoftmaxAttnFD.final c0.program (TimeSpaceMA.memOf c) τ) =
        decodeInst (F d (coinsOf τ (Rof d c)) (Lraw c (Xof d c))) ∧
      SoftmaxAttnFD.cost c0.program (TimeSpaceMA.memOf c) τ < ⊤ := by
    intro τ
    obtain ⟨t, k, hE, hk, hout⟩ := key I c hI hc τ
    obtain ⟨-, hcost, hfin⟩ := program_correct_proof c0 hwf τ J le_rfl _ t k hE
    refine ⟨hcost.trans ?_, by rw [outputOf, hfin, hout], lt_of_le_of_lt hcost (by simp)⟩
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ (Ccost : ℝ) * ((bitLen c : ℝ) + 2) ^ Kc := by
      exact_mod_cast hk
    refine hk'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨⟨fun τ _ => ?_, measurable_cost _ _, ?_⟩, fun hyes => ⟨measurableSet_event _ _
    (fun mem => ∃ I' : HSInstance, outputOf mem = some I' ∧ IsYes I'), ?_⟩⟩
  · beta_reduce
    rw [(hrun τ).2.1]
    obtain ⟨I', h1, h2, h3, h4, h5, h6⟩ := hF I c hI hc (Xof d c) (length_le_Xof d I c hI hc)
      (coinsOf τ (Rof d c))
    have hk2 : (0 : ℝ) ≤ (I.k : ℝ) + 2 := by positivity
    have hl := logb_nonneg' I.k
    refine ⟨I', h1, h2, h3.trans (scaleC (le_max_left _ _) hk2 (pow_nonneg hl _)),
      h4.trans (scaleC (le_max_left _ _) (pow_nonneg hk2 _) (pow_nonneg hl _)),
      h5.trans (scaleC (le_max_left _ _) hk2 (pow_nonneg hl _)), h6⟩
  · calc ∫⁻ τ, SoftmaxAttnFD.cost c0.program (TimeSpaceMA.memOf c) τ ∂SoftmaxAttnFD.coinTape
        ≤ ∫⁻ _, ENNReal.ofReal (Cm * ((bitLen c : ℝ) + 2) ^ Kc) ∂SoftmaxAttnFD.coinTape :=
          lintegral_mono fun τ => (hrun τ).1
      _ = ENNReal.ofReal (Cm * ((bitLen c : ℝ) + 2) ^ Kc) := by simp
  · have hset : {τ : ℕ → Bool | SoftmaxAttnFD.cost c0.program (TimeSpaceMA.memOf c) τ < ⊤ ∧
          ∃ I' : HSInstance,
            outputOf (SoftmaxAttnFD.final c0.program (TimeSpaceMA.memOf c) τ) = some I' ∧
            IsYes I'} =
        {τ | (fun coins : List Bool => ∃ I' : HSInstance,
          decodeInst (F d coins (Lraw c (Xof d c))) = some I' ∧ IsYes I') (coinsOf τ (Rof d c))} := by
      ext τ
      simp only [Set.mem_setOf_eq, (hrun τ).2.1, (hrun τ).2.2, true_and]
    rw [hset, coinTape_prefix (Rof d c) (fun coins : List Bool => ∃ I' : HSInstance,
          decodeInst (F d coins (Lraw c (Xof d c))) = some I' ∧ IsYes I')]
    have hR' : Xof d c * (2 * Nat.size (I.k + 2) + 4) ^ 2 ≤ Rof d c := by
      rw [Rof, Yof, getD_two_eq I c hc]
      exact le_of_eq (by ring)
    have h := F_prob d hd I c hI hc hyes (Xof d c) (length_le_Xof d I c hI hc) (Rof d c) hR'
    apply ennreal_quarter
    convert h using 4
end HSElemKernel

end

open HSElemKernel in
theorem solution (d : ℕ) (hd : 3 ≤ d) :
    ∃ (P : TimeSpaceMA.Program) (C : ℝ) (K : ℕ), 0 < C ∧
      ∀ I : HSInstance, IsDHS d I → ∀ c : List ℕ, IsInstCode I c →
        SoftmaxAttnFD.LasVegasWithin P (TimeSpaceMA.memOf c)
          (fun mem => ∃ I' : HSInstance, outputOf mem = some I' ∧ IsDHS d I' ∧
            (I'.n : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
            (I'.S.card : ℝ) ≤
              C * ((I.k : ℝ) + 2) ^ d * Real.logb 2 ((I.k : ℝ) + 2) ^ (2 * d - 2) ∧
            (I'.k : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
            (¬ IsYes I → ¬ IsYes I'))
          (C * ((bitLen c : ℝ) + 2) ^ K) ∧
        (IsYes I →
          MeasurableSet {τ : ℕ → Bool | SoftmaxAttnFD.cost P (TimeSpaceMA.memOf c) τ < ⊤ ∧
            ∃ I' : HSInstance,
              outputOf (SoftmaxAttnFD.final P (TimeSpaceMA.memOf c) τ) = some I' ∧ IsYes I'} ∧
          (3 / 4 : ENNReal) ≤ SoftmaxAttnFD.coinTape
            {τ : ℕ → Bool | SoftmaxAttnFD.cost P (TimeSpaceMA.memOf c) τ < ⊤ ∧
              ∃ I' : HSInstance,
                outputOf (SoftmaxAttnFD.final P (TimeSpaceMA.memOf c) τ) = some I' ∧
                IsYes I'}) :=
  HSElemKernel.theorem_1_1_main d hd
