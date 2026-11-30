-- Prove2me | Definitions.hex_b4.hex_f8.Def_CCT_PC_U5
-- name    : CCT_PC_U5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:50:45.256182+00:00
-- url     : https://prove2.me/theorems/b4f81898-182c-58ae-8920-b9b4117dbd04
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 5
-- statement:
--   Support unit 5 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCG8`, `PCF1`, `PCF2`, `PCF`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_20.hex_5a.Def_CCT_PC_U4

section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact

theorem pcg_goal : PC.PCGoal := by
  intro P S hcap hS
  refine ⟨plainT S P, fun p q => ?_⟩
  obtain ⟨BP, CP, kP, hBP, hCP, hRun⟩ := hcap.2 p q
  obtain ⟨BS, kS, hBS, hSε⟩ := hS 1 1
  obtain ⟨CS1, hCS1, hS1⟩ := hSε 1 one_pos
  obtain ⟨CQ, hCQ, htime⟩ := HV.wrap_time_bound (HV.PCA.KP P) CP kP p q hCP
  obtain ⟨Aτ, hAτ⟩ : ∃ A, A = tauA CS1 CP ((⌈CP⌉₊ + 2 : ℕ) : ℝ) kS := ⟨_, rfl⟩
  obtain ⟨Eτ, hEτ⟩ : ∃ E, E = 4 + (p + q + 8) * kS := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A, A = ⌈8 * CP * 3 ^ (kP + 3)⌉₊ := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D, D = (p + 1) * (kP + 3) := ⟨_, rfl⟩
  obtain ⟨B1, hB1, hword⟩ := pcg_pow_word (300 * (6 * A0 + Aτ + 101)) (D0 + Eτ + p + q)
  obtain ⟨Bsc, hBsc⟩ : ∃ B, B = BS * (Nat.log2 (⌈CP⌉₊ + 2) + p + q + 10) := ⟨_, rfl⟩
  refine ⟨BP + B1 + Bsc + HV.PMag P + HV.PMag (SP.SPV.spv_prog S) + 3, kP + 2, by omega,
    fun ε hε => ?_⟩
  obtain ⟨CSe, hCSe, hSe⟩ := hSε (ε / 2) (by positivity)
  have hDX0 : 0 ≤ DX CP Aτ := by unfold DX; positivity
  obtain ⟨C', hC', hfin⟩ := pcg_time_final ((2 * HV.PCA.pcdK S : ℕ) : ℝ) CSe (2 * CP) (DX CP Aτ) CQ
    kP kS (EX Eτ p q) (kP + 2) ε (by positivity) hCSe.le (by positivity) hDX0 hCQ.le hε
  refine ⟨C', hC', ?_⟩
  intro G mode hG hmode hpoly W hW
  have hn2 : 2 ≤ G.n := hG.1
  have hWB : ∀ B, B ≤ BP + B1 + Bsc + HV.PMag P + HV.PMag (SP.SPV.spv_prog S) + 3 →
      W ≥ B * (Nat.log2 G.n + 1) :=
    fun B hB => le_trans (Nat.mul_le_mul_right _ hB) hW
  have hWge : BP + B1 + Bsc + HV.PMag P + HV.PMag (SP.SPV.spv_prog S) + 3 ≤ W :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hW
  have hPg : HV.PMag P < 2 ^ (W - 1) :=
    calc HV.PMag P < 2 ^ (HV.PMag P) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPS : HV.PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1) :=
    calc HV.PMag (SP.SPV.spv_prog S) < 2 ^ (HV.PMag (SP.SPV.spv_prog S)) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWsc : W ≥ BS * (Nat.log2 (PCM.pcmScale CP p q G.n) + 1) := by
    have h1 := PCM.pcm_log2_scale CP p q G.n (by omega)
    have h2 := hWB Bsc (by omega)
    calc BS * (Nat.log2 (PCM.pcmScale CP p q G.n) + 1)
        ≤ BS * ((Nat.log2 (⌈CP⌉₊ + 2) + p + q + 10) * (Nat.log2 G.n + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = Bsc * (Nat.log2 G.n + 1) := by rw [hBsc]; ring
      _ ≤ W := h2
  have hs : supportSize G ≤ G.n + G.n ^ 2 := HV.wb_support G
  have hns : G.n ≤ supportSize G := by unfold supportSize; omega
  have hsc := PCM.pcm_scale_le CP p q G.n G.n le_rfl
  set O := PCM.oracleS S W with hOd
  have hO : LawfulWordOracle O := PCM.pcm_oracleS_lawful S W
  set τ := pcgTau S W with hτd
  set τmax := Aτ * G.n ^ Eτ with hτmax
  have hQgen : ∀ Q : IntegerQuery, Q.Valid → (Q.graph.n : ℝ) ≤ CP * G.n →
      (Q.graph.arcs.length : ℝ) ≤ CP * supportSize G →
      (∀ e ∈ Q.graph.arcs, (e.capacity : ℝ) ≤ CP * (G.n : ℝ) ^ (p + q + 6)) →
      (HV.PCA.pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax) ∧
      ((Q.graph.n : ℝ) ≤ CP * G.n ∧ (Q.graph.arcs.length : ℝ) ≤ CP * supportSize G ∧
        τ Q ≤ Aτ * G.n ^ Eτ ∧
        (τ Q : ℝ) ≤ CSe * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
          polylog (PCM.pcmScale CP p q G.n) (PCM.pcmScale CP p q G.n) kS) := by
    intro Q hQ a b c
    obtain ⟨r1, r2, r3⟩ := pcg_query S W BS kS CS1 CSe CP ε p q G.n (supportSize G) Q hCS1.le hCP.le
      hS1 hSe hQ hn2 hs a b c hWsc
    rw [← hAτ, ← hEτ] at r2
    exact ⟨⟨r1, r2⟩, a, b, r2, r3⟩
  have hL : ∀ md : Option ℕ, (inputWords G md).length = 3 + 3 * G.arcs.length :=
    fun md => HV.inputWords_length G md
  have hcs := HV.capsum_le G p q hpoly
  have hplog0 : 0 ≤ polylog G.n G.arcs.length kP := PCM.pcm_polylog_nonneg _ _ _
  cases mode with
  | none =>
    obtain ⟨time1, tr1, out1, hr1, hout1, hfv1, ht1, hl1, hq1, hc1⟩ :=
      hRun G 0 hG (by omega) hpoly W (hWB BP (by omega)) O hO
    rw [hL] at ht1
    obtain ⟨time2, tr2, out2, hr2, hout2, hfv2, ht2, hl2, hq2, hc2⟩ :=
      hRun G.reverse 0 (HV.rev_valid hG) (by rw [HV.rev_n]; omega) (HV.rev_poly hpoly) W
        (by rw [HV.rev_n]; exact hWB BP (by omega)) O hO
    rw [HV.inputWords_length, HV.rev_n, HV.rev_len, supportSize_reverse] at ht2
    rw [HV.rev_n, HV.rev_len, supportSize_reverse] at hfv2
    rw [HV.rev_n, HV.rev_len] at hl2
    have hv1 := pcg_trace_valid P O hr1
    have hv2 := pcg_trace_valid P O hr2
    have hall : ∀ Q ∈ tr1 ++ tr2, (HV.PCA.pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax) ∧
        ((Q.graph.n : ℝ) ≤ CP * G.n ∧ (Q.graph.arcs.length : ℝ) ≤ CP * supportSize G ∧
          τ Q ≤ Aτ * G.n ^ Eτ ∧
          (τ Q : ℝ) ≤ CSe * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
            polylog (PCM.pcmScale CP p q G.n) (PCM.pcmScale CP p q G.n) kS) := by
      intro Q hQm
      rcases List.mem_append.mp hQm with hQm | hQm
      · exact hQgen Q (hv1 Q hQm) (hq1 Q hQm).1 (hq1 Q hQm).2 (hc1 Q hQm)
      · have b := (hq2 Q hQm).2
        rw [supportSize_reverse] at b
        exact hQgen Q (hv2 Q hQm) (hq2 Q hQm).1 b (hc2 Q hQm)
    have hN := HV.wb_Ntot G CP kP time1 time2 ht1 ht2
    have hNp := HV.wb_Ntot_poly G hG CP hCP kP _ hN
    have hNn := HV.wb_N_nat G hG p hpoly.1 CP hCP kP _ hNp
    rw [← hA0, ← hD0] at hNn
    obtain ⟨hW3, hwd⟩ := hword G.n W (by omega) (hWB B1 (by omega))
    have hbig0 := pcg_big A0 Aτ D0 Eτ p q _ τmax _ G.n (by omega) hNn le_rfl hcs
    obtain ⟨t, ht, hplain⟩ := pcg_global_plain (O := O) hW3 S hPS τ τmax P hPg G hG time1 time2
      tr1 tr2 out1 out2 hr1 hr2 hout1 hout2 (fun Q hQ => (hall Q hQ).1) (le_trans hbig0 hwd)
    refine ⟨t + 1 + (3 + 3 * G.arcs.length) + G.n, ?_, hplain⟩
    refine pcg_mode_bound S CP CSe CQ C' ε hCP.le kP kS Aτ Eτ p q hfin G.n G.arcs.length
      (supportSize G) (PCM.pcmScale CP p q G.n) (tr1 ++ tr2) τ t _ hn2 hns hpoly.1 hsc
      (fun Q hQ => (hall Q hQ).2) ?_ ?_ (htime G hG hpoly time1 time2 ht1 ht2) ht
    · rw [HV.flowVolume_append]; push_cast
      have : 0 ≤ CP * (supportSize G : ℝ) * Real.sqrt G.n * polylog G.n G.arcs.length kP := by
        positivity
      linarith
    · rw [List.length_append]; push_cast; linarith
  | some r =>
    obtain ⟨time1, tr1, out1, hr1, hout1, hfv1, ht1, hl1, hq1, hc1⟩ :=
      hRun G r hG hmode hpoly W (hWB BP (by omega)) O hO
    rw [hL] at ht1
    have ht0 : ((0 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
        CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
          polylog G.n G.arcs.length kP :=
      le_trans (by exact_mod_cast (by omega)) ht1
    have hv1 := pcg_trace_valid P O hr1
    have hall : ∀ Q ∈ tr1, (HV.PCA.pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax) ∧
        ((Q.graph.n : ℝ) ≤ CP * G.n ∧ (Q.graph.arcs.length : ℝ) ≤ CP * supportSize G ∧
          τ Q ≤ Aτ * G.n ^ Eτ ∧
          (τ Q : ℝ) ≤ CSe * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
            polylog (PCM.pcmScale CP p q G.n) (PCM.pcmScale CP p q G.n) kS) :=
      fun Q hQm => hQgen Q (hv1 Q hQm) (hq1 Q hQm).1 (hq1 Q hQm).2 (hc1 Q hQm)
    have hN := HV.wb_Ntot G CP kP time1 0 ht1 ht0
    have hNp := HV.wb_Ntot_poly G hG CP hCP kP _ hN
    have hNn := HV.wb_N_nat G hG p hpoly.1 CP hCP kP _ hNp
    rw [← hA0, ← hD0] at hNn
    obtain ⟨hW3, hwd⟩ := hword G.n W (by omega) (hWB B1 (by omega))
    have hbig0 := pcg_big A0 Aτ D0 Eτ p q _ τmax 0 G.n (by omega) hNn le_rfl (Nat.zero_le _)
    obtain ⟨t, ht, hplain⟩ := pcg_rooted_plain (O := O) hW3 S hPS τ τmax P hPg G r hmode time1
      tr1 out1 hr1 hout1 (fun Q hQ => (hall Q hQ).1) (by
        have := le_trans hbig0 hwd; simp only [Nat.add_zero] at this; omega)
    refine ⟨t + 1 + (3 + 3 * G.arcs.length) + G.n, ?_, hplain⟩
    refine pcg_mode_bound S CP CSe CQ C' ε hCP.le kP kS Aτ Eτ p q hfin G.n G.arcs.length
      (supportSize G) (PCM.pcmScale CP p q G.n) tr1 τ t _ hn2 hns hpoly.1 hsc
      (fun Q hQ => (hall Q hQ).2) ?_ ?_ (htime G hG hpoly time1 0 ht1 ht0) ht
    · have : 0 ≤ CP * (supportSize G : ℝ) * Real.sqrt G.n * polylog G.n G.arcs.length kP := by
        positivity
      linarith
    · have : 0 ≤ CP * Real.sqrt G.n * polylog G.n G.arcs.length kP := by positivity
      linarith

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PC.PCF

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SP.SPG

theorem pcf_log2_le (n : ℕ) : Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · exact le_of_lt (Nat.log_lt_self 2 (by omega))

theorem pcf_ceilLog_le (n : ℕ) (hn : 1 ≤ n) : ceilLog₂ n ≤ n := by
  unfold ceilLog₂
  have h1 := pcf_log2_le n
  split_ifs with h
  · omega
  ·
    have : Nat.log2 n < n := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_lt_self 2 (by omega)
    omega

theorem pcf_testD_le (n : ℕ) (hn : 1 ≤ n) : testD n n ≤ 48 * n ^ 3 := by
  unfold testD terminalCoefficient
  have h := pcf_ceilLog_le n hn
  have h2 : 3 + ceilLog₂ n ≤ 4 * n := by omega
  calc 3 * n * (4 * n * (3 + ceilLog₂ n)) ≤ 3 * n * (4 * n * (4 * n)) := by gcongr
    _ = 48 * n ^ 3 := by ring

theorem pcf_capB_le (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (p q : ℕ)
    (hP : PrepOK G r Gp) (hpoly : G.polynomial p q) (hn : 2 ≤ G.n) :
    capB Gp ≤ 64 * G.n ^ (p + q + 6) := by
  obtain ⟨hn', -, -, -, -, ht⟩ := spg_prep_facts G r Gp p q hP hpoly
  unfold capB
  rw [hn']
  have hT := pcf_testD_le G.n (by omega)
  set N := G.n with hN
  set t := tcap Gp
  have hNp : 1 ≤ N ^ (p + q) := Nat.one_le_pow _ _ (by omega)
  have e1 : testD N N * t ≤ 48 * N ^ 3 * N ^ (p + q) := Nat.mul_le_mul hT ht
  have e2 : 4 * (N + 1) * (t + 1) ≤ 4 * (2 * N) * (2 * N ^ (p + q)) := by
    apply Nat.mul_le_mul; · omega
    · omega
  have e3 : N ^ 3 * N ^ (p + q) = N ^ (p + q + 3) := by ring
  have e4 : N * N ^ (p + q) ≤ N ^ (p + q + 3) := by
    have : N * N ^ (p + q) = N ^ (p + q + 1) := by ring
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have e5 : N ^ (p + q + 3) ≤ N ^ (p + q + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have e6 : 4 * (2 * N) * (2 * N ^ (p + q)) = 16 * (N * N ^ (p + q)) := by ring
  have e7 : 48 * N ^ 3 * N ^ (p + q) = 48 * (N ^ 3 * N ^ (p + q)) := by ring
  rw [e6] at e2; rw [e7, e3] at e1
  omega

end ChenCapacityTerminals.Exact.PC.PCF


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PC.PCF

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SP.SPG

theorem pcf_mono (c x t : ℝ) (h : t ≤ c * x) (hx : 0 ≤ x) : t ≤ (c + 64) * x := by
  nlinarith

theorem pcf_spg_cap (hImpl : ∀ (PT : List TrulySubcubicAPSP.Instr) (C : ℝ), 0 < C → ImplOK2 PT C) (hPC : PrepCorrect) (hZC : ZeroCorrect)
    (hSC : SchedCorrect) (hSV : SchedValid) (hCnt : SchedCount)
    (hterm :
      ∃ C : ℝ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ TerminalTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
          TerminalParameters G r d L b t →
          (∃ c, LegalConstruction G.network r d L b t c) ∧
          ∀ c, LegalConstruction G.network r d L b t c →
            TerminalShape C G.network r d L b t c)
    (horacle : ∃ O, LawfulWordOracle O) :
    ∃ P : WordProgram, RootedHeadlineCap P := by
  obtain ⟨C0, PT, hC0, hTT, hsh⟩ := hterm
  obtain ⟨spP, cI, wB, hI⟩ := hImpl PT C0 hC0
  refine ⟨spP, horacle, fun p q => ?_⟩
  obtain ⟨B1, C1, k1, hB1, hC1, hT⟩ := hTT 2 (p + q) (p + q + 3)
  obtain ⟨K, hK, hcnt⟩ := hCnt C0 hC0
  set A : ℝ := 2 * q + 4 with hA
  set D0 := ⌈C1⌉₊ * 2 * 4 ^ k1 with hD0
  set E := p + q + 3 + 2 * k1 with hE
  set B := B1 + wB + (20 * (Nat.log2 (wB * (D0 + 6)) + 1 + E) + 4) with hB
  set Ct : ℝ := ((cI : ℝ) + 64) * (2 * (2 * q + 7) + 128 * K * A + 16 * K * A + spgC5 K C1 k1 q) + 5 with hCtdef
  have hA0 : 0 ≤ A := by positivity
  have hC5 : 0 ≤ spgC5 K C1 k1 q := by unfold spgC5; positivity
  have hCt : 0 ≤ Ct := by positivity
  have hCt64 : (64 : ℝ) ≤ Ct := by
    rw [hCtdef]
    have h0 : (0 : ℝ) ≤ cI := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hKA : 0 ≤ K * A := mul_nonneg hK.le hA0
    have h14 : (14 : ℝ) ≤ 2 * (2 * q + 7) + 128 * K * A + 16 * K * A + spgC5 K C1 k1 q := by
      nlinarith
    nlinarith
  clear_value Ct
  have hKA0 : 0 ≤ K * A := mul_nonneg hK.le hA0
  refine ⟨B, Ct + 128 * K * A + 16 * K * A + 5, k1 + 5, by omega, by positivity, ?_⟩
  intro G r hG hr hpoly W hW O hO
  have hn2 : 2 ≤ G.n := hG.1
  set Gp := prepG G r with hGp
  set Mz' := min (msz Gp) (G.n + G.n ^ 2) with hMz'
  set T := spgT C1 k1 Mz' with hTdef
  have hTm : Monotone T := spgT_mono C1 hC1 k1 Mz'
  have hWB : B * (Nat.log2 G.n + 1) ≤ W := hW
  have hBle : B ≤ B * (Nat.log2 G.n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hwB : wB ≤ W := by omega
  have hW1 : B1 * (Nat.log2 G.n + 1) ≤ W :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hWB

  have hword : (wB * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) := by
    have hTn : T G.n ≤ D0 * G.n ^ (3 + 2 * k1) + 1 := spgT_nat C1 hC1 k1 Mz' G.n (by omega) (min_le_right _ _)
    have hnE : 1 ≤ G.n ^ E := Nat.one_le_pow _ _ (by omega)
    have h1 : G.n ≤ G.n ^ E := Nat.le_self_pow (by omega) _
    have h2 : G.arcs.length ≤ G.n ^ E :=
      le_trans hpoly.1 (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : tcap G ≤ G.n ^ E := by
      have := spg_tcap_le G p q hpoly
      have h4 : G.arcs.length * G.n ^ q ≤ G.n ^ (p + q) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ hpoly.1
      exact le_trans this (le_trans h4 (Nat.pow_le_pow_right (by omega) (by omega)))
    have h5 : G.n ^ (3 + 2 * k1) ≤ G.n ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : D0 * G.n ^ (3 + 2 * k1) ≤ D0 * G.n ^ E := Nat.mul_le_mul_left _ h5
    apply spg_word wB (D0 + 6) E G.n _ W B (by omega) _ (by rw [hB]; omega) hWB
    have : (D0 + 6) * G.n ^ E = D0 * G.n ^ E + 6 * G.n ^ E := by ring
    omega

  have hreach : reachSet G r = Finset.range G.n →
      PrepOK G r Gp ∧ Mz' = msz Gp ∧
      (∀ i ≤ nScales Gp, ∀ d, 1 ≤ d → d ≤ G.n →
        ∃ time : ℕ, (time : ℝ) ≤ C1 * d * (msz Gp : ℝ) * (Real.log (2 + (msz Gp : ℝ))) ^ k1 ∧
          TerminalRun PT W time Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d)) := by
    intro hre
    have hP := hPC G r hG hr hre
    refine ⟨hP, min_eq_left (spg_prep_facts G r Gp p q hP hpoly).2.2.1, ?_⟩
    intro i hi d hd1 hdn
    exact spg_runs PT p q B1 k1 C1 hT G r Gp hG hr hP hpoly W hW1 i hi d hd1 hdn
  have hbbH : reachSet G r = Finset.range G.n → ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m := by
    intro hre i hi d hd1 hdn
    obtain ⟨-, hMe, hrun⟩ := hreach hre
    obtain ⟨time, htb, ticks, m, c, hex, -, -, -, htime⟩ := hrun i hi d hd1 hdn
    refine ⟨ticks, m, ?_, hex⟩
    have h1 : ticks ≤ time := by omega
    have h2 : (time : ℝ) ≤ (T d : ℝ) := by
      rw [hTdef, hMe]; unfold spgT
      exact le_trans htb (Nat.le_ceil _)
    exact_mod_cast le_trans (by exact_mod_cast h1 : (ticks : ℝ) ≤ time) h2
  have htf : reachSet G r = Finset.range G.n → TfOK Gp r C0 (tfOf PT W Gp r) := by
    intro hre
    obtain ⟨hP, -, hrun⟩ := hreach hre
    refine spg_tfok PT W C0 G Gp r hP hG hr (fun L d hp => (hsh Gp r d L _ _ hp).2) ?_
    intro i hi d hd1 hdn
    obtain ⟨time, -, h⟩ := hrun i hi d hd1 (by rw [← hP.1]; exact hdn)
    exact ⟨time, h⟩
  obtain ⟨time, out, hrun, hout1, hshore, htime⟩ :=
    hI G r W T O hG hr hO hTm hwB hword hbbH htf
  set tr := finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r with htr
  set ℓ := Real.log (2 + (G.n : ℝ) + G.arcs.length) with hℓ
  set σ := Real.sqrt G.n with hσ
  set s : ℝ := (supportSize G : ℝ) with hs
  set k := k1 + 5 with hk
  have hℓ1 : 1 ≤ ℓ := spg_ell_ge _ _ hn2
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ G.n by omega))
  have hsn : (G.n : ℝ) ≤ s := by rw [hs]; exact_mod_cast spg_n_le_supp G
  have hn2' : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
  have hm0 : (0 : ℝ) ≤ G.arcs.length := Nat.cast_nonneg _
  have hℓk : 1 ≤ ℓ ^ k := one_le_pow₀ hℓ1

  have hterms : (flowVolume tr : ℝ) ≤ 128 * K * A * s * σ * ℓ ^ k ∧
      (tr.length : ℝ) ≤ 16 * K * A * σ * ℓ ^ k ∧
      (((if reachSet G r = Finset.range G.n then
          (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
          (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
            bbCost (T p.2) (msz (prepG G r))).sum)
         else 0 : ℕ) : ℝ) ≤ spgC5 K C1 k1 q * s * σ * ℓ ^ k) ∧
      (∀ Q ∈ tr, Q.graph.n ≤ 3 * G.n + 4 ∧ Q.graph.arcs.length ≤ 3 * supportSize G) ∧
      (∀ Q ∈ tr, ∀ e ∈ Q.graph.arcs, e.capacity ≤ 64 * G.n ^ (p + q + 6)) := by
    by_cases hre : reachSet G r = Finset.range G.n
    · obtain ⟨hP, hMe, -⟩ := hreach hre
      have htrE : tr = (schedAll O (tfOf PT W Gp r) Gp r).trace := by
        rw [htr]; unfold finalTrace; rw [if_pos hre]
      obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hcnt O G r Gp _ hO hG hr hP (htf hre)
      have hV := (hSV O G r Gp C0 _ hO hG hr hP (htf hre)).1
      obtain ⟨b1, b2, b3⟩ := spg_reach_bounds K C1 hK hC1 k1 p q G Gp r hG hP hpoly
        (schedAll O (tfOf PT W Gp r) Gp r).trace (schedAll O (tfOf PT W Gp r) Gp r).stg
        (schedAll O (tfOf PT W Gp r) Gp r).bb hc1 hc2 hc3 (fun p hp => (hc4 p hp).2.2) hc5
        (fun Q hQ => ⟨(hV Q hQ).2.1, (hV Q hQ).2.2.1⟩)
      have hMs := (spg_prep_facts G r Gp p q hP hpoly).2.1
      refine ⟨by rw [htrE]; exact b2, by rw [htrE]; exact b1, ?_, ?_, ?_⟩
      · rw [if_pos hre, hTdef, hMe]; exact b3
      · intro Q hQ
        rw [htrE] at hQ
        have := hV Q hQ
        exact ⟨this.2.1, by have := this.2.2.1; omega⟩
      · intro Q hQ e he
        rw [htrE] at hQ
        exact le_trans ((hV Q hQ).2.2.2 e he) (pcf_capB_le G r Gp p q hP hpoly hn2)
    · have htrE : tr = [] := by rw [htr]; unfold finalTrace; rw [if_neg hre]
      rw [htrE, if_neg hre]
      refine ⟨?_, ?_, ?_, by simp, by simp⟩
      · simp only [flowVolume, List.map_nil, List.sum_nil, Nat.cast_zero]; positivity
      · simp only [List.length_nil, Nat.cast_zero]; positivity
      · simp only [Nat.cast_zero]
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        positivity
  obtain ⟨hF, hL, hBr, hQ, hCap⟩ := hterms
  have hX1 := spg_X1 G p q k hG hpoly (by omega)
  refine ⟨time, tr, out, hrun, ⟨hout1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show OptimalRoot G.network r (wordShore out (inputWords G (some r)).length G.n)
    rw [hshore]
    unfold finalShore
    by_cases hre : reachSet G r = Finset.range G.n
    · rw [if_pos hre]
      exact hSC O G r Gp C0 _ hO hG hr (hreach hre).1 (htf hre)
    · rw [if_neg hre]; exact hZC G r hG hr hre
  ·
    unfold polylog
    have h := spg_fin_flow (flowVolume tr : ℝ) (128 * K * A) s σ (ℓ ^ k)
      (Ct + 128 * K * A + 16 * K * A + 5) hF (by linarith) (by positivity)
    exact h
  ·
    unfold polylog
    have hl : (inputWords G (some r)).length = 3 + 3 * G.arcs.length := by
      simp [inputWords, arcWords, List.length_flatMap]; ring
    have ht : (time : ℝ) ≤ (cI : ℝ) * ((((G.n + G.arcs.length + 1) *
          (Nat.size (G.n + G.arcs.length + tcap G) + 2) : ℕ) : ℝ) + flowVolume tr + tr.length +
          (((if reachSet G r = Finset.range G.n then
            (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
            (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
              bbCost (T p.2) (msz (prepG G r))).sum)
           else 0 : ℕ) : ℝ))) := by exact_mod_cast htime
    have hcast : ((time + (inputWords G (some r)).length + G.n : ℕ) : ℝ) =
        (time : ℝ) + ((inputWords G (some r)).length : ℝ) + (G.n : ℝ) := by push_cast; ring
    rw [hcast]
    rw [hCtdef]
    have ht' := pcf_mono _ _ _ ht (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    exact spg_fin_time ((cI : ℝ) + 64) (by positivity) _ _ _ _ _ _ _ _ _ _ _ K A _ (q : ℝ) ht' hX1 hF hL hBr
      (by rw [hl]; push_cast; ring) hn2' hm0 hσ1 hsn hℓk hK.le hA0 hC5 (Nat.cast_nonneg _)
  ·
    unfold polylog
    have h := spg_fin_len (tr.length : ℝ) (16 * K * A) σ (ℓ ^ k)
      (Ct + 128 * K * A + 16 * K * A + 5) hL (by linarith) (by positivity)
    exact h
  ·
    intro Q hQm
    obtain ⟨h1, h2⟩ := hQ Q hQm
    have hC5' : (5 : ℝ) ≤ Ct + 128 * K * A + 16 * K * A + 5 := by
      have : 0 ≤ 128 * K * A + 16 * K * A := by positivity
      linarith
    have hq1 : (Q.graph.n : ℝ) ≤ 3 * G.n + 4 := by exact_mod_cast h1
    have hq2 : (Q.graph.arcs.length : ℝ) ≤ 3 * s := by rw [hs]; exact_mod_cast h2
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    constructor
    · have : (Q.graph.n : ℝ) ≤ 5 * G.n := by linarith
      exact le_trans this (mul_le_mul_of_nonneg_right hC5' (by positivity))
    · have : (Q.graph.arcs.length : ℝ) ≤ 5 * s := by linarith
      exact le_trans this (mul_le_mul_of_nonneg_right hC5' hs0)

  ·
    intro Q hQm e he
    have h1 : (e.capacity : ℝ) ≤ 64 * (G.n : ℝ) ^ (p + q + 6) := by exact_mod_cast hCap Q hQm e he
    have hKA : 0 ≤ 128 * K * A + 16 * K * A := by positivity
    have hpow : (0 : ℝ) ≤ (G.n : ℝ) ^ (p + q + 6) := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hpow)

end ChenCapacityTerminals.Exact.PC.PCF


end

section
set_option autoImplicit false

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI

theorem pcf_final
    (hterm :
      ∃ C : ℝ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ TerminalTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
          TerminalParameters G r d L b t →
          (∃ c, LegalConstruction G.network r d L b t c) ∧
          ∀ c, LegalConstruction G.network r d L b t c →
            TerminalShape C G.network r d L b t c)
    (horacle : ∃ O, LawfulWordOracle O) :
    ∃ P : WordProgram, PC.RootedHeadlineCap P := by
  have pP : PackProj := SPK.spk_proj_final
  have pC : PackCount := SPK.spk_count_final
  have tS : TestSound := SPK.spk_tsound_final
  have tC : TestComplete := SPK.spk_tcomplete_final
  have tV : TestValid := SPK.spk_tvalid_final
  have bV : BatchValid := SPB.spb_valid_final pP pC
  have bC : BatchCover := SPB.spb_cover_final pP pC
  have bN : BatchCount := SPB.spb_count_final pP pC
  have bW : BatchNodesWF := SPB.spb_nodes_final pP pC
  have hPC : PrepCorrect := SPP.spp_prep_final
  have hZC : ZeroCorrect := SPP.spp_zero_final
  have hSC : SchedCorrect := SPC.spc_correct_final tS tC tV bV bC
  have hSV : SchedValid := SPC.spc_valid_final tS tV bV
  have hCnt : SchedCount := SPN.spn_count_final tS bN
  refine PC.PCF.pcf_spg_cap (fun PT C hC => ?_) hPC hZC hSC hSV hCnt hterm horacle
  exact SPM.spm_final2 PT prepProg
    (SPS.scaleProg (bbPhase (SPV.bbCall PT)) SPQ.probeProg SPT.rootProg SPT.testProg
      (batchProg SPX.blockProg)) SPQ.finProg spr_final
    (SPS.sps_final PT _ _ _ _ _ (spw_final PT _ (SPV.spv_final_c PT)) SPQ.spq_probe_final'
      SPT.spt_root_final SPT.spt_test_final (spl_final SPX.blockProg SPX.spx_final bW bV) tS hPC)
    SPQ.spq_fin_final hCnt hSV hPC C hC


end


