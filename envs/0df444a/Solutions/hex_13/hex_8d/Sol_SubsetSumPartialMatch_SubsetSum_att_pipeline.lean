-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.att_pipeline
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:43:18.689909+00:00
-- url     : https://prove2.me/submissions/076a65fc-3264-4a7a-b3fc-c890c2fa53dd

import Mathlib
import Definitions.hex_17.hex_65.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_C


/-! PIPE part I: the whole program. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def TOP (E Q : Program) : Block := (FRONT E).seq (Block.ite 1 (MID Q) NOSOL)

theorem TOP_noRand (E Q : Program) : (TOP E Q).NoRand :=
  (FRONT_noRand E).seq ((MID_noRand Q).ite NOSOL_noRand)

theorem abort_of_cells {qmE : ℕ → ℤ} {oE : List ℤ} (hout : outputOf ⟨0, qmE, 0, 0⟩ = oE)
    (h0 : qmE 0 = 1) (h1 : qmE 1 = -1) : oE = abortWords := by
  obtain ⟨hl, hc⟩ := outputOf_cells hout
  rw [h0] at hl
  have hl' : oE.length = 1 := by simpa using hl.symm
  have := hc 0 (by omega)
  rw [h1] at this
  match oE, hl' with
  | [a], _ => simp at this; simp [abortWords, this]

theorem cells_of_abort {qmE : ℕ → ℤ} {oE : List ℤ} (hout : outputOf ⟨0, qmE, 0, 0⟩ = oE)
    (h : oE = abortWords) : qmE 0 = 1 ∧ qmE 1 = -1 := by
  obtain ⟨hl, hc⟩ := outputOf_cells hout
  subst h
  have h1 := hc 0 (by simp [abortWords])
  simp [abortWords] at hl h1
  exact ⟨by omega, h1⟩

theorem spec_TOP_gen (ω : ℕ → Bool) (E Q : Program) (hE : Deterministic E) (inp oE : List ℤ)
    (hL : 2 ≤ inp.length) (V NE : ℕ) (hV : ∀ i, wordLen (initMem inp i) ≤ V)
    (ho : Outputs E blankTape inp oE) (hc : CostWithin E blankTape inp NE) (n : ℕ)
    (h1 : initMem inp 1 = n) (hnK : n + 13 ≤ 32 * inp.length + 32) (X : List ℤ) (CC : ℕ)
    (hC : ∀ qmE : ℕ → ℤ, outputOf ⟨0, qmE, 0, 0⟩ = oE →
      (∀ a, wordLen (qmE a) ≤ wordLen (initMem inp a) + NE) → 0 < n → oE ≠ abortWords →
      ∀ c, MGood (32 * inp.length + 32) n qmE c → c.mem 16 = qmE 0 →
      Spec ω (CONT Q) (fun c' => c' = c)
        (fun _ c' => outputOf c' = X ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + CC))
    (hX : 0 < n → oE = abortWords → X = noSolutionWords) (hn0 : n = 0 → X = noSolutionWords) :
    Spec ω (TOP E Q) (fun c => c.mem = initMem inp)
      (fun c c' => outputOf c' = X ∧
        c'.cost ≤ c.cost + frontCost inp.length (wordLen ((32 * inp.length + 32 : ℕ) : ℤ)) V NE + 40 +
          wordLen ((32 * inp.length + 32 : ℕ) : ℤ) + midOver (wordLen ((32 * inp.length + 32 : ℕ) : ℤ))
            (wordLen ((32 * inp.length + 32 : ℕ) : ℤ) + NE) (V + NE) + CC) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * inp.length + 32 := ⟨_, rfl⟩
  rw [← hK] at hnK hC ⊢
  refine Spec.of_forall fun c₀ _ hc₀ => ?_
  refine (show Spec ω (TOP E Q) (fun c => c = c₀) (fun _ c' => outputOf c' = X ∧
      c'.cost ≤ c₀.cost + frontCost inp.length (wordLen (K : ℤ)) V NE + 40 + wordLen (K : ℤ) +
        midOver (wordLen (K : ℤ)) (wordLen (K : ℤ) + NE) (V + NE) + CC) from ?_).conseq
    (fun _ _ h => h) (fun c c' _ _ h hp => by rw [h]; exact hp)
  refine spec_seq' ((spec_front ω E hE inp oE hL V NE hV ho hc).conseq (pre' := fun c => c = c₀)
    (fun c _ h => by rw [h]; exact hc₀) (fun c c' _ _ h hp => by rw [h] at hp; exact hp)) ?_
  refine Spec.of_forall fun c₁ _ ⟨⟨f0, f4, f1, ⟨qmE, hq1, houtE, hwlE⟩, fz⟩, fco, fcost⟩ => ?_
  rw [← hK] at f0 hq1 fz
  replace fcost : c₁.cost ≤ c₀.cost + frontCost inp.length (wordLen (K : ℤ)) V NE := by
    rw [hK]; exact fcost
  have hK32 : 32 ≤ K := by omega
  have hDK : wordLen ((n : ℕ) : ℤ) ≤ wordLen (K : ℤ) := wl_nat_le (by omega)
  have a1 := a6 (d := 1) (by norm_num)
  have G₁ : MGood K n qmE c₁ := ⟨f0, f4, by rw [f1, h1], hq1, fz 2 (by omega) (by omega),
    fz 3 (by omega) (by omega)⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine spec_ite_neg (by rw [f1, h1, hn]; simp) ?_
    refine (spec_NOSOL_at ω _ _ le_rfl).conseq (fun _ _ h => h) ?_
    rintro _ c' _ _ _ ⟨o1, o2, o3⟩
    refine ⟨by rw [hn0 hn]; exact o1, ?_⟩
    simp only [Config.tick_cost, testCost, f1, h1, hn, Nat.cast_zero, wordLen_zero] at o3 ⊢
    omega
  · refine spec_ite_pos (by rw [f1, h1]; exact_mod_cast hn) ?_
    have hW0 : wordLen (qmE 0) ≤ wordLen (K : ℤ) + NE := by
      have := hwlE 0
      have : wordLen ((inp.length : ℕ) : ℤ) ≤ wordLen (K : ℤ) := wl_nat_le (by omega)
      simp only [initMem] at *; omega
    have hW1 : wordLen (qmE 1) ≤ V + NE := by have := hwlE 1; have := hV 1; omega
    have hM := spec_MID_gen ω Q K n hK32 qmE (wordLen (K : ℤ) + NE) (V + NE) hW0 hW1 X CC
      (fun hna c hg h16 => hC qmE houtE hwlE hn (fun e => hna (cells_of_abort houtE e)) c hg h16)
      (fun ⟨a, b⟩ => hX hn (abort_of_cells houtE a b)) (c₁.tick (testCost 1 c₁)) (MGood_tick G₁ _)
    refine hM.conseq (fun _ _ h => h) ?_
    rintro _ c' _ _ _ ⟨o1, o2, o3⟩
    refine ⟨o1, ?_⟩
    simp only [Config.tick_cost, testCost, f1, h1] at o3
    omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part J: cost arithmetic. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem tot_bound (n W NE NQ m D E2 WoE : ℕ) (hL : n + 5 ≤ W) (hD1 : 1 ≤ D) (hDW : D ≤ 65 * W)
    (hWoE : WoE ≤ NE + W + m) :
    frontCost (n + 5) D (W + D + 1) NE + 40 + D + midOver D (D + NE) (W + D + 1 + NE) +
      contCost m (D + E2) WoE (D + NE) D NQ n ≤
      1000000 * ((n + 1) * (NE + NQ + W + m + 1) * (D + E2)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = NE + NQ + W + m + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = D + E2 := ⟨_, rfl⟩
  rw [← hG, ← hΛ]
  obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * G * Λ := ⟨_, rfl⟩
  rw [← hP]
  have hG1 : 1 ≤ G := by omega
  have hΛ1 : 1 ≤ Λ := by omega
  have b : ∀ a b c : ℕ, a ≤ n + 1 → b ≤ G → c ≤ Λ → a * b * c ≤ P := fun a b c ha hb hc => by
    rw [hP]; exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have p1 := b 1 1 1 (by omega) hG1 hΛ1
  have pnD := b n 1 D (by omega) hG1 (by omega)
  have pnW := b n W 1 (by omega) (by omega) hΛ1
  have pnNE := b n NE 1 (by omega) (by omega) hΛ1
  have pnNQ := b n NQ 1 (by omega) (by omega) hΛ1
  have pnm := b n m 1 (by omega) (by omega) hΛ1
  have pn := b n 1 1 (by omega) hG1 hΛ1
  have pD := b 1 1 D (by omega) hG1 (by omega)
  have pW := b 1 W 1 (by omega) (by omega) hΛ1
  have pNE := b 1 NE 1 (by omega) (by omega) hΛ1
  have pNQ := b 1 NQ 1 (by omega) (by omega) hΛ1
  have pm := b 1 m 1 (by omega) (by omega) hΛ1
  have pΛ := b 1 1 Λ (by omega) hG1 le_rfl
  have pDNE := b 1 NE D (by omega) (by omega) (by omega)
  have pDNQ := b 1 NQ D (by omega) (by omega) (by omega)
  have pDW := b 1 W D (by omega) (by omega) (by omega)
  have pmΛ := b 1 m Λ (by omega) (by omega) le_rfl
  have pnΛ := b n 1 Λ (by omega) hG1 le_rfl
  have pNQΛ := b 1 NQ Λ (by omega) (by omega) le_rfl
  have pWΛ := b 1 W Λ (by omega) (by omega) le_rfl
  have pNEΛ := b 1 NE Λ (by omega) (by omega) le_rfl
  have hDD : D * D ≤ 65 * (W * D) := by
    have := Nat.mul_le_mul_right D hDW; linarith
  have hnWoE : n * WoE ≤ n * (NE + W + m) := Nat.mul_le_mul_left n hWoE
  have hDΛ : D ≤ Λ := by omega
  unfold frontCost inCost midOver contCost copyCost headCost outCost
  nlinarith

theorem wl_le_logb (x : ℕ) (y : ℝ) (hx : 1 ≤ x) (hxy : (x : ℝ) ≤ y) :
    (wordLen (x : ℤ) : ℝ) ≤ Real.logb 2 y + 2 := by
  have hs : Nat.size x ≤ Nat.log 2 x + 1 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) x)
  have hp : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hl : (Nat.log 2 x : ℝ) ≤ Real.logb 2 y := by
    have h1 : ((2 : ℝ) ^ Nat.log 2 x) ≤ y := le_trans (by exact_mod_cast hp) hxy
    have h2 : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 x) ≤ Real.logb 2 y :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have : wordLen (x : ℤ) = Nat.size x + 1 := by simp [wordLen]
  rw [this]; push_cast
  have : (Nat.size x : ℝ) ≤ Nat.log 2 x + 1 := by exact_mod_cast hs
  linarith

theorem length_le_wordsLen (l : List ℤ) : l.length ≤ wordsLen l := by
  induction l with
  | nil => simp [wordsLen]
  | cons a l ih =>
    have : 1 ≤ wordLen a := by unfold wordLen; omega
    simp only [wordsLen, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem wl_le_self (x : ℕ) : wordLen (x : ℤ) ≤ x + 1 := by
  have : Nat.size x ≤ x := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  simp [wordLen]; omega

/-- The real-valued cost bound. -/
theorem real_bound (n W NE NQ m D E2 : ℕ) (TE TQ : ℝ) (hNE : (NE : ℝ) ≤ TE) (hNQ : (NQ : ℝ) ≤ TQ)
    (hD : (D : ℝ) ≤ Real.logb 2 (TE + TQ + W + m + 2) + 7)
    (hE2 : (E2 : ℝ) ≤ Real.logb 2 (TE + TQ + W + m + 2) + 4)
    (T : ℕ) (hT : T ≤ 1000000 * ((n + 1) * (NE + NQ + W + m + 1) * (D + E2))) :
    (T : ℝ) ≤ 11000000 * ((n : ℝ) + 1) * (TE + TQ + W + m + 1) *
      (Real.logb 2 (TE + TQ + W + m + 2) + 1) := by
  have hT' : (T : ℝ) ≤ 1000000 * (((n : ℝ) + 1) * ((NE : ℝ) + NQ + W + m + 1) * ((D : ℝ) + E2)) := by
    exact_mod_cast hT
  have hNE0 : (0 : ℝ) ≤ NE := Nat.cast_nonneg _
  have hNQ0 : (0 : ℝ) ≤ NQ := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.logb 2 (TE + TQ + W + m + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) W; have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have h1 : ((NE : ℝ) + NQ + W + m + 1) ≤ TE + TQ + W + m + 1 := by linarith
  have h2 : ((D : ℝ) + E2) ≤ 11 * (Real.logb 2 (TE + TQ + W + m + 2) + 1) := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hG : (0 : ℝ) ≤ (NE : ℝ) + NQ + W + m + 1 := by positivity
  have hDE : (0 : ℝ) ≤ (D : ℝ) + E2 := by positivity
  calc (T : ℝ) ≤ 1000000 * (((n : ℝ) + 1) * ((NE : ℝ) + NQ + W + m + 1) * ((D : ℝ) + E2)) := hT'
    _ ≤ 1000000 * (((n : ℝ) + 1) * (TE + TQ + W + m + 1) *
        (11 * (Real.logb 2 (TE + TQ + W + m + 2) + 1))) := by
      have : (0 : ℝ) ≤ TE + TQ + W + m + 1 := by linarith
      gcongr
    _ = _ := by ring

end PIPE
end SubsetSumPartialMatch.SubsetSum


open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.PIPE

theorem solution (E Q : Program) (hE : Deterministic E) (hQ : Deterministic Q) :
    ∃ P : Program, Deterministic P ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (oE : List ℤ) (TE : ℝ),
        Outputs E blankTape (attWords z τ w α β) oE →
        CostWithin E blankTape (attWords z τ w α β) TE →
        ((oE = abortWords ∨ n = 0) →
          Outputs P blankTape (attWords z τ w α β) noSolutionWords ∧
          CostWithin P blankTape (attWords z τ w α β)
            (c * ((n : ℝ) + 1) * (TE + wordsLen (attWords z τ w α β) + oE.length + 1) *
              (Real.logb 2 (TE + wordsLen (attWords z τ w α β) + oE.length + 2) + 1))) ∧
        (oE ≠ abortWords → 0 < n → ∀ (oQ : List ℤ) (TQ : ℝ),
          Outputs Q blankTape oE oQ → CostWithin Q blankTape oE TQ →
          Outputs P blankTape (attWords z τ w α β)
              (if oQ.head? = some 1 then 1 :: (oQ.drop 1).take n else noSolutionWords) ∧
          CostWithin P blankTape (attWords z τ w α β)
            (c * ((n : ℝ) + 1) * (TE + TQ + wordsLen (attWords z τ w α β) + oE.length + 1) *
              (Real.logb 2 (TE + TQ + wordsLen (attWords z τ w α β) + oE.length + 2) + 1))) := by
  refine ⟨(TOP E Q).toProgram, (TOP_noRand E Q).toProgram, 11000000, by norm_num, ?_⟩
  intro n z τ w α β oE TE hoE hcE
  obtain ⟨inp, hinp⟩ : ∃ inp, inp = attWords z τ w α β := ⟨_, rfl⟩
  rw [← hinp] at hoE hcE ⊢
  have hlen : inp.length = n + 5 := by rw [hinp]; simp [attWords, instanceWords]
  have h1 : initMem inp 1 = n := by
    rw [hinp]; show (attWords z τ w α β).getD 0 0 = n; simp [attWords, instanceWords]
  obtain ⟨W, hW⟩ : ∃ W, W = wordsLen inp := ⟨_, rfl⟩
  rw [← hW]
  have hLW : inp.length ≤ W := hW ▸ length_le_wordsLen inp
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * inp.length + 32 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = wordLen (K : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = oE.length := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = wordLen ((m + 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hTE0 : 0 ≤ TE := by obtain ⟨t, _, h⟩ := hcE; exact le_trans (Nat.cast_nonneg _) h
  obtain ⟨NE, hNEd⟩ : ∃ NE, NE = ⌊TE⌋₊ := ⟨_, rfl⟩
  have hcE' : CostWithin E blankTape inp (NE : ℝ) := by
    obtain ⟨t, hh, h⟩ := hcE; exact ⟨t, hh, by rw [hNEd]; exact_mod_cast Nat.le_floor h⟩
  have hNE : (NE : ℝ) ≤ TE := by rw [hNEd]; exact Nat.floor_le hTE0
  have hV : ∀ i, wordLen (initMem inp i) ≤ W + D + 1 := by
    intro i; rcases i with _ | i
    · have := wl_nat_le (show inp.length ≤ K by omega)
      simp only [initMem]; rw [hD]; omega
    · have := wordLen_initMem_le inp (i + 1) (by omega); omega
  have hWoE : wordsLen oE ≤ NE + W + m := by
    have := wordsLen_output_le hoE hcE'; rw [← hW, ← hm] at this; exact_mod_cast this
  have hDW : D ≤ 65 * W := by have := wl_le_self K; omega
  have hD1 : 1 ≤ D := by rw [hD]; unfold wordLen; omega
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlog32 : Real.logb 2 32 = 5 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hDlog : ∀ TQ : ℝ, 0 ≤ TQ → (D : ℝ) ≤ Real.logb 2 (TE + TQ + W + m + 2) + 7 := by
    intro TQ hTQ
    have hKle : (K : ℝ) ≤ 32 * (TE + TQ + W + m + 2) := by
      have : (inp.length : ℝ) ≤ W := by exact_mod_cast hLW
      rw [hK]; push_cast; linarith
    have := wl_le_logb K _ (by omega) hKle
    rw [Real.logb_mul (by norm_num) (by linarith), hlog32] at this
    rw [hD]; linarith
  have hE2log : ∀ TQ : ℝ, 0 ≤ TQ → (E2 : ℝ) ≤ Real.logb 2 (TE + TQ + W + m + 2) + 4 := by
    intro TQ hTQ
    have hle : ((m + 3 : ℕ) : ℝ) ≤ 4 * (TE + TQ + W + m + 2) := by push_cast; linarith
    have := wl_le_logb (m + 3) _ (by omega) hle
    rw [Real.logb_mul (by norm_num) (by linarith), hlog4] at this
    rw [hE2]; linarith
  have hK32 : 32 ≤ K := by omega
  have hnK : n + 13 ≤ 32 * inp.length + 32 := by omega
  constructor
  · intro hab
    have hspec := spec_TOP_gen blankTape E Q hE inp oE (by omega) (W + D + 1) NE hV hoE hcE' n h1 hnK
      noSolutionWords 0
      (fun qmE _ _ hn hne => hab.elim (fun h => absurd h hne) (fun h => absurd h (by omega)))
      (fun _ _ => rfl) (fun _ => rfl)
    obtain ⟨c', _, ⟨hout, hcost⟩, hO, hCW⟩ := spec_toProgram hspec inp rfl
    refine ⟨hout ▸ hO, hCW.mono ?_⟩
    have h0c : (initConfig inp).cost = 0 := rfl
    rw [h0c, zero_add, ← hK, ← hD, hlen] at hcost
    have ht := tot_bound n W NE 0 m D E2 (wordsLen oE) (by omega) hD1 hDW hWoE
    have := real_bound n W NE 0 m D E2 TE 0 hNE (by simp) (hDlog 0 le_rfl) (hE2log 0 le_rfl)
      c'.cost (by omega)
    simpa using this
  · intro hne hn oQ TQ hoQ hcQ
    have hTQ0 : 0 ≤ TQ := by obtain ⟨t, _, h⟩ := hcQ; exact le_trans (Nat.cast_nonneg _) h
    obtain ⟨NQ, hNQd⟩ : ∃ NQ, NQ = ⌊TQ⌋₊ := ⟨_, rfl⟩
    have hcQ' : CostWithin Q blankTape oE (NQ : ℝ) := by
      obtain ⟨t, hh, h⟩ := hcQ; exact ⟨t, hh, by rw [hNQd]; exact_mod_cast Nat.le_floor h⟩
    have hNQ : (NQ : ℝ) ≤ TQ := by rw [hNQd]; exact Nat.floor_le hTQ0
    have hspec := spec_TOP_gen blankTape E Q hE inp oE (by omega) (W + D + 1) NE hV hoE hcE' n h1 hnK
      (if oQ.head? = some 1 then 1 :: (oQ.drop 1).take n else noSolutionWords)
      (contCost m (D + E2) (wordsLen oE) (D + NE) D NQ n)
      (fun qmE houtE hwlE _ _ c hg h16 => by
        rw [← hK] at hg
        have hW0E : wordLen (qmE 0) ≤ D + NE := by
          have := hwlE 0
          have := wl_nat_le (show inp.length ≤ K by omega)
          simp only [initMem] at *; rw [hD]; omega
        have := spec_CONT blankTape Q hQ K hK32 n (by omega) qmE oE houtE (D + E2) (D + NE)
          (by rw [hD, hE2, hm]) hW0E oQ NQ hoQ hcQ' c hg.1 hg.2.1 hg.2.2.1 h16 hg.2.2.2.1
          hg.2.2.2.2.1 hg.2.2.2.2.2
        rw [← hD, ← hm] at this
        exact this)
      (fun _ h => absurd h hne) (fun h => absurd h (by omega))
    obtain ⟨c', _, ⟨hout, hcost⟩, hO, hCW⟩ := spec_toProgram hspec inp rfl
    refine ⟨hout ▸ hO, hCW.mono ?_⟩
    have h0c : (initConfig inp).cost = 0 := rfl
    rw [h0c, zero_add, ← hK, ← hD, hlen] at hcost
    have ht := tot_bound n W NE NQ m D E2 (wordsLen oE) (by omega) hD1 hDW hWoE
    exact real_bound n W NE NQ m D E2 TE TQ hNE hNQ (hDlog TQ hTQ0) (hE2log TQ hTQ0) c'.cost
      (by omega)
