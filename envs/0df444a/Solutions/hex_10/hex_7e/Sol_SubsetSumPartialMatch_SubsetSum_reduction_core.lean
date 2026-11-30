-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.reduction_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:25:47.59485+00:00
-- url     : https://prove2.me/submissions/d9608770-0327-4ae7-a99c-6e4f4da52d66

import Mathlib
import Definitions.hex_bc.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_F
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits
import Definitions.hex_97.hex_9b.Def_SubsetSumPartialMatch_SubsetSum_Hash
import Theorems.hex_45.hex_fb.Thm_SubsetSumPartialMatch_SubsetSum_reduction_preprocess
import Theorems.hex_cb.hex_54.Thm_SubsetSumPartialMatch_SubsetSum_reduction_attempt
import Theorems.hex_23.hex_3a.Thm_SubsetSumPartialMatch_SubsetSum_tape_independent_attempts_failure
import Theorems.hex_1d.hex_19.Thm_SubsetSumPartialMatch_SubsetSum_tape_attempts_exp_bound

namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

theorem Cvm_le (K Wb L u' M' Lx : ℕ) (TP TA Q : ℝ) (hTP : 0 ≤ TP) (hTA : 0 ≤ TA) (hQ : 1 ≤ Q)
    (hU : U K Wb ≤ Q) (hO : oFor K Wb ≤ Q) (hPc : (Pc K Wb : ℝ) ≤ Q)
    (hP3 : (Pc K (wordLen (3 : ℤ)) : ℝ) ≤ Q) (hWK : 2 * (wordLen (K : ℤ) : ℝ) + 20 ≤ Q)
    (hL : (L : ℝ) ≤ Q) (hu : (u' : ℝ) ≤ Q) (hM : (M' : ℝ) ≤ Q) (hLx : (Lx : ℝ) ≤ Q) :
    Cvm K Wb L u' M' Lx TP TA ≤ 100000 * Q ^ 3 * (1 + TP + TA) := by
  have h0U := U_nonneg (K := K) Wb
  have h0O := oFor_nonneg K Wb
  have h0P : (0 : ℝ) ≤ Pc K Wb := Nat.cast_nonneg _
  have h0P3 : (0 : ℝ) ≤ Pc K (wordLen (3 : ℤ)) := Nat.cast_nonneg _
  have h0W : (0 : ℝ) ≤ wordLen (K : ℤ) := Nat.cast_nonneg _
  have h0L : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h0u : (0 : ℝ) ≤ u' := Nat.cast_nonneg _
  have h0M : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
  have h0x : (0 : ℝ) ≤ Lx := Nat.cast_nonneg _
  unfold Cvm attCost
  generalize U K Wb = a at *
  generalize oFor K Wb = b at *
  generalize ((Pc K Wb : ℕ) : ℝ) = c at *
  generalize ((Pc K (wordLen (3 : ℤ)) : ℕ) : ℝ) = d at *
  generalize ((wordLen (K : ℤ) : ℕ) : ℝ) = w at *
  generalize (L : ℝ) = l at *
  generalize (u' : ℝ) = v at *
  generalize (M' : ℝ) = m at *
  generalize (Lx : ℝ) = x at *
  calc _ ≤ 16 * Q + ((Q + 9) * (3 * Q + Q) + 4 * Q + 3 * Q) +
        (2 * Q + ((Q + 1) * (2 * Q + Q) + 2 * Q) + (3 * Q + 200 * Q * TP)) +
        (2 * Q + (5 * Q + 10 * Q)) + (2 * Q + (7 * (2 * Q * Q) + 2) * Q) +
        (2 * Q + (Q * ((6 * Q + (Q * (4 * Q + Q) + 2 * Q) +
          (4 * Q + (Q * (4 * Q + Q) + 2 * Q)) + (3 * Q + (Q * (2 * Q + Q) + 2 * Q) + 4 * Q) +
          ((3 * Q + 200 * Q * TA) + Q + (5 * Q + Q))) + Q) + 2 * Q)) +
        (5 * Q + ((Q + 1) * (2 * Q + Q) + 2 * Q) + (5 * Q + Q)) := by
          gcongr <;> first | assumption | linarith | positivity
    _ ≤ 100000 * Q ^ 3 * (1 + TP + TA) := by
          have q1 : Q ≤ Q ^ 3 := by simpa using pow_le_pow_right₀ hQ (show 1 ≤ 3 by norm_num)
          have q2 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ (show 2 ≤ 3 by norm_num)
          have q3 : Q * TP ≤ Q ^ 3 * TP := mul_le_mul_of_nonneg_right q1 hTP
          have q4 : Q ^ 2 * TA ≤ Q ^ 3 * TA := mul_le_mul_of_nonneg_right q2 hTA
          have q5 : Q * TA ≤ Q ^ 3 * TA := mul_le_mul_of_nonneg_right q1 hTA
          have q6 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ
          nlinarith

theorem Cpro_le (L W K R : ℕ) (hK : Kof L = K) (hR : K + W + 31 ≤ R) :
    (Cpro L W : ℝ) ≤ 7200 * (R : ℝ) ^ 2 := by
  unfold Cpro; rw [hK]
  have h1 := wordLen_natCast_le (12 * K)
  have : wordLen ((12 * K : ℕ) : ℤ) + W + 30 ≤ 12 * R := by omega
  have h2 : (wordLen ((12 * K : ℕ) : ℤ) + W + 30) ^ 2 ≤ (12 * R) ^ 2 := Nat.pow_le_pow_left this 2
  have : 50 * (wordLen ((12 * K : ℕ) : ℤ) + W + 30) ^ 2 ≤ 7200 * R ^ 2 := by nlinarith
  exact_mod_cast this

theorem Cepi_le (K Wb Lx R : ℕ) (hR : 11 * K + 2 * Wb + 2 * Lx + 400 ≤ R) :
    (Cepi K Wb Lx : ℝ) ≤ 100 * (R : ℝ) ^ 3 := by
  unfold Cepi forCost
  have hPc : Pc K Wb ≤ R ^ 2 := by
    unfold Pc; apply Nat.pow_le_pow_left; have := wordLen_natCast_le K; omega
  have f1 := wordLen_natCast_le (frameAddr K 6 10)
  have f2 := wordLen_natCast_le (frameAddr K 6 9)
  have f3 := wordLen_natCast_le ((Lx + 13) * K)
  have f4 := wordLen_natCast_le Lx
  have e1 : frameAddr K 6 10 = 11 * K + 6 := by unfold frameAddr; ring
  have e2 : frameAddr K 6 9 = 10 * K + 6 := by unfold frameAddr; ring
  rw [e1] at f1; rw [e2] at f2
  have a7 : adrLen 7 = 4 := by decide
  have a4 : adrLen 4 = 4 := by decide
  rw [a7, a4]
  have hR1 : 400 ≤ R := by omega
  have hLK : (Lx + 13) * K ≤ R * R := by nlinarith
  have : 3 * Pc K Wb + 3 * Pc K Wb + 8 * wordLen ((frameAddr K 6 10 : ℕ) : ℤ) + 300 +
      (Lx * (7 * wordLen (((Lx + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 +
        (3 * (4 + 4 + wordLen (Lx : ℤ)) + 5)) + (4 + 3)) +
      40 * (wordLen ((frameAddr K 6 9 : ℕ) : ℤ) + Wb + 100) ≤ 100 * R ^ 3 := by
    rw [e1, e2]
    have : Lx * (7 * wordLen (((Lx + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 +
        (3 * (4 + 4 + wordLen (Lx : ℤ)) + 5)) ≤ R * (7 * (R * R + 1) + R + 300 + (3 * (8 + R) + 5)) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  exact_mod_cast this

theorem run_prog (ω : ℕ → Bool) (inp outP : List ℤ) (oA : ℕ → List ℤ)
    (u A B u' B' M' t0 V Wb Pu Lx : ℕ)
    (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 + M' + 17 + Lx ≤ Kof inp.length)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hPu : 2 ^ u' ≤ Pu)
    (hV : 2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ V)
    (hV' : 2 * u' * M' + 2 * u' + Pu + M' + B' + 8 * inp.length + 20 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hWu : u' + 3 ≤ Wb)
    {PRE ATT : Program} (hPd : Deterministic PRE) (hAd : Deterministic ATT) {TP TA : ℝ}
    (hTA : 0 ≤ TA) (hPo : Outputs PRE blankTape inp outP) (hPc : CostWithin PRE blankTape inp TP)
    (hshape : outP = [0] ∨ (∃ rest, outP = 1 :: rest) ∨
      outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)])
    (hcase : (outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = u ∧ B' = B ∧ M' = A * B ∧ t0 = 5) ∨
      (outP ≠ [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = 0 ∧ B' = 1 ∧ M' = 0 ∧ t0 = 3))
    (hAo : ∀ k < M', Outputs ATT blankTape (attIn inp ω u' B' k) (oA k) ∧
      CostWithin ATT blankTape (attIn inp ω u' B' k) TA)
    (hsh : ∀ k < M', oA k = [0] ∨ ∃ rest, oA k = 1 :: rest)
    (h3 : t0 = 3 → outP ≠ [] ∧ outP.length ≤ Lx ∧ outP.length + M' + 27 ≤ V ∧
      ∀ x ∈ outP, x.natAbs ≤ V)
    (hAV : ∀ k < M', (oA k).length ≤ Lx ∧ (oA k).length + M' + 27 ≤ V ∧
      ∀ x ∈ oA k, x.natAbs ≤ V) (hLx : 1 ≤ Lx) :
    ∃ X, Outcome outP oA M' t0 X ∧ Outputs (Wprog PRE ATT).toProgram ω inp X ∧
      CostWithin (Wprog PRE ATT).toProgram ω inp ((Cpro inp.length (wordsLen inp) : ℝ) +
        Cvm (Kof inp.length) Wb inp.length u' M' Lx TP TA + (Cepi (Kof inp.length) Wb Lx : ℝ)) := by
  obtain ⟨c', -, ⟨⟨X, hO, hX⟩, hc⟩, ho, hcw⟩ := spec_toProgram (spec_W ω inp outP oA u A B u' B' M'
    t0 V Wb Pu Lx hL hK hinp hPu hV hV' hVW hW hWu hPd hAd hTA hPo hPc hshape hcase hAo hsh h3 hAV
    hLx) inp rfl
  exact ⟨X, hO, hX ▸ ho, hcw.mono hc⟩

theorem wordsLen_cons (x : ℤ) (xs : List ℤ) : wordsLen (x :: xs) = wordLen x + wordsLen xs := by
  simp [wordsLen]

theorem length_le_wordsLen : ∀ ws : List ℤ, ws.length ≤ wordsLen ws
  | [] => by simp [wordsLen]
  | x :: xs => by
    rw [wordsLen_cons]; have := length_le_wordsLen xs; simp only [List.length_cons]
    unfold wordLen; omega

theorem wordLen_le_wordsLen : ∀ (ws : List ℤ) (x : ℤ), x ∈ ws → wordLen x ≤ wordsLen ws
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rw [wordsLen_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := wordLen_le_wordsLen ys x h; omega

theorem natAbs_lt_wordLen (x : ℤ) : x.natAbs < 2 ^ wordLen x := by
  unfold wordLen
  exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem natAbs_lt_bits (ws : List ℤ) (x : ℤ) (hx : x ∈ ws) : x.natAbs < 2 ^ wordsLen ws :=
  lt_of_lt_of_le (natAbs_lt_wordLen x)
    (Nat.pow_le_pow_right (by norm_num) (wordLen_le_wordsLen ws x hx))

theorem initMem_lt_bits (ws : List ℤ) (k : ℕ) : (initMem ws k).natAbs < 2 ^ wordsLen ws := by
  cases k with
  | zero =>
    show ((ws.length : ℤ)).natAbs < _
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (length_le_wordsLen ws) (Nat.lt_two_pow_self)
  | succ i =>
    show (ws.getD i 0).natAbs < _
    by_cases h : i < ws.length
    · rw [List.getD_eq_getElem _ _ h]; exact natAbs_lt_bits ws _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem instanceWords_length {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    (instanceWords z τ).length = n + 2 := by simp [instanceWords]

theorem padLen_le (n : ℕ) : padLen n ≤ n + 5 := by unfold padLen; omega
theorem le_padLen (n : ℕ) : n ≤ padLen n := by unfold padLen; omega

theorem Nsum_le {m : ℕ} (y : Fin m → ℤ) : Nsum y ≤ 2 ^ m := by
  unfold Nsum prefixSums
  calc _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_powerset _
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num)
        (le_trans (Finset.card_filter_le _ _) (by simp))

theorem hashBits_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    hashBits z τ ≤ 3 * (instanceBits z τ + 10) := by
  set b := instanceBits z τ with hb
  have hn : n + 2 ≤ b := by
    have := length_le_wordsLen (instanceWords z τ); rw [instanceWords_length] at this; exact this
  have hmem : ∀ x ∈ instanceWords z τ, x.natAbs < 2 ^ b := fun x hx => natAbs_lt_bits _ x hx
  have hτ : τ.natAbs < 2 ^ b := hmem τ (by simp [instanceWords])
  have hz : ∀ i, (padZ z i).natAbs ≤ 2 ^ b := by
    intro i; unfold padZ; split_ifs with h
    · exact le_of_lt (hmem _ (by simp [instanceWords, List.mem_ofFn]))
    · simp
  have hsum : ∑ i, (padZ z i).natAbs ≤ padLen n * 2 ^ b := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (padLen n)))
      (fun i => (padZ z i).natAbs) (2 ^ b) (fun i _ => hz i)
    simpa using this
  have hN := Nsum_le (padZ z)
  have hp := padLen_le n
  set pL := padLen n
  have hX : 2 * Nsum (padZ z) * (τ.natAbs + ∑ i, (padZ z i).natAbs + 1) < 2 ^ (3 * (b + 10) - 1) := by
    have h1 : τ.natAbs + ∑ i, (padZ z i).natAbs + 1 ≤ (pL + 2) * 2 ^ b := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; nlinarith
    have h2 : pL + 2 < 2 ^ (pL + 2) := Nat.lt_two_pow_self
    have h3 : 0 < 2 ^ b := by positivity
    have h4 : 0 < 2 ^ pL := by positivity
    calc 2 * Nsum (padZ z) * (τ.natAbs + ∑ i, (padZ z i).natAbs + 1)
        ≤ 2 * 2 ^ pL * ((pL + 2) * 2 ^ b) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) h1
      _ < 2 * 2 ^ pL * (2 ^ (pL + 2) * 2 ^ b) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
          exact Nat.mul_lt_mul_of_pos_right h2 h3
      _ = 2 ^ (pL + pL + b + 3) := by ring
      _ ≤ 2 ^ (3 * (b + 10) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.log_lt_of_lt_pow' (b := 2) (by omega) hX
  unfold hashBits; omega

theorem bitv_eq (b : Bool) : bitv b = ((b.toNat : ℕ) : ℤ) := by cases b <;> rfl

theorem alphaZ_eq (ω : ℕ → Bool) (u B w j k : ℕ) (hk : k = w * B + j) :
    alphaZ ω u k = ((decodeAlpha (tapeBlock ω (w * B * (2 * u)) (2 * u) j) : ℕ) : ℤ) := by
  unfold alphaZ decodeAlpha bitsToNat tapeBlock
  push_cast
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitv_eq, hk]
  congr 4
  ring

theorem betaZ_eq (ω : ℕ → Bool) (u B w j k : ℕ) (hk : k = w * B + j) :
    betaZ ω u k = ((decodeBeta (tapeBlock ω (w * B * (2 * u)) (2 * u) j) : ℕ) : ℤ) := by
  unfold betaZ decodeBeta bitsToNat tapeBlock
  push_cast
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitv_eq, hk]
  congr 4
  ring

theorem bitsToNat_lt : ∀ {u : ℕ} (c : Fin u → Bool), bitsToNat c < 2 ^ u
  | 0, c => by simp [bitsToNat]
  | u + 1, c => by
    have ih := bitsToNat_lt (fun i : Fin u => c i.castSucc)
    unfold bitsToNat at *
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have : (c (Fin.last u)).toNat ≤ 1 := Bool.toNat_le _
    have h2 := Nat.mul_le_mul_right (2 ^ u) this
    dsimp only at ih
    rw [pow_succ]; omega

theorem decodeAlpha_lt {u : ℕ} (b : Fin (2 * u) → Bool) : decodeAlpha b < 2 ^ u :=
  bitsToNat_lt _
theorem decodeBeta_lt {u : ℕ} (b : Fin (2 * u) → Bool) : decodeBeta b < 2 ^ u :=
  bitsToNat_lt _

theorem attIn_eq {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (u B k : ℕ) :
    attIn (instanceWords z τ) ω u B k = attWords z τ (k / B)
      (decodeAlpha (tapeBlock ω (k / B * B * (2 * u)) (2 * u) (k % B)))
      (decodeBeta (tapeBlock ω (k / B * B * (2 * u)) (2 * u) (k % B))) := by
  have hk : k = k / B * B + k % B := (Nat.div_add_mod' k B).symm
  unfold attIn attWords
  rw [alphaZ_eq ω u B (k / B) (k % B) k hk, betaZ_eq ω u B (k / B) (k % B) k hk]

theorem bigV (T u A B u' M' B' L Lx : ℕ) (hT : 10 ≤ T) (hu : u ≤ 3 * T) (hA : A ≤ T)
    (hB : B ≤ T ^ 2) (hu' : u' ≤ u) (hM : M' ≤ A * B) (hB' : B' ≤ B + 1) (hL : L ≤ T)
    (hLx : Lx ≤ T) :
    2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ 2 ^ (9 * T) ∧
    2 * u' * M' + 2 * u' + 2 ^ u' + M' + B' + 8 * L + 20 ≤ 2 ^ (9 * T) ∧
    Lx + M' + 27 ≤ 2 ^ (9 * T) ∧ 2 ^ T ≤ 2 ^ (9 * T) := by
  have hTP : T < 2 ^ T := Nat.lt_two_pow_self
  set P := 2 ^ T with hP
  have e9 : 2 ^ (9 * T) = P ^ 9 := by rw [hP, ← pow_mul, mul_comm]
  have e3 : 2 ^ (3 * T) = P ^ 3 := by rw [hP, ← pow_mul, mul_comm]
  rw [e9]
  have hP10 : 1024 ≤ P := by
    rw [hP]; calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT
  have hAB : A * B ≤ P ^ 3 := by
    calc A * B ≤ T * T ^ 2 := Nat.mul_le_mul hA hB
      _ ≤ P * P ^ 2 := Nat.mul_le_mul hTP.le (Nat.pow_le_pow_left hTP.le 2)
      _ = P ^ 3 := by ring
  have hu3 : u ≤ 3 * P := by omega
  have h2u : 2 * u * (A * B) ≤ 6 * P ^ 4 := by
    calc 2 * u * (A * B) ≤ 2 * (3 * P) * P ^ 3 := Nat.mul_le_mul (by omega) hAB
      _ = 6 * P ^ 4 := by ring
  have h2u' : 2 * u' * M' ≤ 6 * P ^ 4 := by
    calc 2 * u' * M' ≤ 2 * (3 * P) * P ^ 3 := Nat.mul_le_mul (by omega) (le_trans hM hAB)
      _ = 6 * P ^ 4 := by ring
  have hpu : 2 ^ u' ≤ P ^ 3 := by
    rw [← e3]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB2 : B ≤ P ^ 2 := le_trans hB (Nat.pow_le_pow_left hTP.le 2)
  have p12 : P ≤ P ^ 2 := by nlinarith
  have p23 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have p34 : P ^ 3 ≤ P ^ 4 := by nlinarith
  have p45 : 1024 * P ^ 4 ≤ P ^ 5 := by nlinarith
  have p59 : P ^ 5 ≤ P ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨by omega, by omega, by omega, by nlinarith⟩

theorem total_le (n b u' M' : ℕ) (TP TA : ℝ) (hn : n + 2 ≤ b) (hu' : u' ≤ 3 * (b + 10))
    (hM : M' ≤ (b + 10) ^ 3) (hTP : 0 ≤ TP) (hTA : 0 ≤ TA) :
    (Cpro (n + 2) b : ℝ) + Cvm (Kof (n + 2)) (9 * (b + 10) + 2) (n + 2) u' M' (n + 1) TP TA +
      (Cepi (Kof (n + 2)) (9 * (b + 10) + 2) (n + 1) : ℝ) ≤
    10 ^ 19 * ((b : ℝ) + 110) ^ 27 * (1 + TP + TA) := by
  have hKle : Kof (n + 2) ≤ (b + 16) ^ 3 := by unfold Kof; exact Nat.pow_le_pow_left (by omega) 3
  have hC1 := Cpro_le (n + 2) b (Kof (n + 2)) (11 * Kof (n + 2) + 30 * (b + 10) + 400) rfl (by omega)
  generalize Kof (n + 2) = K at *
  generalize hWb : 9 * (b + 10) + 2 = Wb at *
  obtain ⟨R, hR⟩ : ∃ R, R = 11 * K + 30 * (b + 10) + 400 := ⟨_, rfl⟩
  rw [← hR] at hC1
  have hR1 : 400 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have h1 := hC1
  have h2 := Cepi_le K Wb (n + 1) R (by omega)
  have hwK := wordLen_natCast_le K
  have hPc : ∀ X, X ≤ 30 * (b + 10) → Pc K X ≤ R ^ 2 := fun X hX => by
    unfold Pc; exact Nat.pow_le_pow_left (by omega) 2
  have hR3 : (R : ℝ) ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hRr (by norm_num)
  have hR13 : (R : ℝ) ≤ R ^ 3 := by simpa using pow_le_pow_right₀ hRr (show 1 ≤ 3 by norm_num)
  have hR03 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hRr
  have hQ1 : (1 : ℝ) ≤ 30 * (R : ℝ) ^ 3 := by linarith
  have hw3 : wordLen (3 : ℤ) = 3 := by decide
  have h3 := Cvm_le K Wb (n + 2) u' M' (n + 1) TP TA (30 * (R : ℝ) ^ 3) hTP hTA hQ1
    (by unfold U; have := hPc (3 * Wb) (by omega)
        have : ((Pc K (3 * Wb) : ℕ) : ℝ) ≤ R ^ 2 := by exact_mod_cast this
        linarith)
    (by unfold oFor; have := hPc (2 * Wb + 2) (by omega)
        have : ((Pc K (2 * Wb + 2) : ℕ) : ℝ) ≤ R ^ 2 := by exact_mod_cast this
        linarith)
    (by have := hPc Wb (by omega); have : ((Pc K Wb : ℕ) : ℝ) ≤ R ^ 2 := by exact_mod_cast this
        linarith)
    (by have := hPc (wordLen (3 : ℤ)) (by omega)
        have : ((Pc K (wordLen (3 : ℤ)) : ℕ) : ℝ) ≤ R ^ 2 := by exact_mod_cast this
        linarith)
    (by have : 2 * wordLen (K : ℤ) + 20 ≤ R := by omega
        have : (2 * (wordLen (K : ℤ) : ℝ) + 20) ≤ R := by exact_mod_cast this
        linarith)
    (by have : ((n + 2 : ℕ) : ℝ) ≤ R := by exact_mod_cast (show n + 2 ≤ R by omega)
        linarith)
    (by have : (u' : ℝ) ≤ R := by exact_mod_cast (show u' ≤ R by omega)
        linarith)
    (by have hT3 : (b + 10) ^ 3 ≤ R ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have : (M' : ℝ) ≤ R ^ 3 := by exact_mod_cast (le_trans hM hT3)
        linarith)
    (by have : ((n + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (show n + 1 ≤ R by omega)
        linarith)

  have hRT : (R : ℝ) ≤ 11 * ((b : ℝ) + 110) ^ 3 := by
    have : R ≤ 11 * (b + 110) ^ 3 := by
      have : (b + 16) ^ 3 + 30 * (b + 10) + 400 ≤ (b + 110) ^ 3 := by
        nlinarith [Nat.zero_le b]
      omega
    exact_mod_cast this
  have hR9 : (R : ℝ) ^ 9 ≤ 11 ^ 9 * ((b : ℝ) + 110) ^ 27 := by
    calc (R : ℝ) ^ 9 ≤ (11 * ((b : ℝ) + 110) ^ 3) ^ 9 :=
          pow_le_pow_left₀ (by positivity) hRT 9
      _ = 11 ^ 9 * ((b : ℝ) + 110) ^ 27 := by ring
  have hR29 : (R : ℝ) ^ 2 ≤ R ^ 9 := pow_le_pow_right₀ hRr (by norm_num)
  have hR39 : (R : ℝ) ^ 3 ≤ R ^ 9 := pow_le_pow_right₀ hRr (by norm_num)
  have hS : (0 : ℝ) ≤ TP + TA := by linarith
  have hQ3 : (30 * (R : ℝ) ^ 3) ^ 3 = 27000 * R ^ 9 := by ring
  rw [hQ3] at h3
  have hb0 : (0 : ℝ) ≤ ((b : ℝ) + 110) ^ 27 := by positivity
  have h9 : (0 : ℝ) ≤ (R : ℝ) ^ 9 := by positivity
  calc _ ≤ 7200 * (R : ℝ) ^ 2 + 100000 * (27000 * R ^ 9) * (1 + TP + TA) + 100 * R ^ 3 := by
        linarith
    _ ≤ (7200 + 100 + 100000 * 27000) * (R : ℝ) ^ 9 * (1 + TP + TA) := by nlinarith
    _ ≤ (7200 + 100 + 100000 * 27000) * (11 ^ 9 * ((b : ℝ) + 110) ^ 27) * (1 + TP + TA) := by
        gcongr
    _ ≤ 10 ^ 19 * ((b : ℝ) + 110) ^ 27 * (1 + TP + TA) := by nlinarith

theorem solutionWords_facts {n : ℕ} (c : Fin n → Bool) :
    solutionWords c ≠ [] ∧ (solutionWords c).length = n + 1 ∧
      (∀ x ∈ solutionWords c, x.natAbs ≤ 1) ∧ solutionWords c ≠ [0] ∧
      ∃ rest, solutionWords c = 1 :: rest := by
  refine ⟨by simp [solutionWords], by simp [solutionWords], ?_, by simp [solutionWords],
    ⟨_, rfl⟩⟩
  intro x hx
  simp only [solutionWords, List.mem_cons, List.mem_ofFn] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · simp
  · split_ifs <;> simp

theorem run_inst {PRE ATT : Program} (hPd : Deterministic PRE) (hAd : Deterministic ATT)
    {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (outP : List ℤ)
    (hPo : Outputs PRE blankTape (instanceWords z τ) outP)
    (hshape : outP = noSolutionWords ∨ (∃ c : Fin n → Bool, outP = solutionWords c) ∨
      outP = contWords z τ)
    (TP TA : ℝ) (hTP : 0 ≤ TP) (hTA : 0 ≤ TA)
    (hPc : CostWithin PRE blankTape (instanceWords z τ) TP)
    (hAv : outP = contWords z τ → ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        noSolutionWords ∨ ∃ c : Fin n → Bool,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        (solutionWords c))
    (hAc : outP = contWords z τ → ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
      CostWithin ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) TA) :
    ∃ X, Outputs (Wprog PRE ATT).toProgram ω (instanceWords z τ) X ∧
      ((outP ≠ contWords z τ ∧ X = outP) ∨
       (outP = contWords z τ ∧ X = [0] ∧ ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
          Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
            [0]) ∨
       (outP = contWords z τ ∧ X ≠ [0] ∧ ∃ k < (padLen n / 6 + 1) * padLen n ^ 2,
          Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
            X)) ∧
      CostWithin (Wprog PRE ATT).toProgram ω (instanceWords z τ)
        (10 ^ 19 * ((instanceBits z τ : ℝ) + 110) ^ 27 * (1 + TP + TA)) := by
  have hlen : (instanceWords z τ).length = n + 2 := instanceWords_length z τ
  have hb : wordsLen (instanceWords z τ) = instanceBits z τ := rfl
  have hn : n + 2 ≤ instanceBits z τ := by
    have := length_le_wordsLen (instanceWords z τ); rw [hlen] at this; exact this
  have hu : hashBits z τ ≤ 3 * (instanceBits z τ + 10) := hashBits_le z τ
  have hpl := padLen_le n
  have hA : padLen n / 6 + 1 ≤ instanceBits z τ + 10 := by omega
  have hB : padLen n ^ 2 ≤ (instanceBits z τ + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hAB : (padLen n / 6 + 1) * padLen n ^ 2 ≤ (instanceBits z τ + 10) ^ 3 := by
    calc _ ≤ (instanceBits z τ + 10) * (instanceBits z τ + 10) ^ 2 := Nat.mul_le_mul hA hB
      _ = _ := by ring
  have hABn : (padLen n / 6 + 1) * padLen n ^ 2 ≤ (n + 6) * (n + 5) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hpl 2)
  have hKn : ∀ M', M' ≤ (padLen n / 6 + 1) * padLen n ^ 2 →
      8 * (instanceWords z τ).length + 20 + M' + 17 + (n + 1) ≤
        Kof (instanceWords z τ).length := by
    intro M' hM; rw [hlen]; unfold Kof; nlinarith
  have hinpV : ∀ k, (initMem (instanceWords z τ) k).natAbs ≤ 2 ^ (9 * (instanceBits z τ + 10)) :=
    fun k => le_trans (initMem_lt_bits _ k).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWV : wordLen (((2 ^ (9 * (instanceBits z τ + 10)) : ℕ) : ℤ)) ≤
      9 * (instanceBits z τ + 10) + 2 := by
    unfold wordLen; rw [Int.natAbs_natCast, Nat.size_pow]
  have hT1 : 1 ≤ 2 ^ (9 * (instanceBits z τ + 10)) := Nat.one_le_two_pow
  let oA : ℕ → List ℤ := fun k => Classical.epsilon (fun out =>
    Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) out ∧
      (out = [0] ∨ ∃ c : Fin n → Bool, out = solutionWords c))
  have hoA : outP = contWords z τ → ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) (oA k) ∧
      (oA k = [0] ∨ ∃ c : Fin n → Bool, oA k = solutionWords c) := by
    intro hc k hk
    refine Classical.epsilon_spec (p := fun out =>
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) out ∧
        (out = [0] ∨ ∃ c : Fin n → Bool, out = solutionWords c)) ?_
    rcases hAv hc k hk with h | ⟨c, h⟩
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr ⟨c, rfl⟩⟩
  have hcost := fun u' M' hu' hM => total_le n (instanceBits z τ) u' M' TP TA hn hu' hM hTP hTA
  by_cases hc : outP = contWords z τ
  · obtain ⟨bv1, bv2, bv3, bv4⟩ := bigV (instanceBits z τ + 10) (hashBits z τ)
      (padLen n / 6 + 1) (padLen n ^ 2) (hashBits z τ) ((padLen n / 6 + 1) * padLen n ^ 2)
      (padLen n ^ 2) (n + 2) (n + 1) (by omega) hu hA hB le_rfl le_rfl (by omega) (by omega)
      (by omega)
    obtain ⟨X, hO, hXo, hXc⟩ := run_prog ω (instanceWords z τ) outP oA (hashBits z τ)
      (padLen n / 6 + 1) (padLen n ^ 2) (hashBits z τ) (padLen n ^ 2)
      ((padLen n / 6 + 1) * padLen n ^ 2) 5 (2 ^ (9 * (instanceBits z τ + 10)))
      (9 * (instanceBits z τ + 10) + 2) (2 ^ hashBits z τ) (n + 1) (by omega) (hKn _ le_rfl)
      hinpV le_rfl bv1 (by rw [hlen]; exact bv2) hWV (by omega) (by omega) hPd hAd hTA hPo hPc
      (Or.inr (Or.inr hc)) (Or.inl ⟨hc, rfl, rfl, rfl, rfl⟩)
      (fun k hk => ⟨(hoA hc k hk).1, hAc hc k hk⟩)
      (fun k hk => by
        rcases (hoA hc k hk).2 with h | ⟨c, h⟩
        · exact Or.inl h
        · obtain ⟨r, hr⟩ := (solutionWords_facts c).2.2.2.2
          exact Or.inr ⟨r, h.trans hr⟩)
      (fun h => absurd h (by norm_num))
      (fun k hk => by
        rcases (hoA hc k hk).2 with h | ⟨c, h⟩
        · rw [h]; refine ⟨by simp, by simp; omega, fun x hx => ?_⟩
          simp at hx; subst hx; simp
        · obtain ⟨-, hl, hab, -⟩ := solutionWords_facts c
          rw [h, hl]; exact ⟨le_rfl, by omega, fun x hx => le_trans (hab x hx) (by omega)⟩)
      (by omega)
    refine ⟨X, hXo, ?_, hXc.mono ?_⟩
    · rcases hO with ⟨h, -⟩ | ⟨-, h1, h2⟩ | ⟨j, hj, h1, h2⟩
      · omega
      · refine Or.inr (Or.inl ⟨hc, h1, fun k hk => ?_⟩)
        have := (hoA hc k hk).1; rwa [h2 k hk] at this
      · refine Or.inr (Or.inr ⟨hc, h1 ▸ h2, j, hj, ?_⟩)
        rw [h1]; exact (hoA hc j hj).1
    · rw [hlen, hb]; exact hcost _ _ hu hAB
  · obtain ⟨bv1, bv2, bv3, bv4⟩ := bigV (instanceBits z τ + 10) (hashBits z τ)
      (padLen n / 6 + 1) (padLen n ^ 2) 0 0 1 (n + 2) (n + 1) (by omega) hu hA hB (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hsh0 : outP = [0] ∨ ∃ rest, outP = 1 :: rest := by
      rcases hshape with h | ⟨c, h⟩ | h
      · exact Or.inl h
      · obtain ⟨r, hr⟩ := (solutionWords_facts c).2.2.2.2
        exact Or.inr ⟨r, h.trans hr⟩
      · exact absurd h hc
    obtain ⟨X, hO, hXo, hXc⟩ := run_prog ω (instanceWords z τ) outP oA (hashBits z τ)
      (padLen n / 6 + 1) (padLen n ^ 2) 0 1 0 3 (2 ^ (9 * (instanceBits z τ + 10)))
      (9 * (instanceBits z τ + 10) + 2) (2 ^ 0) (n + 1) (by omega) (hKn 0 (by omega))
      hinpV le_rfl bv1 (by rw [hlen]; exact bv2) hWV (by omega) (by omega) hPd hAd hTA hPo hPc
      (by rcases hsh0 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
      (Or.inr ⟨hc, rfl, rfl, rfl, rfl⟩)
      (fun k hk => absurd hk (by omega)) (fun k hk => absurd hk (by omega))
      (fun _ => by
        rcases hshape with h | ⟨c, h⟩ | h
        · rw [h]; refine ⟨by simp [noSolutionWords], by simp [noSolutionWords], by
            simp [noSolutionWords]; omega, fun x hx => ?_⟩
          simp [noSolutionWords] at hx; subst hx; simp
        · obtain ⟨hne, hl, hab, -⟩ := solutionWords_facts c
          rw [h, hl]; exact ⟨hne, le_rfl, by omega, fun x hx => le_trans (hab x hx) (by omega)⟩
        · exact absurd h hc)
      (fun k hk => absurd hk (by omega)) (by omega)
    refine ⟨X, hXo, ?_, hXc.mono ?_⟩
    · rcases hO with ⟨-, h⟩ | ⟨h, -⟩ | ⟨j, hj, -⟩
      · exact Or.inl ⟨hc, h⟩
      · omega
      · omega
    · rw [hlen, hb]; exact hcost _ _ (by omega) (by omega)

end TOP
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

theorem pow_eq_two_rpow (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 x) := by
  rw [mul_comm, Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem subexp_poly (B : ℕ → ℕ) (hB : IsSubexpEnvelope B) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ((B n : ℝ) + 110) ^ k ≤ (2 : ℝ) ^ (δ * n) := by
  obtain ⟨h1, ht⟩ := hB
  have ha : 0 < δ / (2 * (k + 1)) := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds ha))
  refine ⟨max (max N1 (⌈(k * Real.logb 2 111) / (δ / 2)⌉₊)) 1, fun n hn => ?_⟩
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : ⌈(k * Real.logb 2 111) / (δ / 2)⌉₊ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hBn : (1 : ℝ) ≤ B n := by exact_mod_cast h1 n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : Real.logb 2 (B n) < δ / (2 * (k + 1)) * n := by
    have := hN1 n hnN1; rwa [div_lt_iff₀ hnpos] at this
  have hc : (k : ℝ) * Real.logb 2 111 ≤ δ / 2 * n := by
    have h3 := Nat.le_ceil ((k * Real.logb 2 111) / (δ / 2))
    have h2 : ((⌈(k * Real.logb 2 111) / (δ / 2)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    have := le_trans h3 h2
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hk : (k : ℝ) * Real.logb 2 (B n) ≤ δ / 2 * n := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (k : ℝ) * Real.logb 2 (B n) ≤ k * (δ / (2 * (k + 1)) * n) :=
          mul_le_mul_of_nonneg_left hlog.le hk0
      _ = ((k : ℝ) / (k + 1)) * (δ / 2 * n) := by field_simp
      _ ≤ 1 * (δ / 2 * n) := by gcongr
      _ = δ / 2 * n := by ring
  calc ((B n : ℝ) + 110) ^ k ≤ (111 * (B n : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
    _ = (111 : ℝ) ^ k * (B n : ℝ) ^ k := mul_pow _ _ _
    _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 111) * (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (B n)) := by
        rw [pow_eq_two_rpow 111 (by norm_num), pow_eq_two_rpow _ (by linarith)]
    _ ≤ (2 : ℝ) ^ (δ / 2 * n) * (2 : ℝ) ^ (δ / 2 * n) := by
        gcongr <;> first | norm_num | assumption
    _ = (2 : ℝ) ^ (δ * n) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem run_any {PRE ATT : Program} (hPd : Deterministic PRE) (hAd : Deterministic ATT)
    {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (outP : List ℤ)
    (hPo : Outputs PRE blankTape (instanceWords z τ) outP)
    (hshape : outP = noSolutionWords ∨ (∃ c : Fin n → Bool, outP = solutionWords c) ∨
      outP = contWords z τ)
    (hAv : outP = contWords z τ → ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        noSolutionWords ∨ ∃ c : Fin n → Bool,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        (solutionWords c)) :
    ∃ X, Outputs (Wprog PRE ATT).toProgram ω (instanceWords z τ) X ∧
      ((outP ≠ contWords z τ ∧ X = outP) ∨
       (outP = contWords z τ ∧ X = [0] ∧ ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
          Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
            [0]) ∨
       (outP = contWords z τ ∧ X ≠ [0] ∧ ∃ k < (padLen n / 6 + 1) * padLen n ^ 2,
          Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
            X)) := by
  have hPo' := hPo
  obtain ⟨tP, htP, -⟩ := hPo'
  have hPc : CostWithin PRE blankTape (instanceWords z τ)
      ((runFor PRE blankTape (instanceWords z τ) tP).cost : ℝ) := ⟨tP, htP, le_rfl⟩
  let tk : ℕ → ℕ := fun k => Classical.epsilon (fun t => Halted ATT
    (runFor ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) t))
  let Tk : ℕ → ℝ := fun k => ((runFor ATT blankTape
    (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) (tk k)).cost : ℝ)
  have hTA : 0 ≤ ∑ k ∈ Finset.range ((padLen n / 6 + 1) * padLen n ^ 2), Tk k :=
    Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
  have hAc : outP = contWords z τ → ∀ k < (padLen n / 6 + 1) * padLen n ^ 2,
      CostWithin ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        (∑ k ∈ Finset.range ((padLen n / 6 + 1) * padLen n ^ 2), Tk k) := by
    intro hc k hk
    have hex : ∃ t, Halted ATT
        (runFor ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k) t) := by
      rcases hAv hc k hk with ⟨t, h, -⟩ | ⟨c, t, h, -⟩ <;> exact ⟨t, h⟩
    exact ⟨tk k, Classical.epsilon_spec hex, Finset.single_le_sum (f := Tk)
      (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.2 hk)⟩
  obtain ⟨X, hX, hR, -⟩ := run_inst hPd hAd z τ ω outP hPo hshape _ _ (Nat.cast_nonneg _) hTA hPc
    hAv hAc
  exact ⟨X, hX, hR⟩

theorem solution_core (l r ξ ε : ℚ) (hadm : AdmissiblePair (l : ℝ) (r : ℝ)) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    SolvesSubsetSumIn (1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) := by
  have hl : (0 : ℚ) ≤ l := by exact_mod_cast hadm.1
  have hr : (0 : ℚ) ≤ r := by exact_mod_cast hadm.2.1
  have hξ4 : ξ ≤ 1 / 4 := by linarith
  have hε2 : (0 : ℚ) < ε / 2 := by linarith
  obtain ⟨ATT, hAd, N₁, hAval, hAcost, hAprob⟩ := reduction_attempt l r ξ (ε / 2) hadm hξ hlr hε2
  obtain ⟨PRE, hPd, htri, hPcost⟩ := reduction_preprocess ξ (ε / 2) hξ hξ4 hε2 (max N₁ 1)
  have hatt : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (k : ℕ),
      k < (padLen n / 6 + 1) * padLen n ^ 2 →
      ∃ w α β, w ≤ padLen n / 6 ∧ α < 2 ^ hashBits z τ ∧ β < 2 ^ hashBits z τ ∧
        attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k = attWords z τ w α β := by
    intro n z τ ω k hk
    refine ⟨_, _, _, ?_, decodeAlpha_lt _, decodeBeta_lt _, attIn_eq z τ ω _ _ k⟩
    rcases Nat.eq_zero_or_pos (padLen n ^ 2) with h0 | h0
    · rw [h0]; simp
    · have := (Nat.div_lt_iff_lt_mul h0).2 hk; omega
  have hpre : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ), ∃ outP,
      Outputs PRE blankTape (instanceWords z τ) outP ∧
      ((outP = noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨
        (∃ c, IsSolution z τ c ∧ outP = solutionWords c) ∨
        (outP = contWords z τ ∧ max N₁ 1 ≤ n ∧ ManySums (ξ : ℝ) z)) := by
    intro n z τ
    rcases htri n z τ with ⟨h, hn⟩ | ⟨c, hc, h⟩ | ⟨h, hN, hM⟩
    · exact ⟨_, h, Or.inl ⟨rfl, hn⟩⟩
    · exact ⟨_, h, Or.inr (Or.inl ⟨c, hc, rfl⟩)⟩
    · exact ⟨_, h, Or.inr (Or.inr ⟨rfl, hN, hM⟩)⟩
  have hshp : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (outP : List ℤ),
      ((outP = noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨
        (∃ c, IsSolution z τ c ∧ outP = solutionWords c) ∨
        (outP = contWords z τ ∧ max N₁ 1 ≤ n ∧ ManySums (ξ : ℝ) z)) →
      outP = noSolutionWords ∨ (∃ c : Fin n → Bool, outP = solutionWords c) ∨
        outP = contWords z τ := by
    rintro n z τ outP (⟨h, -⟩ | ⟨c, -, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, h⟩)
    · exact Or.inr (Or.inr h)
  have hAv : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (k : ℕ),
      k < (padLen n / 6 + 1) * padLen n ^ 2 →
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        noSolutionWords ∨ ∃ c, IsSolution z τ c ∧
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        (solutionWords c) := by
    intro n z τ ω k hk
    obtain ⟨w, α, β, hw, hα, hβ, he⟩ := hatt z τ ω k hk
    rw [he]; exact hAval n z τ w α β hw hα hβ
  have hAv' : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ω : ℕ → Bool) (k : ℕ),
      k < (padLen n / 6 + 1) * padLen n ^ 2 →
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        noSolutionWords ∨ ∃ c : Fin n → Bool,
      Outputs ATT blankTape (attIn (instanceWords z τ) ω (hashBits z τ) (padLen n ^ 2) k)
        (solutionWords c) := by
    intro n z τ ω k hk
    rcases hAv z τ ω k hk with h | ⟨c, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, h⟩
  have hnc : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ), noSolutionWords ≠ contWords z τ := by
    intro n z τ h; simp [noSolutionWords, contWords] at h
  have hsc : ∀ {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (c : Fin n → Bool),
      solutionWords c ≠ contWords z τ := by
    intro n z τ c h; simp [solutionWords, contWords] at h
  refine ⟨(Wprog PRE ATT).toProgram, ?_, ?_, ?_⟩
  ·
    intro n z τ ω
    obtain ⟨outP, hPo, hsh⟩ := hpre z τ
    obtain ⟨X, hX, hR⟩ := run_any hPd hAd z τ ω outP hPo (hshp z τ outP hsh)
      (fun _ k hk => hAv' z τ ω k hk)
    rcases hR with ⟨hne, hXo⟩ | ⟨-, hX0, -⟩ | ⟨-, hX0, k, hk, hXk⟩
    · rw [hXo] at hX
      rcases hsh with ⟨h, -⟩ | ⟨c, hc, h⟩ | ⟨h, -⟩
      · exact Or.inl (h ▸ hX)
      · exact Or.inr ⟨c, hc, h ▸ hX⟩
      · exact absurd h hne
    · rw [hX0] at hX; exact Or.inl hX
    · rcases hAv z τ ω k hk with h0 | ⟨c, hc, h1⟩
      · exact absurd (Outputs.unique hXk h0) hX0
      · exact Or.inr ⟨c, hc, (Outputs.unique hXk h1) ▸ hX⟩
  ·
    intro n z τ hyes
    obtain ⟨outP, hPo, hsh⟩ := hpre z τ
    rcases hsh with ⟨h, hno⟩ | ⟨c, hc, h⟩ | ⟨h, hN, hM⟩
    · obtain ⟨c, hc⟩ := hyes; exact absurd hc (hno c)
    · have hemp : {ω | Outputs (Wprog PRE ATT).toProgram ω (instanceWords z τ) noSolutionWords} =
          ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hω
        obtain ⟨X, hX, hR⟩ := run_any hPd hAd z τ ω outP hPo (Or.inr (Or.inl ⟨c, h⟩))
          (fun _ k hk => hAv' z τ ω k hk)
        have hXe := Outputs.unique hω hX
        rcases hR with ⟨-, hXo⟩ | ⟨hc', -⟩ | ⟨hc', -⟩
        · rw [hXo, h] at hXe; exact (solutionWords_facts c).2.2.2.1 hXe.symm
        · exact hsc z τ c (h ▸ hc')
        · exact hsc z τ c (h ▸ hc')
      rw [hemp, MeasureTheory.measure_empty]; exact bot_le
    · have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hN
      obtain ⟨w, hw, hprob⟩ := hAprob n (le_trans (le_max_left _ _) hN) z τ hyes
      have hBpos : 0 < padLen n ^ 2 := by have := le_padLen n; apply pow_pos; omega
      let F : Fin (padLen n ^ 2) → ℕ → ℕ → Prop := fun _ α β =>
        Outputs ATT blankTape (attWords z τ w α β) noSolutionWords
      have hsub : {ω | Outputs (Wprog PRE ATT).toProgram ω (instanceWords z τ) noSolutionWords} ⊆
          {ω | ∀ j : Fin (padLen n ^ 2),
            F j (decodeAlpha (tapeBlock ω (w * padLen n ^ 2 * (2 * hashBits z τ))
                (2 * hashBits z τ) j))
              (decodeBeta (tapeBlock ω (w * padLen n ^ 2 * (2 * hashBits z τ))
                (2 * hashBits z τ) j))} := by
        intro ω hω j
        obtain ⟨X, hX, hR⟩ := run_any hPd hAd z τ ω outP hPo (Or.inr (Or.inr h))
          (fun _ k hk => hAv' z τ ω k hk)
        have hXe := Outputs.unique hω hX
        rcases hR with ⟨hne, -⟩ | ⟨-, -, hall⟩ | ⟨-, hX0, -⟩
        · exact absurd h hne
        · have hk : w * padLen n ^ 2 + j < (padLen n / 6 + 1) * padLen n ^ 2 := by
            have := j.2; nlinarith
          have := hall _ hk
          rw [attIn_eq] at this
          have e1 : (w * padLen n ^ 2 + j) / padLen n ^ 2 = w := by
            rw [show w * padLen n ^ 2 + j = j + padLen n ^ 2 * w by ring,
              Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt j.2]; simp
          have e2 : (w * padLen n ^ 2 + j) % padLen n ^ 2 = j := by
            rw [show w * padLen n ^ 2 + j = j + padLen n ^ 2 * w by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
          rw [e1, e2] at this; exact this
        · exact absurd hXe.symm hX0
      have hδ0 : (0 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hδ1 : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
        linarith
      have hnB : n ^ 2 ≤ padLen n ^ 2 := Nat.pow_le_pow_left (le_padLen n) 2
      calc _ ≤ tapeMeasure _ := MeasureTheory.measure_mono hsub
        _ ≤ ENNReal.ofReal ((1 - 1 / (2 * (n : ℝ))) ^ (padLen n ^ 2)) :=
            tape_independent_attempts_failure (hashBits z τ) (padLen n ^ 2)
              (w * padLen n ^ 2 * (2 * hashBits z τ)) F (1 / (2 * (n : ℝ))) (fun _ => hprob)
        _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 2)) :=
            ENNReal.ofReal_le_ofReal (le_trans (pow_le_pow_of_le_one hδ0 hδ1 hnB)
              (tape_attempts_exp_bound n hn1))
  ·
    intro B hB
    obtain ⟨CP, NP, hCP, hP⟩ := hPcost B hB
    obtain ⟨CA, NA, hCA, hA⟩ := hAcost B hB
    obtain ⟨N3, hN3⟩ := subexp_poly B hB 27 ((ε : ℝ) / 2) (by positivity)
    refine ⟨10 ^ 19 * (1 + CP + CA), max (max NP NA) N3, by positivity, ?_⟩
    intro n hn z τ hbits ω
    have hnP : NP ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnA : NA ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N3 ≤ n := le_trans (le_max_right _ _) hn
    have he₂ : (0 : ℝ) ≤ 1 / 2 - (ξ : ℝ) / 9 + ((ε / 2 : ℚ) : ℝ) := by
      have : (ξ : ℝ) ≤ 1 / 4 := by
        have h := (Rat.cast_le (K := ℝ)).2 hξ4; push_cast at h; exact h
      have : (0 : ℝ) < ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast hε2
      linarith
    have hE : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + ((ε / 2 : ℚ) : ℝ)) * n) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    obtain ⟨outP, hPo, hsh⟩ := hpre z τ
    obtain ⟨X, -, -, hXc⟩ := run_inst hPd hAd z τ ω outP hPo (hshp z τ outP hsh)
      (CP * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + ((ε / 2 : ℚ) : ℝ)) * n))
      (CA * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + ((ε / 2 : ℚ) : ℝ)) * n))
      (by positivity) (by positivity) (hP n hnP z τ hbits) (fun _ k hk => hAv' z τ ω k hk)
      (fun hc k hk => by
        obtain ⟨w, α, β, hw, hα, hβ, he⟩ := hatt z τ ω k hk
        rw [he]
        have hMany : ManySums (ξ : ℝ) z := by
          rcases hsh with ⟨h, -⟩ | ⟨c, -, h⟩ | ⟨-, -, hM⟩
          · exact absurd (h.symm.trans hc) (hnc z τ)
          · exact absurd (h.symm.trans hc) (hsc z τ c)
          · exact hM
        exact hA n hnA z τ hbits hMany w hw α hα β hβ)
    refine hXc.mono ?_
    have hbB : (instanceBits z τ : ℝ) ≤ B n := by exact_mod_cast hbits
    have hb : ((instanceBits z τ : ℝ) + 110) ^ 27 ≤ (2 : ℝ) ^ ((ε : ℝ) / 2 * n) :=
      le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 27) (hN3 n hn3)
    set E := (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + ((ε / 2 : ℚ) : ℝ)) * n) with hEdef
    have h1 : 1 + CP * E + CA * E ≤ (1 + CP + CA) * E := by nlinarith
    calc 10 ^ 19 * ((instanceBits z τ : ℝ) + 110) ^ 27 * (1 + CP * E + CA * E)
        ≤ 10 ^ 19 * (2 : ℝ) ^ ((ε : ℝ) / 2 * n) * ((1 + CP + CA) * E) := by
          gcongr
      _ = 10 ^ 19 * (1 + CP + CA) * ((2 : ℝ) ^ ((ε : ℝ) / 2 * n) * E) := by ring
      _ = 10 ^ 19 * (1 + CP + CA) * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n) := by
          rw [hEdef, ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring

end TOP
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum in
theorem solution (l r ξ ε : ℚ) (hadm : AdmissiblePair (l : ℝ) (r : ℝ)) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    SolvesSubsetSumIn (1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) :=
  TOP.solution_core l r ξ ε hadm hξ hlr hε
