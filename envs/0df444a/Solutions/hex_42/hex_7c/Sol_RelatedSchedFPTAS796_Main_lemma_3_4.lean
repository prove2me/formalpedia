-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T11:04:57.764928+00:00
-- url     : https://prove2.me/submissions/3aeeee5b-3353-4ccd-8a98-dd3e8aadc155

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_03.hex_b4.Def_RelatedSchedFPTAS796_Main_Model
import Definitions.hex_e3.hex_cc.Def_RelatedSchedFPTAS796_Main_Machine
import Definitions.hex_f4.hex_20.Def_RelatedSchedFPTAS796_Main_Problems

set_option autoImplicit false

open MatroidSensOracle MeasureTheory Pointwise
open RelatedSchedFPTAS796.Main

-- The single machine receives every job. The program reads the jobs backwards and uses negative
-- addresses for its registers, keeping the input untouched until it writes the output triple.
private def sumProgram : List Instr :=
  [.one (-1), .add (-2) (-1) (-1), .sub (-3) 1 (-1), .sub (-4) (-5) (-1),
    .bltz (-3) 10, .add (-7) (-3) (-2), .load (-7) (-7), .add (-6) (-6) (-7),
    .sub (-3) (-3) (-1), .bltz (-4) 4,
    .one 0, .add 1 (-6) (-5), .one 2, .halt]

private def sumFuel : ℕ → ℕ
  | 0 => 5
  | n + 1 => sumFuel n + 6

private theorem sumFuel_eq (n : ℕ) : sumFuel n = 6 * n + 5 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFuel, ih, Nat.mul_succ]

private theorem int_word {w : ℕ} (hw : 0 < w) {z : ℤ}
    (hl : -((2 : ℤ) ^ (w - 1)) ≤ z) (hu : z < (2 : ℤ) ^ (w - 1)) :
    (BitVec.ofInt w z).toInt = z := by
  exact BitVec.toInt_ofInt_eq_self hw hl hu

private theorem word_sub {w : ℕ} (x y : ℤ) :
    BitVec.ofInt w x - BitVec.ofInt w y = BitVec.ofInt w (x - y) := by
  simp [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]

private theorem exec_sum_loop {w : ℕ} (hw : 0 < w) (v : ℕ → ℕ) (ω : Coins)
    (n a : ℕ) (mem : ℤ → BitVec w)
    (haddr : (n : ℤ) + 2 < (2 : ℤ) ^ (w - 1))
    (hone : mem (-1) = BitVec.ofInt w 1)
    (htwo : mem (-2) = BitVec.ofInt w 2)
    (hrem : mem (-3) = BitVec.ofInt w ((n : ℤ) - 1))
    (hneg : mem (-4) = BitVec.ofInt w (-1))
    (hzero : mem (-5) = 0) (hacc : mem (-6) = BitVec.ofInt w (a : ℤ))
    (hjobs : ∀ i < n, mem ((i : ℤ) + 2) = BitVec.ofInt w (v i : ℤ)) :
    ∃ out : ℤ → BitVec w,
      exec sumProgram ω (sumFuel n) 4 0 mem = some out ∧
      out 0 = 1 ∧ out 1 = BitVec.ofInt w ((a + ∑ i ∈ Finset.range n, v i : ℕ) : ℤ) ∧ out 2 = 1 := by
  have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction n generalizing a mem with
  | zero =>
    have hremInt : (mem (-3)).toInt = -1 := by
      rw [hrem, int_word hw] <;> omega
    simp [sumFuel, exec, sumProgram, hremInt, hacc, hzero]
  | succ n ih =>
    have haddr' : ((n : ℕ) : ℤ) + 2 < (2 : ℤ) ^ (w - 1) := by omega
    have hlast : mem ((n : ℤ) + 2) = BitVec.ofInt w (v n : ℤ) := hjobs n (by omega)
    have hremEq : mem (-3) = BitVec.ofInt w (n : ℤ) := by
      rw [hrem]
      congr 1
      omega
    let mem' : ℤ → BitVec w := fun j =>
      if j = -3 then BitVec.ofInt w ((n : ℤ) - 1)
      else if j = -6 then BitVec.ofInt w ((a + v n : ℕ) : ℤ)
      else if j = -7 then BitVec.ofInt w (v n : ℤ)
      else mem j
    have hstep : exec sumProgram ω (sumFuel (n + 1)) 4 0 mem =
        exec sumProgram ω (sumFuel n) 4 0 mem' := by
      have hadd : BitVec.ofInt w (n : ℤ) + BitVec.ofInt w 2 = BitVec.ofInt w ((n : ℤ) + 2) :=
        (BitVec.ofInt_add _ _).symm
      have hsum : BitVec.ofInt w (a : ℤ) + BitVec.ofInt w (v n : ℤ) =
          BitVec.ofInt w ((a + v n : ℕ) : ℤ) := by rw [← BitVec.ofInt_add, Nat.cast_add]
      have hsub : BitVec.ofInt w (n : ℤ) - BitVec.ofInt w 1 = BitVec.ofInt w ((n : ℤ) - 1) :=
        word_sub _ _
      have hnegInt : (mem (-4)).toInt = -1 := by
        rw [hneg, int_word hw] <;> omega
      have hnonneg : ¬ (mem (-3)).toInt < 0 := by
        rw [hremEq, int_word hw] <;> omega
      have hnotAddr : (n : ℤ) + 2 ≠ -7 := by omega
      change exec sumProgram ω ((((((sumFuel n + 1) + 1) + 1) + 1) + 1) + 1) 4 0 mem = _
      conv_lhs =>
        rw [exec]
        simp only [sumProgram, List.getD_cons_zero, List.getD_cons_succ, hnonneg, if_false]
        rw [exec]
        simp only [List.getD_cons_zero, List.getD_cons_succ, hremEq, htwo, hadd]
        rw [exec]
        simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ, if_true,
          if_false, int_word hw (z := (n : ℤ) + 2) (by omega) haddr', hnotAddr, hlast]
        rw [exec]
        simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ, if_true, if_false,
          hacc, hsum]
        rw [exec]
        simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ, if_true, if_false,
          hone, hremEq, hsub]
        rw [exec]
        simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ, if_true, if_false,
          hnegInt]
      congr 1
      funext j
      by_cases hj : j = -7 <;> simp [mem', hj]
    obtain ⟨out, hout, h0, h1, h2⟩ := ih (a + v n) mem' haddr'
      (by simp [mem', hone]) (by simp [mem', htwo]) (by simp [mem'])
      (by simp [mem', hneg]) (by simp [mem', hzero]) (by simp [mem']) (by
        intro i hi
        have hi3 : (i : ℤ) + 2 ≠ -3 := by omega
        have hi6 : (i : ℤ) + 2 ≠ -6 := by omega
        have hi7 : (i : ℤ) + 2 ≠ -7 := by omega
        simp [mem', hi3, hi6, hi7, hjobs i (by omega : i < n + 1)])
    refine ⟨out, hstep.trans hout, h0, ?_, h2⟩
    rw [h1, Finset.sum_range_succ]
    congr 2
    omega

private theorem moreFuel {w : ℕ} (P : List Instr) (ω : Coins)
    (fuel extra pc coin : ℕ) (mem out : ℤ → BitVec w)
    (h : exec P ω fuel pc coin mem = some out) :
    exec P ω (fuel + extra) pc coin mem = some out := by
  induction fuel generalizing pc coin mem with
  | zero => simp [exec] at h
  | succ fuel ih =>
      cases hi : P.getD pc Instr.halt <;>
        rw [exec] at h <;> rw [Nat.succ_add, exec] <;> simp only [hi] at h ⊢ <;>
        first | exact ih _ _ _ h | exact h

private theorem le_maxWord_of_mem {ws : List ℤ} {x : ℤ} (hx : x ∈ ws) :
    x.natAbs ≤ maxWord ws := by
  induction ws with
  | nil => simp at hx
  | cons a ws ih =>
    simp only [List.mem_cons] at hx
    simp only [maxWord, List.map_cons, List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem exactWorkSingleton (J : List ℕ) :
    workProfiles 1 (jobsOf J) = {fun _ : Fin 1 => ((∑ i ∈ Finset.range J.length, J.getD i 0 : ℕ) : ℝ)} := by
  have hwork (σ : Fin J.length → Fin 1) :
      workProfile (jobsOf J) σ = fun _ => ((∑ i ∈ Finset.range J.length, J.getD i 0 : ℕ) : ℝ) := by
    funext k
    simp only [workProfile, jobsOf]
    have hf : Finset.univ.filter (fun j : Fin J.length => σ j = k) = Finset.univ := by
      ext j
      simp [Subsingleton.elim (σ j) k]
    rw [hf, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (J.getD i 0 : ℝ))]
    apply Finset.sum_congr rfl
    intro j _
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  ext x
  simp only [workProfiles, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact hwork σ
  · intro hx
    exact ⟨fun _ => 0, (hwork _).trans hx.symm⟩

private theorem completeProfileOne : CompleteProfileSolvable 1 := by
  intro a
  refine ⟨sumProgram, 4, 9, 0, ?_⟩
  intro ℓ J t q hadm w hwidth
  let ws := completeInput ℓ J t q
  let v (i : ℕ) := J.getD i 0
  let M := maxWord ws
  let B := J.length + M + 2
  let k := Nat.log2 B + 1
  let total := ∑ i ∈ Finset.range J.length, v i
  have hcastList : (List.map (fun x : ℤ => x) (do let a ← J; pure (a : ℤ))) =
      J.map (fun x : ℕ => (x : ℤ)) := by
    rw [List.map_id']
    exact (@List.map_eq_flatMap ℕ ℤ (fun x : ℕ => (x : ℤ)) J).symm
  have hwsForm : ws = (ℓ : ℤ) :: (J.length : ℤ) ::
      (J.map (fun x : ℕ => (x : ℤ)) ++ ratVecWords t ++ ratWords q) := by
    simp only [ws, completeInput, hcastList]
  change 4 * k ≤ w at hwidth
  have hw : 0 < w := by dsimp [k] at hwidth; omega
  have hB : B < 2 ^ k := Nat.lt_log2_self
  have hpow : 2 ^ k * 2 ^ k ≤ 2 ^ (w - 1) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [k] at hwidth ⊢
    omega
  have hcap : B * B < 2 ^ (w - 1) := by
    refine lt_of_lt_of_le ?_ hpow
    gcongr
  have htwoB : 2 ≤ B := by dsimp [B]; omega
  have hbmul : B ≤ B * B := by nlinarith
  -- The signed indirect addresses and the unsigned accumulator both fit into a word.
  have hposSigned : (J.length : ℤ) + 2 < (2 : ℤ) ^ (w - 1) := by
    have hbound : J.length + 2 < 2 ^ (w - 1) :=
      lt_of_le_of_lt (le_trans (by dsimp [B]; omega) hbmul) hcap
    exact_mod_cast hbound
  have hv (i : ℕ) (hi : i < J.length) : v i ≤ M := by
    have hmem : v i ∈ J := by
      change J.getD i 0 ∈ J
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hws : (v i : ℤ) ∈ ws := by
      rw [hwsForm, List.append_assoc]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨v i, hmem, rfl⟩)))
    simpa using le_maxWord_of_mem hws
  have htotal : total < 2 ^ w := by
    have h₀ : total ≤ J.length * M := by
      dsimp [total]
      calc
        (∑ i ∈ Finset.range J.length, v i) ≤ ∑ _i ∈ Finset.range J.length, M := by
          apply Finset.sum_le_sum
          intro i hi
          exact hv i (Finset.mem_range.1 hi)
        _ = _ := by simp
    exact lt_of_le_of_lt (h₀.trans (Nat.mul_le_mul (by dsimp [B]; omega) (by dsimp [B]; omega)))
      (hcap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  let input : ℤ → BitVec w := loadWords w ws
  have hinput1 : input 1 = BitVec.ofInt w (J.length : ℤ) := rfl
  have hinput (i : ℕ) (hi : i < J.length) :
      input ((i : ℤ) + 2) = BitVec.ofInt w (v i : ℤ) := by
    have hz : ¬ (i : ℤ) + 2 < 0 := by omega
    have hnat : ((i : ℤ) + 2).toNat = i + 2 := by omega
    have hlist : i < (J.map (fun x : ℕ => (x : ℤ))).length := by simpa using hi
    simp only [input, loadWords, hz, if_false, hnat, hwsForm, List.getD_cons_succ, List.append_assoc]
    rw [List.getD_append _ _ _ _ hlist]
    exact congrArg (BitVec.ofInt w) (List.getD_map J 0 (fun x : ℕ => (x : ℤ)))
  let start : ℤ → BitVec w := fun j =>
    if j = -1 then BitVec.ofInt w 1
    else if j = -2 then BitVec.ofInt w 2
    else if j = -3 then BitVec.ofInt w ((J.length : ℤ) - 1)
    else if j = -4 then BitVec.ofInt w (-1) else input j
  have hexec (ω : Coins) :
      exec sumProgram ω (sumFuel J.length + 4) 0 0 input =
      exec sumProgram ω (sumFuel J.length) 4 0 start := by
    have hadd : (1 : BitVec w) + 1 = BitVec.ofInt w 2 := (BitVec.ofInt_add 1 1).symm
    have hminus : input (-5) - (1 : BitVec w) = BitVec.ofInt w (-1) := by
      change BitVec.ofInt w 0 - BitVec.ofInt w 1 = BitVec.ofInt w (-1)
      exact word_sub 0 1
    have hinitRem : BitVec.ofInt w (J.length : ℤ) - (1 : BitVec w) =
        BitVec.ofInt w ((J.length : ℤ) - 1) := word_sub (J.length : ℤ) 1
    change exec sumProgram ω ((((sumFuel J.length + 1) + 1) + 1) + 1) 0 0 input = _
    conv_lhs =>
      rw [exec]
      simp only [sumProgram, List.getD_cons_zero, List.getD_cons_succ]
      rw [exec]
      simp only [List.getD_cons_zero, List.getD_cons_succ, if_true, hadd]
      rw [exec]
      simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ,
        if_false, if_true, hinput1, hinitRem]
      rw [exec]
      simp (config := { decide := true }) only [List.getD_cons_zero, List.getD_cons_succ,
        if_false, if_true, hminus]
    congr 1
    funext j
    by_cases h₁ : j = -1 <;> by_cases h₂ : j = -2 <;>
      by_cases h₃ : j = -3 <;> by_cases h₄ : j = -4 <;>
      simp (config := { decide := true }) [start, h₁, h₂, h₃, h₄]
  let T : ℝ := 9 * ((J.length : ℝ) + (1 / epsOf ℓ) ^ (1 - 1)) *
    polylog3 J.length (epsOf ℓ) q 0
  have hfuel : sumFuel J.length + 4 ≤ ⌊T⌋₊ := by
    apply Nat.le_floor
    simp [T, polylog3, sumFuel_eq]
    nlinarith
  let δ (i : Fin 1) := 9 * epsOf ℓ * (t i : ℝ) * polylog3 J.length (epsOf ℓ) q 0
  have hδ (i : Fin 1) : 0 ≤ δ i := by
    have ht : (0 : ℝ) < t i := by exact_mod_cast (hadm.2.2.2.1 i).1
    simp only [δ, epsOf, polylog3, pow_zero, mul_one]
    positivity
  have hall : ∀ ω : Coins, ∃ mem, runFor sumProgram w ws T ω = some mem ∧
      outCount mem = 1 ∧ outRatSet 1 mem = workProfiles 1 (jobsOf J) := by
    intro ω
    have hmpos (i : ℕ) (hi : i < J.length) :
        start ((i : ℤ) + 2) = BitVec.ofInt w (v i : ℤ) := by
      have h₁ : (i : ℤ) + 2 ≠ -1 := by omega
      have h₂ : (i : ℤ) + 2 ≠ -2 := by omega
      have h₃ : (i : ℤ) + 2 ≠ -3 := by omega
      have h₄ : (i : ℤ) + 2 ≠ -4 := by omega
      simp [start, h₁, h₂, h₃, h₄, hinput i hi]
    obtain ⟨mem, hmem, h0, h1, h2⟩ := exec_sum_loop hw v ω J.length 0 start hposSigned
      (by simp [start]) (by simp [start]) (by simp [start]) (by simp [start])
      (by rfl) (by rfl) hmpos
    have hrun : exec sumProgram ω (sumFuel J.length + 4) 0 0 input = some mem :=
      (hexec ω).trans hmem
    have hcount : outCount mem = 1 := by
      simp [outCount, h0, BitVec.toNat_one hw]
    refine ⟨mem, ?_, hcount, ?_⟩
    · obtain ⟨extra, hten⟩ := Nat.exists_eq_add_of_le hfuel
      simpa only [runFor, hten] using moreFuel sumProgram ω (sumFuel J.length + 4) extra 0 0 input mem hrun
    · rw [exactWorkSingleton]
      have h1Nat : (mem 1).toNat = total := by
        rw [h1, Nat.zero_add]
        change (BitVec.ofInt w (total : ℤ)).toNat = total
        rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotal]
      have h2Nat : (mem 2).toNat = 1 := by
        rw [h2.trans h0.symm]
        exact hcount
      have hout : outRatVec 1 mem 0 = fun _ => (total : ℝ) := by
        funext i
        rw [show i = 0 from Subsingleton.elim _ _]
        change ((mem 1).toNat : ℝ) / ((mem 2).toNat : ℝ) = total
        rw [h1Nat, h2Nat, Nat.cast_one, div_one]
      ext x
      simp only [outRatSet, Set.mem_ofPred_eq, hcount, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [show r = 0 by omega, hout]
      · intro hx
        exact ⟨0, by decide, hx.trans hout.symm⟩
  constructor
  · intro ω
    obtain ⟨mem, hrun, hcount, _⟩ := hall ω
    exact ⟨mem, hrun, by simp [hcount, polylog3]⟩
  · change FailsAtMost sumProgram w ws T (fun mem => ApproxAdd (workProfiles 1 (jobsOf J))
      (outRatSet 1 mem) (Set.Icc 0 (fun i => (t i : ℝ))) δ) q
    -- The reverse condition of ApproxAdd can use any genuine work profile, even outside the box.
    have hgood (ω : Coins) : ∃ mem, runFor sumProgram w ws T ω = some mem ∧
        ApproxAdd (workProfiles 1 (jobsOf J)) (outRatSet 1 mem) (Set.Icc 0 (fun i => (t i : ℝ))) δ := by
      obtain ⟨mem, hrun, _, hout⟩ := hall ω
      refine ⟨mem, hrun, ?_⟩
      rw [hout, exactWorkSingleton]
      refine ⟨Set.finite_singleton _, ?_, Set.finite_singleton _, ?_, ?_, ?_⟩
      · intro x hx i
        rw [Set.mem_singleton_iff.mp hx]
        positivity
      · intro x hx i
        rw [Set.mem_singleton_iff.mp hx]
        positivity
      · intro x hx
        exact ⟨x, hx.1, fun i => sub_le_self _ (hδ i), fun i => le_add_of_nonneg_right (hδ i)⟩
      · intro x hx
        exact ⟨x, hx, fun i => sub_le_self _ (hδ i), fun i => le_add_of_nonneg_right (hδ i)⟩
    have hbad : {ω : Coins | ¬ ∃ mem, runFor sumProgram w ws T ω = some mem ∧
        ApproxAdd (workProfiles 1 (jobsOf J)) (outRatSet 1 mem) (Set.Icc 0 (fun i => (t i : ℝ))) δ} = ∅ := by
      ext ω
      simp [hgood ω]
    rw [FailsAtMost, hbad, measure_empty]
    positivity

private theorem sumLowerBoundAfterOmittingLargest {d : ℕ} (hd : 0 < d)
    (κ : Fin (d + 1) → ℝ) (hκ : ∀ i : Fin d, κ i.castSucc ≤ κ (Fin.last d)) :
    ((d : ℝ) + 1) / d * (∑ i : Fin d, κ i.castSucc) ≤ ∑ i : Fin (d + 1), κ i := by
  have hsum : (∑ i : Fin d, κ i.castSucc) ≤ d * κ (Fin.last d) := calc
    _ ≤ ∑ _i : Fin d, κ (Fin.last d) := Finset.sum_le_sum (fun i _ => hκ i)
    _ = _ := by simp
  rw [Fin.sum_univ_castSucc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  nlinarith

private theorem relativeBoxRatio {d m : ℕ} (hd : 0 < d) (hdm : d + 1 ≤ m) :
    (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2) ≤ (2 * (d : ℝ) + 1) / (2 * (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm' : (d : ℝ) + 1 ≤ m := by exact_mod_cast hdm
  have hden₁ : (0 : ℝ) < 2 * (m : ℝ) - 2 := by linarith
  have hden₂ : (0 : ℝ) < 2 * (d : ℝ) := by linarith
  apply (div_le_div_iff₀ hden₁ hden₂).2
  nlinarith

private theorem restoredCoordinateBounds {d : ℕ} (total : ℝ) (x y δ : Fin d → ℝ)
    (hnonneg : 0 ≤ total - ∑ i, y i) (hclose : ∀ i, |x i - y i| ≤ δ i) :
    0 ≤ total - (∑ i, x i) + (∑ i, δ i) ∧
      |(total - (∑ i, x i) + (∑ i, δ i)) - (total - ∑ i, y i)| ≤ 2 * (∑ i, δ i) := by
  have hupper : (∑ i, x i) ≤ (∑ i, y i) + (∑ i, δ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (hclose i)).2])
  have hlower : (∑ i, y i) - (∑ i, δ i) ≤ ∑ i, x i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (hclose i)).1])
  have hδ : 0 ≤ ∑ i, δ i := Finset.sum_nonneg (fun i _ => (abs_nonneg _).trans (hclose i))
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem workProfileTotal {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    (∑ i, workProfile p σ i) = ∑ j, p j := by
  classical
  simp only [workProfile, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem completePartialWork {n d : ℕ} (p : Fin n → ℝ) (σ : Fin n → Option (Fin d)) :
    ∃ y ∈ workProfiles (d + 1) p, (∀ i : Fin d, y i.castSucc = partialProfile p σ i) ∧
      y (Fin.last d) = (∑ j, p j) - ∑ i, partialProfile p σ i := by
  classical
  let τ : Fin n → Fin (d + 1) := fun j => (σ j).elim (Fin.last d) Fin.castSucc
  have hproj (i : Fin d) : workProfile p τ i.castSucc = partialProfile p σ i := by
    have heq (j : Fin n) : (τ j = i.castSucc) ↔ (σ j = some i) := by
      cases hs : σ j with
      | none => simp [τ, hs, Ne.symm (Fin.castSucc_ne_last i)]
      | some k => simp [τ, hs]
    simp only [workProfile, partialProfile, heq]
  refine ⟨workProfile p τ, ⟨τ, rfl⟩, hproj, ?_⟩
  have htotal := workProfileTotal p τ
  rw [Fin.sum_univ_castSucc] at htotal
  simp_rw [hproj] at htotal
  linarith

private theorem projectCompleteWork {n d : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin (d + 1)) :
    (fun i : Fin d => workProfile p σ i.castSucc) ∈ partialProfiles d p := by
  classical
  let τ : Fin n → Option (Fin d) := fun j => Fin.lastCases none some (σ j)
  refine ⟨τ, ?_⟩
  funext i
  have heq (j : Fin n) : (τ j = some i) ↔ (σ j = i.castSucc) := by
    dsimp only [τ]
    generalize σ j = k
    induction k using Fin.lastCases with
    | last => simp [Ne.symm (Fin.castSucc_ne_last i)]
    | cast k => simp
  simp only [workProfile, partialProfile, heq]

private theorem restoreApproximateWork {n d : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (x δ : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (σ : Fin n → Option (Fin d))
    (hclose : ∀ i, |x i - partialProfile p σ i| ≤ δ i) :
    let z : Fin (d + 1) → ℝ := Fin.snoc x ((∑ j, p j) - (∑ i, x i) + (∑ i, δ i))
    (∀ i, 0 ≤ z i) ∧ ∃ y ∈ workProfiles (d + 1) p,
      (∀ i : Fin d, |z i.castSucc - y i.castSucc| ≤ δ i) ∧
        |z (Fin.last d) - y (Fin.last d)| ≤ 2 * (∑ i, δ i) := by
  dsimp only
  obtain ⟨y, hy, hproj, hlast⟩ := completePartialWork p σ
  have hy' : 0 ≤ y (Fin.last d) := by
    obtain ⟨τ, rfl⟩ := hy
    exact Finset.sum_nonneg (fun j _ => hp j)
  rw [hlast] at hy'
  obtain ⟨hn, herr⟩ := restoredCoordinateBounds (∑ j, p j) x (partialProfile p σ) δ hy' hclose
  refine ⟨?_, y, hy, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hn
    | cast i => simpa only [Fin.snoc_castSucc] using hx i
  · intro i
    simpa only [Fin.snoc_castSucc, hproj] using hclose i
  · simpa only [Fin.snoc_last, hlast] using herr

private theorem geometricProfileInterval {r ε x t : ℝ} (hr : 1 < r) (hε : 0 < ε)
    (hx : 1 / ε ≤ x) (ht : x ≤ t) :
    ∃ k : ℕ, r ^ k / ε ≤ x ∧ x < r ^ (k + 1) / ε ∧ (k : ℝ) ≤ Real.logb r (t * ε) := by
  let k := ⌊Real.logb r (x * ε)⌋₊
  have hxe : 1 ≤ x * ε := (div_le_iff₀ hε).1 hx
  have hxe' : 0 < x * ε := zero_lt_one.trans_le hxe
  have hlog : 0 ≤ Real.logb r (x * ε) := Real.logb_nonneg hr hxe
  have hk : (k : ℝ) ≤ Real.logb r (x * ε) := Nat.floor_le hlog
  have hk' : Real.logb r (x * ε) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k, (div_le_iff₀ hε).2 ?_, (lt_div_iff₀ hε).2 ?_, ?_⟩
  · rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le hr hxe').1 hk
  · rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact (Real.logb_lt_iff_lt_rpow hr hxe').1 hk'
  · exact hk.trans (Real.logb_le_logb_of_le hr hxe' (mul_le_mul_of_nonneg_right ht hε.le))

private theorem geometricProfileIntervalCount {r : ℝ} (hr : 1 < r) (a : ℕ) (ha : 0 < a) :
    ∃ D : ℕ, ∀ ℓ : ℕ, ∀ x t : ℝ,
      1 / epsOf ℓ ≤ x → x ≤ t → t ≤ (a : ℝ) * 4 ^ ℓ →
      ∃ k ≤ D * (ℓ + 1), r ^ k / epsOf ℓ ≤ x ∧ x < r ^ (k + 1) / epsOf ℓ ∧
        1 ≤ r ^ k ∧ r ^ k ≤ (a : ℝ) / epsOf ℓ := by
  let D := ⌈max (Real.logb r (a : ℝ)) (Real.logb r 2)⌉₊
  have hDa : Real.logb r (a : ℝ) ≤ D := (le_max_left _ _).trans (Nat.le_ceil _)
  have hD2 : Real.logb r 2 ≤ D := (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨D, ?_⟩
  intro ℓ x t hx hxt ht
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  obtain ⟨k, hleft, hright, hk⟩ := geometricProfileInterval hr hε hx hxt
  have hpow : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hscale : epsOf ℓ * (4 : ℝ) ^ ℓ = (2 : ℝ) ^ ℓ := calc
    _ = ((2 : ℝ) ^ ℓ)⁻¹ * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) := by rw [epsOf, ← mul_pow]; norm_num
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]
  have hcap : t * epsOf ℓ ≤ (a : ℝ) * 2 ^ ℓ := calc
    _ ≤ ((a : ℝ) * 4 ^ ℓ) * epsOf ℓ := mul_le_mul_of_nonneg_right ht hε.le
    _ = (a : ℝ) * (epsOf ℓ * 4 ^ ℓ) := by ring
    _ = _ := by rw [hscale]
  have hte : 0 < t * epsOf ℓ := by
    have hprod : 1 ≤ x * epsOf ℓ := (div_le_iff₀ hε).1 hx
    exact zero_lt_one.trans_le (hprod.trans (mul_le_mul_of_nonneg_right hxt hε.le))
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hkD : k ≤ D * (ℓ + 1) := by
    have hcast : (k : ℝ) ≤ (D : ℝ) * ((ℓ : ℝ) + 1) := calc
      _ ≤ Real.logb r (t * epsOf ℓ) := hk
      _ ≤ Real.logb r ((a : ℝ) * 2 ^ ℓ) := Real.logb_le_logb_of_le hr hte hcap
      _ = Real.logb r (a : ℝ) + (ℓ : ℝ) * Real.logb r 2 := by
        rw [Real.logb_mul haR.ne' hpow.ne', Real.logb_pow]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hD2 (Nat.cast_nonneg (α := ℝ) ℓ)]
    exact_mod_cast hcast
  have hkA : r ^ k ≤ (a : ℝ) / epsOf ℓ := by
    have hk₁ := (div_le_iff₀ hε).1 hleft
    have hk₂ := (hk₁.trans (mul_le_mul_of_nonneg_right hxt hε.le)).trans hcap
    simpa [epsOf] using hk₂
  exact ⟨k, hkD, hleft, hright, one_le_pow₀ hr.le, hkA⟩

private theorem integralWorkBelowMinimum {m ℓ : ℕ} (J : List ℕ) (hJ : JobsInRange ℓ J)
    (σ : Fin J.length → Fin m) (i : Fin m)
    (hi : workProfile (jobsOf J) σ i < 1 / epsOf ℓ) :
    workProfile (jobsOf J) σ i = 0 := by
  let used := Finset.univ.filter fun j : Fin J.length => σ j = i
  have hsmall : workProfile (jobsOf J) σ i < (2 : ℝ) ^ ℓ := by simpa [epsOf] using hi
  have hempty : used = ∅ := by
    by_contra hn
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hn
    have hget : J.get j ∈ J := List.getElem_mem j.isLt
    have hjob : (2 : ℝ) ^ ℓ ≤ jobsOf J j := by
      change (2 : ℝ) ^ ℓ ≤ (J.get j : ℝ)
      exact_mod_cast (hJ (J.get j) hget).1
    have htotal : jobsOf J j ≤ ∑ v ∈ used, jobsOf J v :=
      Finset.single_le_sum (fun v _ => by unfold jobsOf; positivity) hj
    change workProfile (jobsOf J) σ i < _ at hsmall
    exact (hjob.trans htotal).not_gt hsmall
  change (∑ j ∈ used, jobsOf J j) = 0
  simp [hempty]

private noncomputable def insertZeroCoordinates {k m : ℕ} (e : Fin k ↪ Fin m) (y : Fin k → ℝ) :
    Fin m → ℝ := by
  classical
  exact fun i => if h : i ∈ Set.range e then y (Classical.choose h) else 0

private theorem insertZeroCoordinates_apply {k m : ℕ} (e : Fin k ↪ Fin m) (y : Fin k → ℝ) (i : Fin k) :
    insertZeroCoordinates e y (e i) = y i := by
  classical
  have h : e i ∈ Set.range e := ⟨i, rfl⟩
  unfold insertZeroCoordinates
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

private theorem insertZeroCoordinates_eq_workProfile {n k m : ℕ} (e : Fin k ↪ Fin m)
    (p : Fin n → ℝ) (σ : Fin n → Fin k) :
    insertZeroCoordinates e (workProfile p σ) = workProfile p (e ∘ σ) := by
  classical
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hi
    rw [insertZeroCoordinates_apply]
    simp only [workProfile, Function.comp_apply, e.injective.eq_iff]
  · have hfilter : (Finset.univ.filter fun j : Fin n => (e ∘ σ) j = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro j hj
      exact hi ⟨σ j, (Finset.mem_filter.1 hj).2⟩
    simp only [insertZeroCoordinates, dif_neg hi, workProfile, hfilter, Finset.sum_empty]

private theorem workProfilesOnCoordinates {n k m : ℕ} (e : Fin k ↪ Fin m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    insertZeroCoordinates e '' workProfiles k p =
      {y | y ∈ workProfiles m p ∧ ∀ i ∉ Set.range e, y i = 0} := by
  classical
  ext y
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨⟨e ∘ σ, (insertZeroCoordinates_eq_workProfile e p σ).symm⟩, ?_⟩
    intro i hi
    simp [insertZeroCoordinates, hi]
  · rintro ⟨⟨σ, rfl⟩, hσ⟩
    have hr (j : Fin n) : σ j ∈ Set.range e := by
      by_contra hj
      have hmem : j ∈ Finset.univ.filter (fun j' => σ j' = σ j) := by simp
      have hle : p j ≤ workProfile p σ (σ j) :=
        Finset.single_le_sum (fun v _ => (hp v).le) hmem
      have hzero := hσ (σ j) hj
      linarith [hp j]
    let τ : Fin n → Fin k := fun j => Classical.choose (hr j)
    have he : e ∘ τ = σ := by
      funext j
      exact Classical.choose_spec (hr j)
    exact ⟨workProfile p τ, ⟨τ, rfl⟩, by rw [insertZeroCoordinates_eq_workProfile, he]⟩

private theorem sumJobsOf (J : List ℕ) : (∑ j, jobsOf J j) = (J.sum : ℝ) := by
  rw [← Fin.sum_ofFn, Nat.cast_list_sum]
  change (List.ofFn (fun i : Fin J.length => (J[(i : ℕ)] : ℝ))).sum = _
  rw [List.ofFn_getElem_eq_map]

private theorem partialAdmissibleFromLowerSum {d a ℓ : ℕ} (hd : 0 < d) (J : List ℕ)
    (hℓ : 1 ≤ ℓ) (hjobs : JobsInRange ℓ J) (hJcount : J.length ≤ a * 2 ^ ℓ)
    (κ : Fin (d + 1) → ℚ) (hκ : Monotone κ) (hκb : ∀ i, 1 ≤ κ i ∧ κ i ≤ a * 2 ^ ℓ)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hsum : (∑ i : Fin (d + 1), (κ i : ℝ) / epsOf ℓ) ≤ (J.sum : ℝ)) :
    IsAdmissiblePartial a ℓ J (fun i : Fin d => κ i.castSucc) q := by
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  have hprojMin : ∀ i : Fin d, (κ i.castSucc : ℝ) ≤ κ (Fin.last d) := by
    intro i
    exact_mod_cast hκ (Fin.le_last i.castSucc)
  have hlower := sumLowerBoundAfterOmittingLargest hd (fun i => (κ i : ℝ)) hprojMin
  have hcalc : ((d : ℝ) + 1) / d * ((∑ i : Fin d, (κ i.castSucc : ℝ)) * 2 ^ ℓ) ≤ (J.sum : ℝ) := by
    calc
      _ = (((d : ℝ) + 1) / d * (∑ i : Fin d, (κ i.castSucc : ℝ))) / epsOf ℓ := by
        simp [epsOf, mul_assoc]
      _ ≤ (∑ i : Fin (d + 1), (κ i : ℝ)) / epsOf ℓ := div_le_div_of_nonneg_right hlower hε.le
      _ = ∑ i : Fin (d + 1), (κ i : ℝ) / epsOf ℓ := by rw [Finset.sum_div]
      _ ≤ _ := hsum
  refine ⟨hd, hℓ, hjobs, hJcount, ?_, ⟨fun _ _ h => hκ h, fun i => hκb i.castSucc⟩, hq0, hq1⟩
  apply (Rat.cast_le (K := ℝ)).1
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using hcalc

private theorem admissibleProjectedBox {d m a ℓ : ℕ} (hd : 0 < d) (hdm : d + 1 ≤ m)
    (J : List ℕ) (hℓ : 1 ≤ ℓ) (hjobs : JobsInRange ℓ J) (hJcount : J.length ≤ a * 2 ^ ℓ)
    (κ : Fin (d + 1) → ℚ) (hκ : Monotone κ) (hκb : ∀ i, 1 ≤ κ i ∧ κ i ≤ a * 2 ^ ℓ)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) (σ : Fin J.length → Fin (d + 1))
    (hbins : ∀ i, (κ i : ℝ) / epsOf ℓ ≤ workProfile (jobsOf J) σ i ∧
      workProfile (jobsOf J) σ i < ((2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) * (κ i : ℝ) / epsOf ℓ) :
    IsAdmissiblePartial a ℓ J (fun i : Fin d => κ i.castSucc) q ∧
      (fun i : Fin d => workProfile (jobsOf J) σ i.castSucc) ∈
        partialProfiles d (jobsOf J) ∩ partialBox ℓ (fun i : Fin d => κ i.castSucc) := by
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  have hsum : (∑ i : Fin (d + 1), (κ i : ℝ) / epsOf ℓ) ≤ (J.sum : ℝ) := by
    rw [← sumJobsOf, ← workProfileTotal (jobsOf J) σ]
    exact Finset.sum_le_sum (fun i _ => (hbins i).1)
  refine ⟨partialAdmissibleFromLowerSum hd J hℓ hjobs hJcount κ hκ hκb q hq0 hq1 hsum,
    projectCompleteWork (jobsOf J) σ, ?_⟩
  intro i
  have hκi : (0 : ℝ) ≤ κ i.castSucc := by
    have hk : (1 : ℝ) ≤ κ i.castSucc := by exact_mod_cast (hκb _).1
    linarith
  have hrat := relativeBoxRatio hd hdm
  have hupper : ((2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) * (κ i.castSucc : ℝ) / epsOf ℓ ≤
      (2 * (d : ℝ) + 1) * (κ i.castSucc : ℝ) / (2 * (d : ℝ) * epsOf ℓ) := by
    calc
      _ ≤ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ))) * (κ i.castSucc : ℝ) / epsOf ℓ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hκi) hε.le
      _ = _ := by rw [div_mul_eq_mul_div₀, div_div]
  exact ⟨(hbins i.castSucc).1, (hbins i.castSucc).2.trans_le hupper⟩

-- A called RAM program can use smaller words while the caller keeps room for distinct memory.
private theorem reduceToGuestWidth {v w : ℕ} (hvw : v < w) (x : BitVec w) :
    x % BitVec.ofNat w (2 ^ v) = (x.setWidth v).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hvw),
    BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_setWidth]

private theorem embeddedGuestArithmetic {v w : ℕ} (hvw : v < w) (x y : BitVec v) :
    let X := x.setWidth w
    let Y := y.setWidth w
    let M := BitVec.ofNat w (2 ^ v)
    (X + Y) % M = (x + y).setWidth w ∧
    (X - Y) % M = (x - y).setWidth w ∧
    (X * Y) % M = (x * y).setWidth w ∧
    X / Y = (x / y).setWidth w ∧ X % Y = (x % y).setWidth w := by
  dsimp only
  have hx : (x.setWidth w).setWidth v = x := by
    rw [BitVec.setWidth_setWidth_of_le _ hvw.le, BitVec.setWidth_eq]
  have hy : (y.setWidth w).setWidth v = y := by
    rw [BitVec.setWidth_setWidth_of_le _ hvw.le, BitVec.setWidth_eq]
  have hsub (a b : BitVec w) : (a - b).setWidth v = a.setWidth v - b.setWidth v := by
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hvw.le, BitVec.setWidth_neg_of_le hvw.le,
      ← BitVec.sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [reduceToGuestWidth hvw, BitVec.setWidth_add _ _ hvw.le, hx, hy]
  · rw [reduceToGuestWidth hvw, hsub, hx, hy]
  · rw [reduceToGuestWidth hvw, BitVec.setWidth_mul _ _ hvw.le, hx, hy]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_setWidth_of_le hvw.le,
      BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_udiv]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_setWidth_of_le hvw.le,
      BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_umod]

private theorem embeddedGuestBranch {v w : ℕ} (hv : 0 < v) (hvw : v < w) (x : BitVec v) :
    x.toInt < 0 ↔ (0 : ℤ) ≤ (x.setWidth w - BitVec.ofNat w (2 ^ (v - 1))).toInt := by
  have hval : x.setWidth w = BitVec.ofInt w (x.toNat : ℤ) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have hcastPow : ((2 ^ (v - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (v - 1) := by push_cast; rfl
  have hconst : BitVec.ofNat w (2 ^ (v - 1)) = BitVec.ofInt w ((2 : ℤ) ^ (v - 1)) := by
    rw [← hcastPow, BitVec.ofInt_natCast]
  have hxNat : x.toNat < 2 ^ (w - 1) := x.isLt.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hconstNat : 2 ^ (v - 1) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hxInt : (x.toNat : ℤ) < (2 : ℤ) ^ (w - 1) := by exact_mod_cast hxNat
  have hconstInt : (2 : ℤ) ^ (v - 1) ≤ (2 : ℤ) ^ (w - 1) := by exact_mod_cast hconstNat
  have hcastPos : (0 : ℤ) ≤ (x.toNat : ℤ) := by positivity
  have hconstPos : (0 : ℤ) ≤ (2 : ℤ) ^ (v - 1) := by positivity
  rw [hval, hconst, word_sub, int_word (by omega) (by omega) (by omega), BitVec.toInt_neg_iff]
  have heq : 2 ^ v = 2 ^ (v - 1) * 2 := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
  rw [heq, ← hcastPow]
  omega

private theorem embeddedGuestCoin {v w : ℕ} (hvw : v < w) (u : unitInterval) (y : BitVec v) :
    BitVec.ofNat w (draw u (y.setWidth w).toNat) = (BitVec.ofNat v (draw u y.toNat)).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  have hdraw : draw u y.toNat < 2 ^ v := by
    exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans_lt y.isLt
  rw [BitVec.toNat_setWidth_of_le hvw.le, BitVec.toNat_setWidth_of_le hvw.le,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdraw,
    Nat.mod_eq_of_lt (hdraw.trans_le (Nat.pow_le_pow_right (by decide) hvw.le))]

private def signedAddress (v : ℕ) (a : ℤ) : Prop :=
  -((2 : ℤ) ^ (v - 1)) ≤ a ∧ a < (2 : ℤ) ^ (v - 1)

private def guestAddress (v base : ℕ) (a : ℤ) : ℤ := (base : ℤ) + (BitVec.ofInt v a).toNat

private theorem guestAddress_inj {v base : ℕ} (hv : 0 < v) {a b : ℤ}
    (ha : signedAddress v a) (hb : signedAddress v b) :
    guestAddress v base a = guestAddress v base b ↔ a = b := by
  constructor
  · intro h
    have heq : BitVec.ofInt v a = BitVec.ofInt v b := by
      apply BitVec.eq_of_toNat_eq
      unfold guestAddress at h
      omega
    have hInt := congrArg BitVec.toInt heq
    rwa [int_word hv ha.1 ha.2, int_word hv hb.1 hb.2] at hInt
  · rintro rfl
    rfl

private theorem indirectGuestAddress {v w base : ℕ} (h : base + 2 ^ v ≤ 2 ^ (w - 1))
    (hw : 0 < w) (x : BitVec v) :
    (BitVec.ofNat w base + x.setWidth w).toInt = guestAddress v base x.toInt := by
  have hcast : (BitVec.ofNat w base : BitVec w) = BitVec.ofInt w (base : ℤ) := rfl
  have hx : x.setWidth w = BitVec.ofInt w (x.toNat : ℤ) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have hxadd : base + x.toNat < 2 ^ (w - 1) := (Nat.add_lt_add_left x.isLt _).trans_le h
  have hhi : (base : ℤ) + (x.toNat : ℤ) < (2 : ℤ) ^ (w - 1) := by exact_mod_cast hxadd
  have hlo : -((2 : ℤ) ^ (w - 1)) ≤ (base : ℤ) + (x.toNat : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by positivity
    have ha : (0 : ℤ) ≤ (base : ℤ) + (x.toNat : ℤ) := by positivity
    omega
  rw [hcast, hx, ← BitVec.ofInt_add, int_word hw hlo hhi]
  simp [guestAddress]

private def MemoryEmbeds {v w : ℕ} (base : ℕ) (guest : ℤ → BitVec v) (host : ℤ → BitVec w) : Prop :=
  ∀ a, signedAddress v a → host (guestAddress v base a) = (guest a).setWidth w

private theorem MemoryEmbeds.write {v w : ℕ} (hv : 0 < v) {base : ℕ}
    {guest : ℤ → BitVec v} {host : ℤ → BitVec w} (h : MemoryEmbeds base guest host)
    {a : ℤ} (ha : signedAddress v a) (x : BitVec v) :
    MemoryEmbeds base (fun b => if b = a then x else guest b)
      (fun b => if b = guestAddress v base a then x.setWidth w else host b) := by
  intro b hb
  dsimp only
  by_cases e : b = a
  · subst b
    simp
  · have haddr : guestAddress v base b ≠ guestAddress v base a :=
      fun heq => e ((guestAddress_inj hv hb ha).1 heq)
    simpa [e, haddr] using h b hb

private theorem approximateRestoredProfiles {n d : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (U B : Set (Fin d → ℝ)) (δ : Fin d → ℝ)
    (hU : ApproxAdd (partialProfiles d p) U B δ) :
    ApproxAdd (workProfiles (d + 1) p)
      ((fun x : Fin d → ℝ => Fin.snoc x ((∑ j, p j) - (∑ i, x i) + (∑ i, δ i))) '' U)
      {y | (fun i : Fin d => y i.castSucc) ∈ B}
      (Fin.snoc δ (2 * (∑ i, δ i))) := by
  classical
  obtain ⟨_, _, hUfin, hUnonneg, hforward, hreverse⟩ := hU
  let repair (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
    Fin.snoc x ((∑ j, p j) - (∑ i, x i) + (∑ i, δ i))
  let error : Fin (d + 1) → ℝ := Fin.snoc δ (2 * (∑ i, δ i))
  have hvalid (x : Fin d → ℝ) (hx : x ∈ U) :
      (∀ i, 0 ≤ repair x i) ∧ ∃ y ∈ workProfiles (d + 1) p, ∀ i, |repair x i - y i| ≤ error i := by
    obtain ⟨y, ⟨σ, rfl⟩, hlo, hhi⟩ := hreverse x hx
    have hclose (i : Fin d) : |x i - partialProfile p σ i| ≤ δ i := by
      have hl := hlo i
      have hh := hhi i
      change x i - δ i ≤ partialProfile p σ i at hl
      change partialProfile p σ i ≤ x i + δ i at hh
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hnonneg, z, hz, hc, hcLast⟩ := restoreApproximateWork p hp x δ (hUnonneg hx) σ hclose
    refine ⟨hnonneg, z, hz, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [repair, error, Fin.snoc_last] using hcLast
    | cast i => simpa only [repair, error, Fin.snoc_castSucc] using hc i
  refine ⟨Set.finite_range _, ?_, hUfin.image repair, ?_, ?_, ?_⟩
  · rintro y ⟨σ, rfl⟩ i
    exact Finset.sum_nonneg (fun j _ => hp j)
  · rintro y ⟨x, hx, rfl⟩
    exact (hvalid x hx).1
  · rintro y ⟨⟨σ, rfl⟩, hy⟩
    let z : Fin d → ℝ := fun i => workProfile p σ i.castSucc
    obtain ⟨x, hx, hlo, hhi⟩ := hforward z ⟨projectCompleteWork p σ, hy⟩
    have hclose (i : Fin d) : |x i - z i| ≤ δ i := by
      have hl := hlo i
      have hh := hhi i
      change z i - δ i ≤ x i at hl
      change x i ≤ z i + δ i at hh
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htotal := workProfileTotal p σ
    rw [Fin.sum_univ_castSucc] at htotal
    change (∑ i, z i) + workProfile p σ (Fin.last d) = ∑ j, p j at htotal
    have hlast : (∑ j, p j) - (∑ i, z i) = workProfile p σ (Fin.last d) := by linarith
    have hnn : 0 ≤ (∑ j, p j) - (∑ i, z i) := by
      rw [hlast]
      exact Finset.sum_nonneg (fun j _ => hp j)
    have he := (restoredCoordinateBounds (∑ j, p j) x z δ hnn hclose).2
    rw [hlast] at he
    have hall (i : Fin (d + 1)) : |repair x i - workProfile p σ i| ≤ error i := by
      induction i using Fin.lastCases with
      | last => simpa only [repair, error, Fin.snoc_last] using he
      | cast i => simpa only [repair, error, Fin.snoc_castSucc] using hclose i
    refine ⟨repair x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro i
      change workProfile p σ i - error i ≤ repair x i
      linarith [(abs_le.mp (hall i)).1]
    · intro i
      change repair x i ≤ workProfile p σ i + error i
      linarith [(abs_le.mp (hall i)).2]
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨_, z, hz, hclose⟩ := hvalid x hx
    refine ⟨z, hz, ?_, ?_⟩
    · intro i
      change repair x i - error i ≤ z i
      linarith [(abs_le.mp (hclose i)).2]
    · intro i
      change z i ≤ repair x i + error i
      linarith [(abs_le.mp (hclose i)).1]

private theorem approximateUnionOfBoxes {d : ℕ} {I : Type*} [Finite I]
    (S B : Set (Fin d → ℝ)) (S' boxes : I → Set (Fin d → ℝ)) (δ : Fin d → ℝ)
    (hS : S.Finite) (hS₀ : S ⊆ nonneg d)
    (hboxes : ∀ i, ApproxAdd S (S' i) (boxes i) δ)
    (hcover : ∀ x ∈ S ∩ B, ∃ i, x ∈ boxes i) :
    ApproxAdd S (⋃ i, S' i) B δ := by
  refine ⟨hS, hS₀, Set.finite_iUnion (fun i => (hboxes i).2.2.1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact (hboxes i).2.2.2.1 hi
  · intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨x', hx', hlo, hhi⟩ := (hboxes i).2.2.2.2.1 x ⟨hx.1, hi⟩
    exact ⟨x', Set.mem_iUnion.2 ⟨i, hx'⟩, hlo, hhi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact (hboxes i).2.2.2.2.2 x hi

private theorem enlargeApproximationError {d : ℕ} {S S' B : Set (Fin d → ℝ)} {δ δ' : Fin d → ℝ}
    (h : ApproxAdd S S' B δ) (hδ : δ ≤ δ') : ApproxAdd S S' B δ' := by
  obtain ⟨hfin, hnonneg, hfin', hnonneg', hf, hr⟩ := h
  have widen (x y : Fin d → ℝ) (hlo : x - δ ≤ y) (hhi : y ≤ x + δ) :
      x - δ' ≤ y ∧ y ≤ x + δ' := by
    exact ⟨fun i => (sub_le_sub_left (hδ i) (x i)).trans (hlo i),
      fun i => (hhi i).trans (add_le_add_right (hδ i) (x i))⟩
  refine ⟨hfin, hnonneg, hfin', hnonneg', ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hlo, hhi⟩ := hf x hx
    exact ⟨y, hy, widen x y hlo hhi⟩
  · intro x hx
    obtain ⟨y, hy, hlo, hhi⟩ := hr x hx
    exact ⟨y, hy, widen x y hlo hhi⟩

private theorem combinedFailureBudget {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (bad : ι → Set Ω) (budget : ι → ℝ) (q : ℝ)
    (hbudget : ∀ i, 0 ≤ budget i) (htotal : (∑ i, budget i) ≤ q)
    (hbad : ∀ i, μ (bad i) ≤ ENNReal.ofReal (budget i)) :
    μ (⋃ i, bad i) ≤ ENNReal.ofReal q := by
  calc
    _ ≤ ∑ i, μ (bad i) := measure_iUnion_fintype_le μ bad
    _ ≤ ∑ i, ENNReal.ofReal (budget i) := Finset.sum_le_sum (fun i _ => hbad i)
    _ = ENNReal.ofReal (∑ i, budget i) := (ENNReal.ofReal_sum_of_nonneg (fun i _ => hbudget i)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htotal

private theorem guestAddress_bounds (v base : ℕ) (a : ℤ) :
    (base : ℤ) ≤ guestAddress v base a ∧ guestAddress v base a < (base : ℤ) + (2 : ℤ) ^ v := by
  have hlo : (0 : ℤ) ≤ (BitVec.ofInt v a).toNat := by positivity
  have hhi : ((BitVec.ofInt v a).toNat : ℤ) < (2 : ℤ) ^ v := by
    exact_mod_cast (BitVec.ofInt v a).isLt
  unfold guestAddress
  omega

private theorem guestFramesDisjoint {v v' base base' : ℕ} (h : base + 2 ^ v ≤ base') (a a' : ℤ) :
    guestAddress v base a ≠ guestAddress v' base' a' := by
  have hp : (base : ℤ) + (2 : ℤ) ^ v ≤ base' := by exact_mod_cast h
  exact ((guestAddress_bounds v base a).2.trans_le (hp.trans (guestAddress_bounds v' base' a').1)).ne

private theorem chooseSortedGeometricSlice {r : ℝ} (hr : 1 < r) (a : ℕ) (ha : 0 < a) :
    ∃ D : ℕ, ∀ (ℓ m : ℕ) (x t : Fin m → ℝ),
      (∀ i, 0 ≤ x i) → (∀ i, x i ≤ t i) → (∀ i, t i ≤ (a : ℝ) * 4 ^ ℓ) →
      (∀ i, 0 < x i → 1 / epsOf ℓ ≤ x i) →
      ∃ k ≤ m, ∃ (e : Fin k ↪ Fin m) (b : Fin k → ℕ),
        Monotone b ∧ (∀ i, b i ≤ D * (ℓ + 1)) ∧
        (∀ i, r ^ b i / epsOf ℓ ≤ x (e i) ∧ x (e i) < r ^ (b i + 1) / epsOf ℓ ∧
          1 ≤ r ^ b i ∧ r ^ b i ≤ (a : ℝ) / epsOf ℓ) ∧
        ∀ i ∉ Set.range e, x i = 0 := by
  classical
  obtain ⟨D, hcount⟩ := geometricProfileIntervalCount hr a ha
  refine ⟨D, ?_⟩
  intro ℓ m x t hnonneg hxt ht hmin
  let active : Finset (Fin m) := Finset.univ.filter (fun i => 0 < x i)
  let e₀ : Fin active.card ↪ Fin m := (active.orderEmbOfFin rfl).toEmbedding
  have hpos (i : Fin active.card) : 0 < x (e₀ i) :=
    (Finset.mem_filter.1 (active.orderEmbOfFin_mem rfl i)).2
  have hchoice (i : Fin active.card) :=
    hcount ℓ (x (e₀ i)) (t (e₀ i)) (hmin _ (hpos i)) (hxt _) (ht _)
  choose b hb hL hR h1 hA using hchoice
  let π : Equiv.Perm (Fin active.card) := Tuple.sort b
  let e : Fin active.card ↪ Fin m := π.toEmbedding.trans e₀
  have hcard : active.card ≤ m := by simpa using active.card_le_univ
  refine ⟨active.card, hcard, e, b ∘ π, Tuple.monotone_sort b, ?_, ?_, ?_⟩
  · exact fun i => hb (π i)
  · exact fun i => ⟨hL (π i), hR (π i), h1 (π i), hA (π i)⟩
  · intro i hi
    apply le_antisymm (le_of_not_gt ?_) (hnonneg i)
    intro hp
    have hmem : i ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    have hrange : i ∈ Set.range (active.orderEmbOfFin rfl) := by
      rw [active.range_orderEmbOfFin rfl]
      exact hmem
    obtain ⟨j, hj⟩ := hrange
    apply hi
    refine ⟨π.symm j, ?_⟩
    change e₀ (π (π.symm j)) = i
    rwa [π.apply_symm_apply]

private structure ExecutionPoint (w : ℕ) where
  pc : ℕ
  coin : ℕ
  memory : ℤ → BitVec w

private def RunsThrough {w : ℕ} (P : List Instr) (ω : Coins) (steps : ℕ)
    (s s' : ExecutionPoint w) : Prop :=
  ∀ fuel, exec P ω (steps + fuel) s.pc s.coin s.memory = exec P ω fuel s'.pc s'.coin s'.memory

private theorem RunsThrough.trans {w : ℕ} {P : List Instr} {ω : Coins} {α β : ℕ}
    {s t u : ExecutionPoint w} (h₁ : RunsThrough P ω α s t) (h₂ : RunsThrough P ω β t u) :
    RunsThrough P ω (α + β) s u := by
  intro fuel
  rw [Nat.add_assoc, h₁ (β + fuel), h₂ fuel]

private theorem throughAddressedLoad {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (base address temp out : ℤ)
    (hp₀ : P.getD s.pc Instr.halt = Instr.add temp base address)
    (hp₁ : P.getD (s.pc + 1) Instr.halt = Instr.load out temp) :
    let next : ℤ → BitVec w := fun j =>
      if j = temp then s.memory base + s.memory address else s.memory j
    RunsThrough P ω 2 s ⟨s.pc + 1 + 1, s.coin, fun j =>
      if j = out then next (next temp).toInt else next j⟩ := by
  intro next fuel
  rw [show 2 + fuel = (fuel + 1) + 1 by omega, exec]
  simp only [hp₀]
  rw [exec, hp₁]

private theorem throughAddressedStore {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (base address temp value : ℤ)
    (hp₀ : P.getD s.pc Instr.halt = Instr.add temp base address)
    (hp₁ : P.getD (s.pc + 1) Instr.halt = Instr.store temp value) :
    let next : ℤ → BitVec w := fun j =>
      if j = temp then s.memory base + s.memory address else s.memory j
    RunsThrough P ω 2 s ⟨s.pc + 1 + 1, s.coin, fun j =>
      if j = (next temp).toInt then next value else next j⟩ := by
  intro next fuel
  rw [show 2 + fuel = (fuel + 1) + 1 by omega, exec]
  simp only [hp₀]
  rw [exec, hp₁]

-- A subcall can receive a dyadic budget, keeping its input representation small even when the
-- caller's rational failure probability has a large numerator and denominator.
private theorem dyadicSubcallBudget {q N : ℝ} (hq : 0 < q) (hN : 0 < N) (hqN : q ≤ N) :
    ∃ k : ℕ, q / (2 * N) ≤ epsOf (k + 1) ∧ epsOf (k + 1) < q / N ∧
      (k + 1 : ℝ) ≤ Real.logb 2 (N / q) + 1 := by
  have hquot := (le_div_iff₀ hq).2 (by simpa using hqN : 1 * q ≤ N)
  obtain ⟨k, hlo, hhi, hk⟩ := geometricProfileInterval (r := 2) (ε := 1) (x := N / q) (t := N / q)
    (by norm_num) (by norm_num) (by simpa using hquot) le_rfl
  rw [div_one] at hlo hhi
  have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hlo' := (le_div_iff₀ hq).1 hlo
  have hhi' := (div_lt_iff₀ hq).1 hhi
  rw [mul_one] at hk
  refine ⟨k, ?_, ?_, add_le_add_left hk 1⟩
  · rw [epsOf, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * N) hp).2
    rw [pow_succ]
    nlinarith
  · rw [epsOf, inv_eq_one_div]
    apply (div_lt_div_iff₀ hp hN).2
    linarith

private theorem MemoryEmbeds.writeScratch {v w : ℕ} {base : ℕ}
    {guest : ℤ → BitVec v} {host : ℤ → BitVec w} (h : MemoryEmbeds base guest host)
    {reg : ℤ} (hreg : reg < (base : ℤ)) (word : BitVec w) :
    MemoryEmbeds base guest (fun a => if a = reg then word else host a) := by
  intro a ha
  have haddr : reg < guestAddress v base a := hreg.trans_le (guestAddress_bounds v base a).1
  simpa only [if_neg haddr.ne.symm] using h a ha

private theorem translatedGuestLoad {v w base : ℕ} (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (guest : ℤ → BitVec v)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (hmem : MemoryEmbeds base guest s.memory)
    (value : BitVec v) (baseReg addrReg temp out : ℤ)
    (hb : s.memory baseReg = BitVec.ofNat w base) (ha : s.memory addrReg = value.setWidth w)
    (htemp : temp < (base : ℤ))
    (hp₀ : P.getD s.pc Instr.halt = Instr.add temp baseReg addrReg)
    (hp₁ : P.getD (s.pc + 1) Instr.halt = Instr.load out temp) :
    let next : ℤ → BitVec w := fun j =>
      if j = temp then s.memory baseReg + s.memory addrReg else s.memory j
    RunsThrough P ω 2 s ⟨s.pc + 1 + 1, s.coin, fun j =>
      if j = out then (guest value.toInt).setWidth w else next j⟩ := by
  let next : ℤ → BitVec w := fun j =>
    if j = temp then s.memory baseReg + s.memory addrReg else s.memory j
  have hn : next (next temp).toInt = (guest value.toInt).setWidth w := by
    have htempVal : (next temp).toInt = guestAddress v base value.toInt := by
      simp only [next, if_pos rfl, hb, ha]
      exact indirectGuestAddress hbound hw value
    rw [htempVal]
    exact hmem.writeScratch htemp _ _ ⟨BitVec.le_toInt value, BitVec.toInt_lt⟩
  change RunsThrough P ω 2 s ⟨s.pc + 1 + 1, s.coin, fun j =>
    if j = out then (guest value.toInt).setWidth w else next j⟩
  rw [← hn]
  exact throughAddressedLoad P ω s baseReg addrReg temp out hp₀ hp₁

private noncomputable def machineStep {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w) :
    Option (ExecutionPoint w) :=
  let mem := s.memory
  let write (i : ℤ) (x : BitVec w) (coin : ℕ) : Option (ExecutionPoint w) :=
    some ⟨s.pc + 1, coin, fun a => if a = i then x else mem a⟩
  match P.getD s.pc Instr.halt with
  | .one i => write i 1 s.coin
  | .add i j k => write i (mem j + mem k) s.coin
  | .sub i j k => write i (mem j - mem k) s.coin
  | .mul i j k => write i (mem j * mem k) s.coin
  | .udiv i j k => write i (mem j / mem k) s.coin
  | .umod i j k => write i (mem j % mem k) s.coin
  | .load i j => write i (mem (mem j).toInt) s.coin
  | .store i j => write (mem i).toInt (mem j) s.coin
  | .bltz i pc => some ⟨if (mem i).toInt < 0 then pc else s.pc + 1, s.coin, s.memory⟩
  | .coin i j => write i (BitVec.ofNat w (draw (ω s.coin) (mem j).toNat)) (s.coin + 1)
  | .halt => none

private theorem exec_fromStep {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (fuel : ℕ) :
    exec P ω (fuel + 1) s.pc s.coin s.memory =
      match machineStep P ω s with
      | none => some s.memory
      | some t => exec P ω fuel t.pc t.coin t.memory := by
  rw [exec, machineStep]
  cases P.getD s.pc Instr.halt <;> rfl

private theorem constantOverheadSimulation {v w : ℕ} (guest host : List Instr) (guestCoins hostCoins : Coins)
    (related : ExecutionPoint v → ExecutionPoint w → Prop)
    (final : (ℤ → BitVec v) → (ℤ → BitVec w) → Prop) (K : ℕ)
    (advance : ∀ s t g, related s g → machineStep guest guestCoins s = some t →
      ∃ j ≤ K, ∃ h, RunsThrough host hostCoins j g h ∧ related t h)
    (halt : ∀ s g, related s g → machineStep guest guestCoins s = none →
      ∃ m, exec host hostCoins K g.pc g.coin g.memory = some m ∧ final s.memory m)
    (fuel : ℕ) (s : ExecutionPoint v) (g : ExecutionPoint w) (mem : ℤ → BitVec v)
    (hrel : related s g) (hrun : exec guest guestCoins fuel s.pc s.coin s.memory = some mem) :
    ∃ m, exec host hostCoins (K * fuel) g.pc g.coin g.memory = some m ∧ final mem m := by
  induction fuel generalizing s g with
  | zero => simp [exec] at hrun
  | succ fuel ih =>
    rw [exec_fromStep] at hrun
    cases hs : machineStep guest guestCoins s with
    | none =>
      simp only [hs, Option.some.injEq] at hrun
      obtain ⟨m, hm, hf⟩ := halt s g hrel hs
      refine ⟨m, ?_, hrun ▸ hf⟩
      rw [Nat.mul_succ, Nat.add_comm]
      exact moreFuel host hostCoins K (K * fuel) g.pc g.coin g.memory m hm
    | some t =>
      obtain ⟨j, hj, h, hthrough, hrelated⟩ := advance s t g hrel hs
      obtain ⟨m, hm, hf⟩ := ih t h hrelated (by simpa [hs] using hrun)
      have hjrun : exec host hostCoins (j + K * fuel) g.pc g.coin g.memory = some m :=
        (hthrough (K * fuel)).trans hm
      obtain ⟨extra, hExtra⟩ := Nat.exists_eq_add_of_le hj
      refine ⟨m, ?_, hf⟩
      have heq : K * (fuel + 1) = j + K * fuel + extra := by rw [Nat.mul_succ]; omega
      rw [heq]
      exact moreFuel host hostCoins (j + K * fuel) extra g.pc g.coin g.memory m hjrun

private theorem coinShiftPreservesLaw (offset : ℕ) :
    MeasurePreserving (fun (ω : Coins) i => ω (i + offset)) coinLaw coinLaw := by
  classical
  let shift : Coins → Coins := fun ω i => ω (i + offset)
  have hshift : Measurable shift := measurable_pi_lambda _ (fun i => measurable_pi_apply (i + offset))
  refine ⟨hshift, ?_⟩
  change Measure.map shift coinLaw = coinLaw
  unfold coinLaw
  apply Measure.eq_infinitePi
  intro S t hmt
  let e : ℕ ↪ ℕ := ⟨fun i => i + offset, fun _ _ h => Nat.add_right_cancel h⟩
  have hE (i : ℕ) : e i - offset = i := by
    change i + offset - offset = i
    omega
  have hpre : shift ⁻¹' Set.pi (S : Set ℕ) t = Set.pi (S.map e : Set ℕ) (fun i => t (i - offset)) := by
    ext ω
    constructor
    · intro h i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      change ω (e j) ∈ t (e j - offset)
      rw [hE]
      exact h j hj
    · intro h i hi
      have hmem : e i ∈ S.map e := Finset.mem_map.2 ⟨i, hi, rfl⟩
      have hc := h (e i) hmem
      change ω (e i) ∈ t (e i - offset) at hc
      rw [hE] at hc
      exact hc
  rw [Measure.map_apply hshift (MeasurableSet.pi S.countable_toSet (fun i _ => hmt i)), hpre,
    Measure.infinitePi_pi _ (fun i _ => hmt (i - offset)), Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  change (volume : Measure unitInterval) (t (e i - offset)) = volume (t i)
  rw [hE]

private theorem measurableCoinDraw (m : ℕ) : Measurable (fun u : unitInterval => draw u m) := by
  have hval : Measurable (fun u : unitInterval => (u : ℝ)) := measurable_subtype_coe
  exact ((hval.mul_const (m : ℝ)).nat_floor).min measurable_const

private theorem measurableBoundedAcceptance {w : ℕ} (P : List Instr) (fuel : ℕ) (s : ExecutionPoint w)
    (good : (ℤ → BitVec w) → Prop) :
    MeasurableSet {ω : Coins | ∃ m, exec P ω fuel s.pc s.coin s.memory = some m ∧ good m} := by
  induction fuel generalizing s with
  | zero => simp [exec]
  | succ fuel ih =>
    cases hp : P.getD s.pc Instr.halt <;>
      try (simp only [exec_fromStep, machineStep, hp]; exact ih ⟨_, _, _⟩)
    case halt =>
      simpa only [exec_fromStep, machineStep, hp, Option.some.injEq, exists_eq_left'] using
        (MeasurableSet.const (α := Coins) (good s.memory))
    case coin i j =>
      let step (r : ℕ) : ExecutionPoint w :=
        ⟨s.pc + 1, s.coin + 1, fun a => if a = i then BitVec.ofNat w r else s.memory a⟩
      let sampled (ω : Coins) := draw (ω s.coin) (s.memory j).toNat
      let event (r : ℕ) : Set Coins := {ω | sampled ω = r} ∩
        {ω | ∃ m, exec P ω fuel (step r).pc (step r).coin (step r).memory = some m ∧ good m}
      have hm : Measurable sampled := (measurableCoinDraw _).comp (measurable_pi_apply s.coin)
      have heq : {ω : Coins | ∃ m, exec P ω (fuel + 1) s.pc s.coin s.memory = some m ∧ good m} =
          ⋃ r, event r := by
        ext ω
        simp only [Set.mem_iUnion, event, Set.mem_inter_iff, Set.mem_ofPred_eq, exec_fromStep, machineStep, hp]
        constructor
        · intro h
          exact ⟨sampled ω, rfl, h⟩
        · rintro ⟨r, hr, h⟩
          rw [← hr] at h
          exact h
      rw [heq]
      exact MeasurableSet.iUnion (fun r => (hm (measurableSet_singleton r)).inter (ih (step r)))

private theorem guestFailureAfterDeterministicOffset {w : ℕ} (P : List Instr) (fuel offset : ℕ)
    (input : ℤ → BitVec w) (good : (ℤ → BitVec w) → Prop)
    (output : Coins → ℤ → BitVec w)
    (hRun : ∀ ω, exec P (fun i => ω (i + offset)) fuel 0 0 input = some (output ω)) :
    coinLaw {ω : Coins | ¬ good (output ω)} =
      coinLaw {ω : Coins | ¬ ∃ mem, exec P ω fuel 0 0 input = some mem ∧ good mem} := by
  let shifted (ω : Coins) (i : ℕ) := ω (i + offset)
  let bad := {ω : Coins | ¬ ∃ mem, exec P ω fuel 0 0 input = some mem ∧ good mem}
  have hBad : MeasurableSet bad := (measurableBoundedAcceptance P fuel ⟨0, 0, input⟩ good).compl
  have hSet : {ω : Coins | ¬ good (output ω)} = shifted ⁻¹' bad := by
    ext ω
    change (¬ good (output ω)) ↔ ¬ ∃ mem, exec P (shifted ω) fuel 0 0 input = some mem ∧ good mem
    rw [hRun ω]
    simp
  have hPres := coinShiftPreservesLaw offset
  rw [hSet, ← Measure.map_apply hPres.measurable hBad, hPres.map_eq]

private theorem boundedExecutionMonotone {w : ℕ} (P : List Instr) (fuel budget : ℕ) (hBudget : fuel ≤ budget)
    (input : ℤ → BitVec w) (oldGood newGood : (ℤ → BitVec w) → Prop)
    (hGood : ∀ mem, oldGood mem → newGood mem) :
    {ω : Coins | ¬ ∃ mem, exec P ω budget 0 0 input = some mem ∧ newGood mem} ⊆
      {ω : Coins | ¬ ∃ mem, exec P ω fuel 0 0 input = some mem ∧ oldGood mem} := by
  intro ω hFail
  rintro ⟨mem, hRun, hmem⟩
  apply hFail
  refine ⟨mem, ?_, hGood mem hmem⟩
  rw [← Nat.add_sub_of_le hBudget]
  exact moreFuel P ω fuel (budget - fuel) 0 0 input mem hRun

private def guestLiteralCell (address : ℤ) : ℤ := -32 - (2 * (address.natAbs : ℤ) + (if address < 0 then 1 else 0))

-- Call frames use nonnegative addresses. The base, the modulus, the half modulus and the
-- unconditional branch flag occupy cells -1 through -4, with -5 through -7 for intermediates.
private def guestAddressCode (address : ℤ) : List Instr :=
  [.add (-5) (-1) (guestLiteralCell address)] ++ if address < 0 then [.add (-5) (-5) (-2)] else []

private def guestLoadCode (address dest : ℤ) : List Instr :=
  guestAddressCode address ++ [.load dest (-5)]

private def guestStoreCode (address src : ℤ) : List Instr :=
  guestAddressCode address ++ [.store (-5) src]

private def guestBinaryCode (op : ℤ → ℤ → ℤ → Instr) (reduce : Bool) (i j k : ℤ) : List Instr :=
  guestLoadCode j (-6) ++ guestLoadCode k (-7) ++ [op (-6) (-6) (-7)] ++
    (if reduce then [.umod (-6) (-6) (-2)] else []) ++ guestStoreCode i (-6)

private def guestBlockStart (entry length pc : ℕ) : ℕ := entry + 16 * min length pc

private def guestInstructionBody (entry ret length pc : ℕ) (instr : Instr) : List Instr :=
  let next := guestBlockStart entry length (pc + 1)
  let jump (target : ℕ) := Instr.bltz (-4) target
  match instr with
    | .one i => [.one (-6)] ++ guestStoreCode i (-6) ++ [jump next]
    | .add i j k => guestBinaryCode .add true i j k ++ [jump next]
    | .sub i j k => guestBinaryCode .sub true i j k ++ [jump next]
    | .mul i j k => guestBinaryCode .mul true i j k ++ [jump next]
    | .udiv i j k => guestBinaryCode .udiv false i j k ++ [jump next]
    | .umod i j k => guestBinaryCode .umod false i j k ++ [jump next]
    | .load i j => guestLoadCode j (-6) ++ [.add (-5) (-1) (-6), .load (-6) (-5)] ++
        guestStoreCode i (-6) ++ [jump next]
    | .store i j => guestLoadCode i (-6) ++ guestLoadCode j (-7) ++
        [.add (-5) (-1) (-6), .store (-5) (-7), jump next]
    | .bltz i target => guestLoadCode i (-6) ++
        [.sub (-6) (-6) (-3), .bltz (-6) next, jump (guestBlockStart entry length target)]
    | .coin i j => guestLoadCode j (-6) ++ [.coin (-6) (-6), .add (-8) (-8) (-15)] ++
        guestStoreCode i (-6) ++ [jump next]
    | .halt => [jump ret]

private def guestInstructionCode (entry ret length pc : ℕ) (instr : Instr) : List Instr :=
  let body := guestInstructionBody entry ret length pc instr
  body ++ List.replicate (16 - body.length) Instr.halt

private theorem guestInstructionCode_length (entry ret length pc : ℕ) (instr : Instr) :
    (guestInstructionCode entry ret length pc instr).length = 16 := by
  cases instr <;>
    simp only [guestInstructionCode, guestInstructionBody, guestBinaryCode, guestLoadCode, guestStoreCode, guestAddressCode,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil, if_true] <;>
    (try split_ifs) <;> simp only [List.length_cons, List.length_nil]

private def guestProgramCode (entry ret : ℕ) (guest : List Instr) : List Instr :=
  ((List.range (guest.length + 1)).flatMap fun pc =>
    guestInstructionCode entry ret guest.length pc (guest.getD pc Instr.halt))

private theorem guestProgramCode_length (entry ret : ℕ) (guest : List Instr) :
    (guestProgramCode entry ret guest).length = 16 * (guest.length + 1) := by
  simp [guestProgramCode, List.length_flatMap, guestInstructionCode_length, Nat.mul_comm]

private theorem literalUnsignedValue {v : ℕ} (hv : 0 < v) {a : ℤ} (ha : signedAddress v a) :
    ((BitVec.ofInt v a).toNat : ℤ) = if a < 0 then a + 2 ^ v else a := by
  have hi := int_word hv ha.1 ha.2
  by_cases h : a < 0
  · have hneg : (BitVec.ofInt v a).toInt < 0 := by rwa [hi]
    have hh := not_lt_of_ge (BitVec.toInt_neg_iff.mp hneg)
    rw [BitVec.toInt_eq_toNat_cond, if_neg hh] at hi
    rw [if_pos h]
    push_cast at hi
    omega
  · have hpos : 0 ≤ (BitVec.ofInt v a).toInt := by rw [hi]; exact le_of_not_gt h
    have hh := BitVec.toInt_pos_iff.mp hpos
    rw [BitVec.toInt_eq_toNat_cond, if_pos hh] at hi
    rwa [if_neg h]

private theorem translatedLiteralAddress {v w base : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (a : ℤ) (ha : signedAddress v a) :
    let x := BitVec.ofNat w base + BitVec.ofInt w a
    (if a < 0 then x + BitVec.ofNat w (2 ^ v) else x).toInt = guestAddress v base a := by
  have hbase : BitVec.ofNat w base = BitVec.ofInt w (base : ℤ) := rfl
  have hpow : BitVec.ofNat w (2 ^ v) = BitVec.ofInt w ((2 : ℤ) ^ v) := by
    have hpow' : ((2 ^ v : ℕ) : ℤ) = (2 : ℤ) ^ v := by push_cast; rfl
    rw [← hpow', BitVec.ofInt_natCast]
  have hbound' : (base : ℤ) + 2 ^ v ≤ (2 : ℤ) ^ (w - 1) := by exact_mod_cast hbound
  obtain ⟨hlo, hhi⟩ := guestAddress_bounds v base a
  have hL : -((2 : ℤ) ^ (w - 1)) ≤ guestAddress v base a := by
    have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by positivity
    have hb₀ : (0 : ℤ) ≤ (base : ℤ) := by positivity
    omega
  have hU : guestAddress v base a < (2 : ℤ) ^ (w - 1) := hhi.trans_le hbound'
  dsimp only
  rw [hbase, ← BitVec.ofInt_add]
  by_cases h : a < 0
  · have heq : guestAddress v base a = (base : ℤ) + a + 2 ^ v := by
      simp only [guestAddress, literalUnsignedValue hv ha, if_pos h]
      ring
    rw [if_pos h, hpow, ← BitVec.ofInt_add, ← heq]
    exact int_word hw hL hU
  · have heq : guestAddress v base a = (base : ℤ) + a := by
      simp only [guestAddress, literalUnsignedValue hv ha, if_neg h]
    rw [if_neg h, ← heq]
    exact int_word hw hL hU

private def CodeAt (P : List Instr) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ j < code.length, P.getD (pc + j) Instr.halt = code.getD j Instr.halt

private theorem CodeAt.split {P : List Instr} {pc : ℕ} {A B : List Instr}
    (h : CodeAt P pc (A ++ B)) : CodeAt P pc A ∧ CodeAt P (pc + A.length) B := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getD_append _ _ _ _ hi]
  · intro i hi
    rw [Nat.add_assoc, h (A.length + i) (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
    simp

private theorem CodeAt.append {P A B : List Instr} {pc : ℕ}
    (hA : CodeAt P pc A) (hB : CodeAt P (pc + A.length) B) : CodeAt P pc (A ++ B) := by
  intro i hi
  by_cases h : i < A.length
  · rw [List.getD_append _ _ _ _ h]
    exact hA i h
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have hh := hB (i - A.length) (by rw [List.length_append] at hi; omega)
    rwa [show pc + A.length + (i - A.length) = pc + i by omega] at hh

private theorem CodeAt.body {P : List Instr} {atPc entry ret length pc : ℕ} {instr : Instr}
    (h : CodeAt P atPc (guestInstructionCode entry ret length pc instr)) :
    CodeAt P atPc (guestInstructionBody entry ret length pc instr) :=
  (show CodeAt P atPc (guestInstructionBody entry ret length pc instr ++
    List.replicate (16 - (guestInstructionBody entry ret length pc instr).length) Instr.halt) from h).split.1

private theorem throughMachineStep {w : ℕ} {P : List Instr} {ω : Coins} {s t : ExecutionPoint w}
    (h : machineStep P ω s = some t) : RunsThrough P ω 1 s t := by
  intro fuel
  rw [Nat.add_comm, exec_fromStep, h]

private theorem codeAtMiddle (front body rear : List Instr) :
    CodeAt (front ++ body ++ rear) front.length body := by
  intro i hi
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem codeAtGuestInstruction {front rear guest : List Instr} {entry ret : ℕ}
    (hentry : front.length = entry) (pc : ℕ) (hpc : pc ≤ guest.length) :
    CodeAt (front ++ guestProgramCode entry ret guest ++ rear)
      (guestBlockStart entry guest.length pc)
      (guestInstructionCode entry ret guest.length pc (guest.getD pc Instr.halt)) := by
  unfold guestProgramCode
  let block (j : ℕ) := guestInstructionCode entry ret guest.length j (guest.getD j Instr.halt)
  have hsplit : List.range (guest.length + 1) = List.range pc ++ List.range' pc (guest.length + 1 - pc) := by
    have hidx : pc + (guest.length + 1 - pc) = guest.length + 1 := by omega
    simpa only [List.range_eq_range', Nat.zero_add, hidx] using
      (List.range'_append_1 (s := 0) (m := pc) (n := guest.length + 1 - pc)).symm
  have htail : guest.length + 1 - pc = (guest.length - pc) + 1 := by omega
  have hbefore : ((List.range pc).flatMap block).length = 16 * pc := by
    simp [List.length_flatMap, block, guestInstructionCode_length, Nat.mul_comm]
  change CodeAt (front ++ (List.range (guest.length + 1)).flatMap block ++ rear)
    (guestBlockStart entry guest.length pc) (block pc)
  rw [hsplit, htail, List.range'_succ, List.flatMap_append, List.flatMap_cons]
  have hcode := codeAtMiddle (front ++ (List.range pc).flatMap block) (block pc)
    ((List.range' (pc + 1) (guest.length - pc)).flatMap block ++ rear)
  simpa only [List.append_assoc, List.length_append, hentry, hbefore, guestBlockStart, Nat.min_eq_right hpc]
    using hcode

private theorem throughGuestLiteralAddress {v w base : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (a : ℤ) (ha : signedAddress v a) (hcode : CodeAt P s.pc (guestAddressCode a))
    (hb : s.memory (-1) = BitVec.ofNat w base) (hmod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hval : s.memory (guestLiteralCell a) = BitVec.ofInt w a) :
    RunsThrough P ω (guestAddressCode a).length s
      ⟨s.pc + (guestAddressCode a).length, s.coin, fun j =>
        if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j⟩ := by
  let sum := s.memory (-1) + s.memory (guestLiteralCell a)
  let next := fun j : ℤ => if j = -5 then sum else s.memory j
  let s' : ExecutionPoint w := ⟨s.pc + 1, s.coin, next⟩
  have hc₀ : P.getD s.pc Instr.halt = Instr.add (-5) (-1) (guestLiteralCell a) := by
    simpa only [Nat.add_zero, guestAddressCode, List.cons_append, List.nil_append, List.getD_cons_zero] using
      hcode 0 (by simp [guestAddressCode])
  have hfirst : RunsThrough P ω 1 s s' := throughMachineStep (by simp only [machineStep, hc₀, s', next, sum])
  have haddr := translatedLiteralAddress hv hw hbound a ha
  have htoInt : (BitVec.ofInt w (guestAddress v base a)).toInt = guestAddress v base a := by
    obtain ⟨hs, ht⟩ := guestAddress_bounds v base a
    have hbound' : (base : ℤ) + 2 ^ v ≤ (2 : ℤ) ^ (w - 1) := by exact_mod_cast hbound
    have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by positivity
    have hb₀ : (0 : ℤ) ≤ (base : ℤ) := by positivity
    exact int_word hw (by omega) (ht.trans_le hbound')
  by_cases hn : a < 0
  · have hc₁ : P.getD s'.pc Instr.halt = Instr.add (-5) (-5) (-2) := by
      simpa only [s', guestAddressCode, if_pos hn, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero] using
        hcode 1 (by simp [guestAddressCode, hn])
    have hlen : (guestAddressCode a).length = 2 := by simp [guestAddressCode, hn]
    have hbits : next (-5) + next (-2) = BitVec.ofInt w (guestAddress v base a) := by
      apply BitVec.eq_of_toInt_eq
      simp only [next, if_pos rfl, show (-2 : ℤ) ≠ -5 by decide, if_false, sum, hb, hval, hmod,
        htoInt]
      simpa only [if_pos hn] using haddr
    let s'' : ExecutionPoint w := ⟨s'.pc + 1, s'.coin, fun j =>
      if j = -5 then next (-5) + next (-2) else next j⟩
    have hsecond : RunsThrough P ω 1 s' s'' := throughMachineStep (by simp only [machineStep, hc₁, s'', s'])
    have heq : (s'' : ExecutionPoint w) = ⟨s.pc + 2, s.coin,
        fun j => if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j⟩ := by
      have hm : (fun j => if j = -5 then next (-5) + next (-2) else next j) =
          (fun j => if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j) := by
        funext j
        by_cases h : j = -5
        · simpa only [if_pos h] using hbits
        · simp only [if_neg h, next]
      change (⟨s.pc + 1 + 1, s.coin, fun j =>
        if j = -5 then next (-5) + next (-2) else next j⟩ : ExecutionPoint w) = _
      rw [hm]
    rw [hlen, ← heq]
    exact hfirst.trans hsecond
  · have hlen : (guestAddressCode a).length = 1 := by simp [guestAddressCode, hn]
    have hbits : sum = BitVec.ofInt w (guestAddress v base a) := by
      change s.memory (-1) + s.memory (guestLiteralCell a) = _
      rw [hb, hval]
      apply BitVec.eq_of_toInt_eq
      rw [htoInt]
      simpa only [if_neg hn] using haddr
    rw [hlen]
    simpa only [s', next, hbits] using hfirst

private theorem guestAddressWord_toInt {v w base : ℕ} (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (a : ℤ) :
    (BitVec.ofInt w (guestAddress v base a)).toInt = guestAddress v base a := by
  obtain ⟨hs, ht⟩ := guestAddress_bounds v base a
  have hbound' : (base : ℤ) + 2 ^ v ≤ (2 : ℤ) ^ (w - 1) := by exact_mod_cast hbound
  have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by positivity
  have hb₀ : (0 : ℤ) ≤ (base : ℤ) := by positivity
  exact int_word hw (by omega) (ht.trans_le hbound')

private theorem throughGuestLoadCode {v w base : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (a dest : ℤ) (ha : signedAddress v a) (hcode : CodeAt P s.pc (guestLoadCode a dest))
    (hb : s.memory (-1) = BitVec.ofNat w base) (hmod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hval : s.memory (guestLiteralCell a) = BitVec.ofInt w a) :
    let next : ℤ → BitVec w := fun j =>
      if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j
    RunsThrough P ω (guestLoadCode a dest).length s ⟨s.pc + (guestLoadCode a dest).length, s.coin,
      fun j => if j = dest then (guest a).setWidth w else next j⟩ := by
  let next : ℤ → BitVec w := fun j =>
    if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j
  let t : ExecutionPoint w := ⟨s.pc + (guestAddressCode a).length, s.coin, next⟩
  obtain ⟨hA, hLoad⟩ := (show CodeAt P s.pc (guestAddressCode a ++ [.load dest (-5)]) from hcode).split
  have ht : RunsThrough P ω (guestAddressCode a).length s t :=
    throughGuestLiteralAddress hv hw hbound P ω s a ha hA hb hmod hval
  have hp : P.getD t.pc Instr.halt = .load dest (-5) := by
    simpa only [t, Nat.add_zero, List.getD_cons_zero] using hLoad 0 Nat.zero_lt_one
  have htemp : (t.memory (-5)).toInt = guestAddress v base a := by
    simp only [t, next, if_pos rfl, guestAddressWord_toInt hw hbound]
  have hval' : t.memory (t.memory (-5)).toInt = (guest a).setWidth w := by
    rw [htemp]
    have hs : (-5 : ℤ) < base := by omega
    exact hmem.writeScratch hs (BitVec.ofInt w (guestAddress v base a)) a ha
  let u : ExecutionPoint w := ⟨t.pc + 1, t.coin, fun j => if j = dest then (guest a).setWidth w else t.memory j⟩
  have hu : RunsThrough P ω 1 t u := throughMachineStep (by simp only [machineStep, hp, hval', u])
  simpa only [guestLoadCode, List.length_append, List.length_cons, List.length_nil, u, t, Nat.add_assoc]
    using ht.trans hu

private theorem throughGuestStoreCode {v w base : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (a src : ℤ) (ha : signedAddress v a) (hcode : CodeAt P s.pc (guestStoreCode a src))
    (hb : s.memory (-1) = BitVec.ofNat w base) (hmod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hval : s.memory (guestLiteralCell a) = BitVec.ofInt w a) (value : BitVec v)
    (hsrc : s.memory src = value.setWidth w) (htmp : src ≠ -5) :
    ∃ u, RunsThrough P ω (guestStoreCode a src).length s u ∧
      u.pc = s.pc + (guestStoreCode a src).length ∧ u.coin = s.coin ∧
      MemoryEmbeds base (fun j => if j = a then value else guest j) u.memory ∧
      ∀ j < (base : ℤ), j ≠ -5 → u.memory j = s.memory j := by
  let next : ℤ → BitVec w := fun j =>
    if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j
  let t : ExecutionPoint w := ⟨s.pc + (guestAddressCode a).length, s.coin, next⟩
  obtain ⟨hA, hStore⟩ := (show CodeAt P s.pc (guestAddressCode a ++ [.store (-5) src]) from hcode).split
  have ht : RunsThrough P ω (guestAddressCode a).length s t :=
    throughGuestLiteralAddress hv hw hbound P ω s a ha hA hb hmod hval
  have hp : P.getD t.pc Instr.halt = .store (-5) src := by
    simpa only [t, Nat.add_zero, List.getD_cons_zero] using hStore 0 Nat.zero_lt_one
  have htemp : (t.memory (-5)).toInt = guestAddress v base a := by
    simp only [t, next, if_pos rfl, guestAddressWord_toInt hw hbound]
  have hvalue : t.memory src = value.setWidth w := by simpa only [t, next, if_neg htmp] using hsrc
  let u : ExecutionPoint w := ⟨t.pc + 1, t.coin, fun j =>
    if j = guestAddress v base a then value.setWidth w else t.memory j⟩
  have hu : RunsThrough P ω 1 t u := throughMachineStep (by simp only [machineStep, hp, htemp, hvalue, u])
  have hs : (-5 : ℤ) < base := by omega
  refine ⟨u, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [guestStoreCode, List.length_append, List.length_cons, List.length_nil] using ht.trans hu
  · simp only [u, t, guestStoreCode, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  · exact (hmem.writeScratch hs _).write hv ha value
  · intro j hj htemp
    have haddr : j ≠ guestAddress v base a := (hj.trans_le (guestAddress_bounds v base a).1).ne
    simp only [u, t, next, if_neg haddr, if_neg htemp]

private theorem guestLiteralCell_bound (a : ℤ) : guestLiteralCell a ≤ -32 := by
  unfold guestLiteralCell
  split_ifs <;> omega

private theorem guestLiteralCell_injective : Function.Injective guestLiteralCell := by
  intro a b hab
  unfold guestLiteralCell at hab
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [if_pos ha, if_pos hb, Int.ofNat_natAbs_of_nonpos ha.le, Int.ofNat_natAbs_of_nonpos hb.le] at hab
    omega
  · simp only [if_pos ha, if_neg hb, Int.ofNat_natAbs_of_nonpos ha.le, Int.natAbs_of_nonneg (le_of_not_gt hb)] at hab
    omega
  · simp only [if_neg ha, if_pos hb, Int.natAbs_of_nonneg (le_of_not_gt ha), Int.ofNat_natAbs_of_nonpos hb.le] at hab
    omega
  · simp only [if_neg ha, if_neg hb, Int.natAbs_of_nonneg (le_of_not_gt ha), Int.natAbs_of_nonneg (le_of_not_gt hb)] at hab
    omega

private def instructionAddresses : Instr → List ℤ
  | .one i => [i]
  | .add i j k => [i, j, k]
  | .sub i j k => [i, j, k]
  | .mul i j k => [i, j, k]
  | .udiv i j k => [i, j, k]
  | .umod i j k => [i, j, k]
  | .load i j => [i, j]
  | .store i j => [i, j]
  | .bltz i _ => [i]
  | .coin i j => [i, j]
  | .halt => []

private theorem addressesFitGuestWord {v : ℕ} (P : List Instr)
    (hv : (Nat.log2 (maxWord (P.flatMap instructionAddresses))) + 2 ≤ v)
    {a : ℤ} (ha : a ∈ P.flatMap instructionAddresses) : signedAddress v a := by
  have hLt : a.natAbs < 2 ^ (v - 1) :=
    (le_maxWord_of_mem ha).trans_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hInt : (a.natAbs : ℤ) < (2 : ℤ) ^ (v - 1) := by exact_mod_cast hLt
  unfold signedAddress
  by_cases hn : a < 0
  · rw [Int.ofNat_natAbs_of_nonpos hn.le] at hInt
    omega
  · rw [Int.natAbs_of_nonneg (le_of_not_gt hn)] at hInt
    omega

private theorem machineStep_coin_le {w : ℕ} {P : List Instr} {ω : Coins}
    {s t : ExecutionPoint w} (h : machineStep P ω s = some t) : t.coin ≤ s.coin + 1 := by
  cases hi : P.getD s.pc Instr.halt <;> simp only [machineStep, hi, Option.some.injEq] at h
  all_goals first | (subst t; first | exact Nat.le_succ _ | exact Nat.le_refl _) | contradiction

private theorem boundedSubroutineReturn {v w : ℕ} (guest host : List Instr) (guestCoins hostCoins : Coins)
    (related : ExecutionPoint v → ExecutionPoint w → Prop)
    (final : ℕ → (ℤ → BitVec v) → ExecutionPoint w → Prop) (K : ℕ)
    (advance : ∀ s t g, related s g → machineStep guest guestCoins s = some t →
      ∃ j ≤ K, ∃ h, RunsThrough host hostCoins j g h ∧ related t h)
    (finish : ∀ s g, related s g → machineStep guest guestCoins s = none →
      ∃ j ≤ K, ∃ h, RunsThrough host hostCoins j g h ∧ final s.coin s.memory h)
    (fuel : ℕ) (s : ExecutionPoint v) (g : ExecutionPoint w) (mem : ℤ → BitVec v)
    (hrel : related s g) (hrun : exec guest guestCoins fuel s.pc s.coin s.memory = some mem) :
    ∃ j ≤ K * fuel, ∃ h, RunsThrough host hostCoins j g h ∧
      ∃ count ≤ s.coin + fuel, final count mem h := by
  induction fuel generalizing s g with
  | zero => simp [exec] at hrun
  | succ fuel ih =>
    rw [exec_fromStep] at hrun
    cases hs : machineStep guest guestCoins s with
    | none =>
      simp only [hs, Option.some.injEq] at hrun
      obtain ⟨j, hj, h, hthrough, hf⟩ := finish s g hrel hs
      refine ⟨j, ?_, h, hthrough, s.coin, by omega, hrun ▸ hf⟩
      rw [Nat.mul_succ]
      omega
    | some t =>
      obtain ⟨j, hj, h, hthrough, hrelated⟩ := advance s t g hrel hs
      obtain ⟨j', hj', h', hthrough', count, hcoin, hf⟩ := ih t h hrelated (by simpa only [hs] using hrun)
      have hstep := machineStep_coin_le hs
      refine ⟨j + j', ?_, h', hthrough.trans hthrough', count, by omega, hf⟩
      rw [Nat.mul_succ]
      omega

private theorem throughUnconditionalJump {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : ℤ) (target : ℕ) (hcode : P.getD s.pc Instr.halt = .bltz reg target)
    (hreg : (s.memory reg).toInt < 0) :
    RunsThrough P ω 1 s ⟨target, s.coin, s.memory⟩ := by
  apply throughMachineStep
  simp only [machineStep, hcode, if_pos hreg]

private theorem throughTranslatedHalt {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (entry ret length pc : ℕ)
    (hcode : CodeAt P s.pc (guestInstructionCode entry ret length pc .halt))
    (hreg : (s.memory (-4)).toInt < 0) : RunsThrough P ω 1 s ⟨ret, s.coin, s.memory⟩ := by
  apply throughUnconditionalJump P ω s (-4) ret _ hreg
  have hpos : 0 < (guestInstructionCode entry ret length pc .halt).length := by
    rw [guestInstructionCode_length]
    decide
  simpa only [Nat.add_zero, guestInstructionCode, guestInstructionBody, List.cons_append, List.nil_append, List.getD_cons_zero]
    using hcode 0 hpos

private theorem throughTranslatedOne {v w base : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (entry ret length pc : ℕ) (a : ℤ) (ha : signedAddress v a)
    (hcode : CodeAt P s.pc (guestInstructionCode entry ret length pc (.one a)))
    (hb : s.memory (-1) = BitVec.ofNat w base) (hmod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hval : s.memory (guestLiteralCell a) = BitVec.ofInt w a) (hreg : (s.memory (-4)).toInt < 0) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧
      u.pc = guestBlockStart entry length (pc + 1) ∧ u.coin = s.coin ∧
      MemoryEmbeds base (fun j => if j = a then 1 else guest j) u.memory ∧
      ∀ j < (base : ℤ), j ≠ -5 → j ≠ -6 → u.memory j = s.memory j := by
  let next := guestBlockStart entry length (pc + 1)
  let body : List Instr := [.one (-6)] ++ guestStoreCode a (-6) ++ [Instr.bltz (-4) next]
  have hbody : CodeAt P s.pc body := (show CodeAt P s.pc
    (body ++ List.replicate (16 - body.length) Instr.halt) from hcode).split.1
  obtain ⟨hfirst, hlast⟩ := (show CodeAt P s.pc
      (([Instr.one (-6)] ++ guestStoreCode a (-6)) ++ [Instr.bltz (-4) next]) from hbody).split
  obtain ⟨hone, hstore⟩ := hfirst.split
  have hp : P.getD s.pc Instr.halt = .one (-6) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hone 0 Nat.zero_lt_one
  let t : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => if j = -6 then 1 else s.memory j⟩
  have ht : RunsThrough P ω 1 s t := throughMachineStep (by simp only [machineStep, hp, t])
  have hb₀ : (0 : ℤ) ≤ base := by positivity
  have hneLit : guestLiteralCell a ≠ -6 := by have ha := guestLiteralCell_bound a; omega
  have hmemT : MemoryEmbeds base guest t.memory := hmem.writeScratch (by omega : (-6 : ℤ) < base) 1
  have hcodeT : CodeAt P t.pc (guestStoreCode a (-6)) := hstore
  have hword : (1 : BitVec v).setWidth w = 1 := BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt hv
  obtain ⟨q, hq, hqpc, hqcoin, hqmem, hqkeep⟩ := throughGuestStoreCode hv hw hbound P ω t guest hmemT
    a (-6) ha hcodeT (by simpa only [t, show (-1 : ℤ) ≠ -6 by decide, if_false] using hb)
    (by simpa only [t, show (-2 : ℤ) ≠ -6 by decide, if_false] using hmod)
    (by simpa only [t, hneLit, if_false] using hval) 1
    (by simp only [t, hword, if_true]) (by decide)
  have hkeep (j : ℤ) (hj : j < base) (hj₅ : j ≠ -5) (hj₆ : j ≠ -6) : q.memory j = s.memory j := by
    rw [hqkeep j hj hj₅]
    simp only [t, if_neg hj₆]
  have hpc : P.getD q.pc Instr.halt = .bltz (-4) next := by
    rw [hqpc]
    simpa only [t, List.length_append, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add,
      List.getD_cons_zero, Nat.add_assoc] using hlast 0 Nat.zero_lt_one
  let u : ExecutionPoint w := ⟨next, q.coin, q.memory⟩
  have hflag : (q.memory (-4)).toInt < 0 := by
    rw [hkeep (-4) (by omega) (by decide) (by decide)]
    exact hreg
  have hu : RunsThrough P ω 1 q u := throughUnconditionalJump P ω q (-4) next hpc hflag
  have hlen : 1 + (guestStoreCode a (-6)).length + 1 ≤ 16 := by
    by_cases hs : a < 0 <;> simp [guestStoreCode, guestAddressCode, hs]
  exact ⟨_, hlen, u, (ht.trans hq).trans hu, rfl, hqcoin, hqmem, hkeep⟩

private structure GuestFrameHeader (v w base count : ℕ) (literals : List ℤ)
    (original memory : ℤ → BitVec w) : Prop where
  baseWord : memory (-1) = BitVec.ofNat w base
  modulus : memory (-2) = BitVec.ofNat w (2 ^ v)
  halfModulus : memory (-3) = BitVec.ofNat w (2 ^ (v - 1))
  jumpFlag : (memory (-4)).toInt < 0
  oneWord : memory (-15) = 1
  coinCount : memory (-8) = BitVec.ofNat w count
  literalWords : ∀ a ∈ literals, memory (guestLiteralCell a) = BitVec.ofInt w a
  preservedMemory : ∀ j < (base : ℤ), j ≠ -5 → j ≠ -6 → j ≠ -7 → j ≠ -8 → memory j = original j

private theorem GuestFrameHeader.preserved {v w base count : ℕ} {literals : List ℤ}
    {original memory next : ℤ → BitVec w} (h : GuestFrameHeader v w base count literals original memory)
    (hkeep : ∀ j < (base : ℤ), j ≠ -5 → j ≠ -6 → j ≠ -7 → next j = memory j) :
    GuestFrameHeader v w base count literals original next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkeep (-1) (by omega) (by decide) (by decide) (by decide)]
    exact h.baseWord
  · rw [hkeep (-2) (by omega) (by decide) (by decide) (by decide)]
    exact h.modulus
  · rw [hkeep (-3) (by omega) (by decide) (by decide) (by decide)]
    exact h.halfModulus
  · rw [hkeep (-4) (by omega) (by decide) (by decide) (by decide)]
    exact h.jumpFlag
  · rw [hkeep (-15) (by omega) (by decide) (by decide) (by decide)]
    exact h.oneWord
  · rw [hkeep (-8) (by omega) (by decide) (by decide) (by decide)]
    exact h.coinCount
  · intro a ha
    have hcell := guestLiteralCell_bound a
    rw [hkeep (guestLiteralCell a) (by omega) (by omega) (by omega) (by omega)]
    exact h.literalWords a ha
  · intro j hj h₅ h₆ h₇ h₈
    rw [hkeep j hj h₅ h₆ h₇]
    exact h.preservedMemory j hj h₅ h₆ h₇ h₈

private theorem GuestFrameHeader.incrementCount {v w base count : ℕ} {literals : List ℤ}
    {original memory : ℤ → BitVec w} (h : GuestFrameHeader v w base count literals original memory) :
    GuestFrameHeader v w base (count + 1) literals original
      (fun j => if j = -8 then BitVec.ofNat w (count + 1) else memory j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.baseWord
  · exact h.modulus
  · exact h.halfModulus
  · exact h.jumpFlag
  · exact h.oneWord
  · rfl
  · intro a ha
    have hcell := guestLiteralCell_bound a
    rw [if_neg (by omega)]
    exact h.literalWords a ha
  · intro j hj h₅ h₆ h₇ h₈
    simp only [if_neg h₈]
    exact h.preservedMemory j hj h₅ h₆ h₇ h₈

private theorem codeAtGuestBlock {front rear guest : List Instr} {entry ret : ℕ}
    (hentry : front.length = entry) (pc : ℕ) :
    CodeAt (front ++ guestProgramCode entry ret guest ++ rear)
      (guestBlockStart entry guest.length pc)
      (guestInstructionCode entry ret guest.length (min guest.length pc) (guest.getD pc Instr.halt)) := by
  have h := codeAtGuestInstruction (rear := rear) (guest := guest) (ret := ret) hentry
    (min guest.length pc) (Nat.min_le_left _ _)
  have hpc : guest.getD (min guest.length pc) Instr.halt = guest.getD pc Instr.halt := by
    by_cases hle : pc ≤ guest.length
    · rw [Nat.min_eq_right hle]
    · have hlt : guest.length ≤ pc := by omega
      rw [Nat.min_eq_left hlt, List.getD_eq_default _ _ (n := guest.length) le_rfl,
        List.getD_eq_default _ _ hlt]
  simpa only [guestBlockStart, ← min_assoc, min_self, hpc] using h

private def RelatedGuestState {v w : ℕ} (guest : List Instr) (entry base offset : ℕ) (original : ℤ → BitVec w)
    (s : ExecutionPoint v) (g : ExecutionPoint w) : Prop :=
  g.pc = guestBlockStart entry guest.length s.pc ∧ g.coin = s.coin + offset ∧
    GuestFrameHeader v w base s.coin (guest.flatMap instructionAddresses) original g.memory ∧
    MemoryEmbeds base s.memory g.memory

private theorem compiledSubroutineReturn {v w : ℕ} {original : ℤ → BitVec w} (guest front rear : List Instr)
    (base offset ret : ℕ) (ω : Coins)
    (advanceInstr : ∀ (s t : ExecutionPoint v) (g : ExecutionPoint w),
      RelatedGuestState guest front.length base offset original s g →
      machineStep guest (fun i => ω (i + offset)) s = some t →
      ∃ steps ≤ 16, ∃ g', RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps g g' ∧
        RelatedGuestState guest front.length base offset original t g')
    (fuel : ℕ) (s : ExecutionPoint v) (g : ExecutionPoint w) (mem : ℤ → BitVec v)
    (hrel : RelatedGuestState guest front.length base offset original s g)
    (hrun : exec guest (fun i => ω (i + offset)) fuel s.pc s.coin s.memory = some mem) :
    ∃ steps ≤ 16 * fuel, ∃ u, RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps g u ∧
      ∃ count ≤ s.coin + fuel, u.pc = ret ∧ u.coin = count + offset ∧
        GuestFrameHeader v w base count (guest.flatMap instructionAddresses) original u.memory ∧
        MemoryEmbeds base mem u.memory := by
  let host := front ++ guestProgramCode front.length ret guest ++ rear
  apply boundedSubroutineReturn guest host (fun i => ω (i + offset)) ω
    (RelatedGuestState guest front.length base offset original)
    (fun count final u => u.pc = ret ∧ u.coin = count + offset ∧
      GuestFrameHeader v w base count (guest.flatMap instructionAddresses) original u.memory ∧
      MemoryEmbeds base final u.memory) 16 advanceInstr _ fuel s g mem hrel hrun
  intro s g hsg hhalt
  have hins : guest.getD s.pc Instr.halt = .halt := by
    cases hi : guest.getD s.pc Instr.halt <;> simp only [machineStep, hi, Option.some_ne_none] at hhalt
    rfl
  have hc := codeAtGuestBlock (rear := rear) (guest := guest) (ret := ret) (front := front) rfl s.pc
  rw [hins, ← hsg.1] at hc
  refine ⟨1, by decide, ⟨ret, g.coin, g.memory⟩, ?_, rfl, hsg.2.1, hsg.2.2.1, hsg.2.2.2⟩
  exact throughTranslatedHalt host ω g front.length ret guest.length (min guest.length s.pc) hc hsg.2.2.1.jumpFlag

private theorem throughGuestScratchLoad {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (a dest : ℤ) (ha : signedAddress v a) (hLit : a ∈ literals) (hdest : dest = -6 ∨ dest = -7)
    (hcode : CodeAt P s.pc (guestLoadCode a dest)) :
    ∃ u, RunsThrough P ω (guestLoadCode a dest).length s u ∧
      u.pc = s.pc + (guestLoadCode a dest).length ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base count literals original u.memory ∧ MemoryEmbeds base guest u.memory ∧
      u.memory dest = (guest a).setWidth w ∧ ∀ j, j ≠ -5 → j ≠ dest → u.memory j = s.memory j := by
  let next : ℤ → BitVec w := fun j => if j = -5 then BitVec.ofInt w (guestAddress v base a) else s.memory j
  let u : ExecutionPoint w := ⟨s.pc + (guestLoadCode a dest).length, s.coin,
    fun j => if j = dest then (guest a).setWidth w else next j⟩
  have hrun : RunsThrough P ω (guestLoadCode a dest).length s u :=
    throughGuestLoadCode hv hw hbound P ω s guest hmem a dest ha hcode
      header.baseWord header.modulus (header.literalWords a hLit)
  have hkeep (j : ℤ) (h₅ : j ≠ -5) (hD : j ≠ dest) : u.memory j = s.memory j := by
    simp only [u, next, if_neg h₅, if_neg hD]
  have hdlt : dest < (base : ℤ) := by rcases hdest with rfl | rfl <;> omega
  have hUmem : MemoryEmbeds base guest u.memory :=
    (hmem.writeScratch (by omega : (-5 : ℤ) < base) (BitVec.ofInt w (guestAddress v base a))).writeScratch
      hdlt ((guest a).setWidth w)
  refine ⟨u, hrun, rfl, rfl, header.preserved ?_, hUmem, by simp [u], hkeep⟩
  intro j _ hj₅ hj₆ hj₇
  apply hkeep j hj₅
  rcases hdest with rfl | rfl <;> assumption

private inductive BinaryOpcode
  | add | sub | mul | udiv | umod

private def BinaryOpcode.instr : BinaryOpcode → ℤ → ℤ → ℤ → Instr
  | .add => Instr.add
  | .sub => Instr.sub
  | .mul => Instr.mul
  | .udiv => Instr.udiv
  | .umod => Instr.umod

private def BinaryOpcode.eval {w : ℕ} : BinaryOpcode → BitVec w → BitVec w → BitVec w
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .udiv => (· / ·)
  | .umod => (· % ·)

private def BinaryOpcode.truncateResult : BinaryOpcode → Bool
  | .add | .sub | .mul => true
  | .udiv | .umod => false

private def BinaryOpcode.scratchCode (op : BinaryOpcode) : List Instr :=
  [op.instr (-6) (-6) (-7)] ++ if op.truncateResult then [.umod (-6) (-6) (-2)] else []

private theorem throughGuestArithmeticCore {v w : ℕ} (hvw : v < w) (op : BinaryOpcode)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (x y : BitVec v)
    (hcode : CodeAt P s.pc op.scratchCode)
    (hx : s.memory (-6) = x.setWidth w) (hy : s.memory (-7) = y.setWidth w)
    (hmod : s.memory (-2) = BitVec.ofNat w (2 ^ v)) :
    RunsThrough P ω op.scratchCode.length s ⟨s.pc + op.scratchCode.length, s.coin,
      fun j => if j = -6 then (op.eval x y).setWidth w else s.memory j⟩ := by
  let raw := op.eval (s.memory (-6)) (s.memory (-7))
  let t : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => if j = -6 then raw else s.memory j⟩
  let goalWord := (op.eval x y).setWidth w
  have hp : P.getD s.pc Instr.halt = op.instr (-6) (-6) (-7) := by
    simpa only [Nat.add_zero, BinaryOpcode.scratchCode, List.cons_append, List.nil_append, List.getD_cons_zero] using
      hcode 0 (by simp [BinaryOpcode.scratchCode])
  have ht : RunsThrough P ω 1 s t := by
    apply throughMachineStep
    cases op <;> simp only [machineStep, hp, BinaryOpcode.instr, BinaryOpcode.eval, t, raw]
  have he := embeddedGuestArithmetic hvw x y
  have hword : (if op.truncateResult then raw % BitVec.ofNat w (2 ^ v) else raw) = goalWord := by
    simp only [raw, goalWord, hx, hy]
    cases op
    · exact he.1
    · exact he.2.1
    · exact he.2.2.1
    · exact he.2.2.2.1
    · exact he.2.2.2.2
  by_cases hr : op.truncateResult
  · have hp₁ : P.getD t.pc Instr.halt = .umod (-6) (-6) (-2) := by
      simpa only [BinaryOpcode.scratchCode, t, if_pos hr, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero] using hcode 1 (by simp [BinaryOpcode.scratchCode, hr])
    have hlen : op.scratchCode.length = 2 := by simp [BinaryOpcode.scratchCode, hr]
    have hval : t.memory (-6) % t.memory (-2) = goalWord := by
      simp only [t, show (-2 : ℤ) ≠ -6 by decide, if_false, if_true, hmod]
      simpa only [if_pos hr] using hword
    let u : ExecutionPoint w := ⟨s.pc + 2, s.coin, fun j => if j = -6 then goalWord else s.memory j⟩
    have hu : RunsThrough P ω 1 t u := by
      apply throughMachineStep
      simp only [machineStep, hp₁, hval]
      have hm : (fun j => if j = -6 then goalWord else t.memory j) =
          (fun j => if j = -6 then goalWord else s.memory j) := by
        funext j
        by_cases h : j = -6 <;> simp [t, h]
      change some (⟨s.pc + 2, s.coin, fun j => if j = -6 then goalWord else t.memory j⟩ : ExecutionPoint w) = _
      rw [hm]
    rw [hlen]
    exact ht.trans hu
  · have hlen : op.scratchCode.length = 1 := by simp [BinaryOpcode.scratchCode, hr]
    have hval : raw = goalWord := by simpa only [if_neg hr] using hword
    rw [hlen]
    simpa only [t, hval] using ht

private theorem throughTranslatedBinary {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (op : BinaryOpcode) (i j k : ℤ) (hi : signedAddress v i) (hj : signedAddress v j) (hk : signedAddress v k)
    (hil : i ∈ literals) (hjl : j ∈ literals) (hkl : k ∈ literals) (target : ℕ)
    (hcode : CodeAt P s.pc (guestLoadCode j (-6) ++ guestLoadCode k (-7) ++ op.scratchCode ++
      guestStoreCode i (-6) ++ [Instr.bltz (-4) target])) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧ u.pc = target ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base count literals original u.memory ∧
      MemoryEmbeds base (fun a => if a = i then op.eval (guest j) (guest k) else guest a) u.memory := by
  have hw : 0 < w := by omega
  obtain ⟨h1234, h5⟩ := hcode.split
  obtain ⟨h123, h4⟩ := h1234.split
  obtain ⟨h12, h3⟩ := h123.split
  obtain ⟨h1, h2⟩ := h12.split
  obtain ⟨s₁, hrun₁, hpc₁, hc₁, hheader₁, hmem₁, hreg₁, _⟩ :=
    throughGuestScratchLoad hv hw hbound P ω s guest hmem literals header j (-6) hj hjl (Or.inl rfl) h1
  have hcode₂ : CodeAt P s₁.pc (guestLoadCode k (-7)) := by rwa [hpc₁]
  obtain ⟨s₂, hrun₂, hpc₂, hc₂, hheader₂, hmem₂, hreg₂, hkeep₂⟩ :=
    throughGuestScratchLoad hv hw hbound P ω s₁ guest hmem₁ literals hheader₁ k (-7) hk hkl (Or.inr rfl) hcode₂
  have hreg₁' : s₂.memory (-6) = (guest j).setWidth w := by
    rw [hkeep₂ (-6) (by decide) (by decide), hreg₁]
  have hcode₃ : CodeAt P s₂.pc op.scratchCode := by
    rw [hpc₂, hpc₁]
    simpa only [List.length_append, Nat.add_assoc] using h3
  let value := op.eval (guest j) (guest k)
  let s₃ : ExecutionPoint w := ⟨s₂.pc + op.scratchCode.length, s₂.coin,
    fun a => if a = -6 then value.setWidth w else s₂.memory a⟩
  have hrun₃ : RunsThrough P ω op.scratchCode.length s₂ s₃ :=
    throughGuestArithmeticCore hvw op P ω s₂ (guest j) (guest k) hcode₃ hreg₁' hreg₂ hheader₂.modulus
  have hmem₃ : MemoryEmbeds base guest s₃.memory := hmem₂.writeScratch (by omega : (-6 : ℤ) < base) _
  have hheader₃ : GuestFrameHeader v w base count literals original s₃.memory := hheader₂.preserved (by
    intro a _ _ ha _
    simp only [s₃, if_neg ha])
  have hcode₄ : CodeAt P s₃.pc (guestStoreCode i (-6)) := by
    simp only [s₃, hpc₂, hpc₁]
    simpa only [List.length_append, Nat.add_assoc] using h4
  obtain ⟨s₄, hrun₄, hpc₄, hc₄, hmem₄, hkeep₄⟩ := throughGuestStoreCode hv hw hbound P ω s₃ guest hmem₃
    i (-6) hi hcode₄ hheader₃.baseWord hheader₃.modulus (hheader₃.literalWords i hil) value
    (by simp [s₃]) (by decide)
  have hheader₄ : GuestFrameHeader v w base count literals original s₄.memory := hheader₃.preserved (by
    intro a ha h5 _ _
    exact hkeep₄ a ha h5)
  have hcode₅ : P.getD s₄.pc Instr.halt = .bltz (-4) target := by
    rw [hpc₄]
    simp only [s₃, hpc₂, hpc₁]
    simpa only [List.length_append, Nat.add_assoc, Nat.add_zero, List.getD_cons_zero] using h5 0 Nat.zero_lt_one
  have hrun₅ := throughUnconditionalJump P ω s₄ (-4) target hcode₅ hheader₄.jumpFlag
  have hstep : (guestLoadCode j (-6)).length + (guestLoadCode k (-7)).length + op.scratchCode.length +
      (guestStoreCode i (-6)).length + 1 ≤ 16 := by
    cases op <;>
      simp only [guestLoadCode, guestStoreCode, guestAddressCode, BinaryOpcode.scratchCode,
        BinaryOpcode.truncateResult, List.length_append, List.length_cons, List.length_nil] <;>
      split_ifs <;> simp
  exact ⟨_, hstep, _, (((hrun₁.trans hrun₂).trans hrun₃).trans hrun₄).trans hrun₅, rfl,
    hc₄.trans (hc₂.trans hc₁), hheader₄, hmem₄⟩

private theorem throughGuestStoreAndJump {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (i : ℤ) (hi : signedAddress v i) (hil : i ∈ literals) (value : BitVec v)
    (hvalue : s.memory (-6) = value.setWidth w) (target : ℕ)
    (hcode : CodeAt P s.pc (guestStoreCode i (-6) ++ [Instr.bltz (-4) target])) :
    ∃ steps ≤ 4, ∃ u, RunsThrough P ω steps s u ∧ u.pc = target ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base count literals original u.memory ∧
      MemoryEmbeds base (fun a => if a = i then value else guest a) u.memory := by
  obtain ⟨hwrite, hjump⟩ := hcode.split
  obtain ⟨t, hthrough, hpc, hc, hmemT, hkeep⟩ := throughGuestStoreCode hv hw hbound P ω s guest hmem i (-6)
    hi hwrite header.baseWord header.modulus (header.literalWords i hil) value hvalue (by decide)
  have hT : GuestFrameHeader v w base count literals original t.memory := header.preserved (fun j hj h₅ _ _ => hkeep j hj h₅)
  have hp : P.getD t.pc Instr.halt = .bltz (-4) target := by
    rw [hpc]
    simpa only [Nat.add_zero, List.getD_cons_zero] using hjump 0 Nat.zero_lt_one
  have hJ := throughUnconditionalJump P ω t (-4) target hp hT.jumpFlag
  have hlen : (guestStoreCode i (-6)).length + 1 ≤ 4 := by
    by_cases hs : i < 0 <;> simp [guestStoreCode, guestAddressCode, hs]
  exact ⟨_, hlen, _, hthrough.trans hJ, rfl, hc, hT, hmemT⟩

private theorem throughTranslatedIndirectLoad {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (i j : ℤ) (hi : signedAddress v i) (hj : signedAddress v j) (hil : i ∈ literals) (hjl : j ∈ literals)
    (target : ℕ) (hcode : CodeAt P s.pc (guestLoadCode j (-6) ++ [.add (-5) (-1) (-6), .load (-6) (-5)] ++
      (guestStoreCode i (-6) ++ [Instr.bltz (-4) target]))) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧ u.pc = target ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base count literals original u.memory ∧
      MemoryEmbeds base (fun a => if a = i then guest (guest j).toInt else guest a) u.memory := by
  obtain ⟨hfront, htail⟩ := hcode.split
  obtain ⟨hfirst, hmiddle⟩ := hfront.split
  obtain ⟨s₁, hrun₁, hpc₁, hc₁, hd₁, hm₁, hv₁, _⟩ := throughGuestScratchLoad hv hw hbound P ω s guest hmem
    literals header j (-6) hj hjl (Or.inl rfl) hfirst
  have hmcode : CodeAt P s₁.pc [.add (-5) (-1) (-6), .load (-6) (-5)] := by rwa [hpc₁]
  have hp₀ : P.getD s₁.pc Instr.halt = .add (-5) (-1) (-6) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hmcode 0 (Nat.zero_lt_succ 1)
  have hp₁ : P.getD (s₁.pc + 1) Instr.halt = .load (-6) (-5) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hmcode 1 (Nat.lt_succ_self 1)
  let afterAddr : ℤ → BitVec w := fun a =>
    if a = -5 then s₁.memory (-1) + s₁.memory (-6) else s₁.memory a
  let value := guest (guest j).toInt
  let s₂ : ExecutionPoint w := ⟨s₁.pc + 2, s₁.coin, fun a => if a = -6 then value.setWidth w else afterAddr a⟩
  have ht : RunsThrough P ω 2 s₁ s₂ :=
    translatedGuestLoad hw hbound guest P ω s₁ hm₁ (guest j) (-1) (-6) (-5) (-6)
      hd₁.baseWord hv₁ (by omega) hp₀ hp₁
  have hm₂ : MemoryEmbeds base guest s₂.memory :=
    (hm₁.writeScratch (by omega : (-5 : ℤ) < base) (s₁.memory (-1) + s₁.memory (-6))).writeScratch
      (by omega : (-6 : ℤ) < base) (value.setWidth w)
  have hd₂ : GuestFrameHeader v w base count literals original s₂.memory := hd₁.preserved (by
    intro a _ h5 h6 _
    simp only [s₂, afterAddr, if_neg h5, if_neg h6])
  have hc₂ : CodeAt P s₂.pc (guestStoreCode i (-6) ++ [Instr.bltz (-4) target]) := by
    simp only [s₂, hpc₁]
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using htail
  obtain ⟨n, hn, u, hu, hp, hcoin, hd, hm⟩ := throughGuestStoreAndJump hv hw hbound P ω s₂ guest hm₂
    literals hd₂ i hi hil value (by simp [s₂]) target hc₂
  have hlen : (guestLoadCode j (-6)).length + 2 + n ≤ 16 := by
    by_cases hs : j < 0 <;> simp [guestLoadCode, guestAddressCode, hs] <;> omega
  exact ⟨_, hlen, u, (hrun₁.trans ht).trans hu, hp, hcoin.trans hc₁, hd, hm⟩

private theorem throughTranslatedIndirectStore {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hw : 0 < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (i j : ℤ) (hi : signedAddress v i) (hj : signedAddress v j) (hil : i ∈ literals) (hjl : j ∈ literals)
    (target : ℕ) (hcode : CodeAt P s.pc (guestLoadCode i (-6) ++ guestLoadCode j (-7) ++
      [.add (-5) (-1) (-6), .store (-5) (-7), .bltz (-4) target])) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧ u.pc = target ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base count literals original u.memory ∧
      MemoryEmbeds base (fun a => if a = (guest i).toInt then guest j else guest a) u.memory := by
  obtain ⟨h12, h3⟩ := hcode.split
  obtain ⟨h1, h2⟩ := h12.split
  obtain ⟨s₁, hrun₁, hpc₁, hc₁, hd₁, hm₁, hv₁, _⟩ := throughGuestScratchLoad hv hw hbound P ω s guest hmem
    literals header i (-6) hi hil (Or.inl rfl) h1
  have hcode₂ : CodeAt P s₁.pc (guestLoadCode j (-7)) := by rwa [hpc₁]
  obtain ⟨s₂, hrun₂, hpc₂, hc₂, hd₂, hm₂, hv₂, hkeep₂⟩ := throughGuestScratchLoad hv hw hbound P ω s₁ guest hm₁
    literals hd₁ j (-7) hj hjl (Or.inr rfl) hcode₂
  have hv₁' : s₂.memory (-6) = (guest i).setWidth w := by
    rw [hkeep₂ (-6) (by decide) (by decide), hv₁]
  have hcode₃ : CodeAt P s₂.pc [.add (-5) (-1) (-6), .store (-5) (-7), .bltz (-4) target] := by
    rw [hpc₂, hpc₁]
    simpa only [List.length_append, Nat.add_assoc] using h3
  have hp₀ : P.getD s₂.pc Instr.halt = .add (-5) (-1) (-6) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hcode₃ 0 (Nat.zero_lt_succ 2)
  have hp₁ : P.getD (s₂.pc + 1) Instr.halt = .store (-5) (-7) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hcode₃ 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  let afterAddr : ℤ → BitVec w := fun a =>
    if a = -5 then s₂.memory (-1) + s₂.memory (-6) else s₂.memory a
  let loc := guestAddress v base (guest i).toInt
  let value := (guest j).setWidth w
  let s₃ : ExecutionPoint w := ⟨s₂.pc + 2, s₂.coin, fun a => if a = loc then value else afterAddr a⟩
  have hl : (afterAddr (-5)).toInt = loc := by
    simp only [afterAddr, if_pos rfl, hd₂.baseWord, hv₁', loc]
    exact indirectGuestAddress hbound hw (guest i)
  have hs : afterAddr (-7) = value := by
    simpa only [afterAddr, show (-7 : ℤ) ≠ -5 by decide, if_false, value] using hv₂
  have hrun₃ : RunsThrough P ω 2 s₂ s₃ := by
    have h := throughAddressedStore P ω s₂ (-1) (-6) (-5) (-7) hp₀ hp₁
    change RunsThrough P ω 2 s₂ ⟨s₂.pc + 2, s₂.coin,
      fun a => if a = (afterAddr (-5)).toInt then afterAddr (-7) else afterAddr a⟩ at h
    rwa [hl, hs] at h
  have hmem₃ : MemoryEmbeds base (fun a => if a = (guest i).toInt then guest j else guest a) s₃.memory :=
    (hm₂.writeScratch (by omega : (-5 : ℤ) < base) (s₂.memory (-1) + s₂.memory (-6))).write hv
      ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩ (guest j)
  have hheader₃ : GuestFrameHeader v w base count literals original s₃.memory := hd₂.preserved (by
    intro a ha h5 _ _
    have hne : a ≠ loc := (ha.trans_le (guestAddress_bounds v base (guest i).toInt).1).ne
    simp only [s₃, afterAddr, if_neg hne, if_neg h5])
  have hp₂ : P.getD s₃.pc Instr.halt = .bltz (-4) target := by
    simpa only [s₃, List.getD_cons_succ, List.getD_cons_zero] using hcode₃ 2 (Nat.lt_succ_self 2)
  have hrun₄ := throughUnconditionalJump P ω s₃ (-4) target hp₂ hheader₃.jumpFlag
  have hlen : (guestLoadCode i (-6)).length + (guestLoadCode j (-7)).length + 2 + 1 ≤ 16 := by
    by_cases hi₀ : i < 0 <;> by_cases hj₀ : j < 0 <;> simp [guestLoadCode, guestAddressCode, hi₀, hj₀]
  exact ⟨_, hlen, _, ((hrun₁.trans hrun₂).trans hrun₃).trans hrun₄, rfl, hc₂.trans hc₁, hheader₃, hmem₃⟩

private theorem throughTranslatedCoin {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (i j : ℤ) (hi : signedAddress v i) (hj : signedAddress v j) (hil : i ∈ literals) (hjl : j ∈ literals)
    (target : ℕ) (hcode : CodeAt P s.pc (guestLoadCode j (-6) ++ [.coin (-6) (-6), .add (-8) (-8) (-15)] ++
      (guestStoreCode i (-6) ++ [Instr.bltz (-4) target]))) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧ u.pc = target ∧ u.coin = s.coin + 1 ∧
      GuestFrameHeader v w base (count + 1) literals original u.memory ∧
      MemoryEmbeds base (fun a => if a = i then BitVec.ofNat v (draw (ω s.coin) (guest j).toNat) else guest a)
        u.memory := by
  have hw : 0 < w := by omega
  obtain ⟨hfront, htail⟩ := hcode.split
  obtain ⟨hfirst, hmiddle⟩ := hfront.split
  obtain ⟨s₁, hrun₁, hpc₁, hc₁, hd₁, hm₁, hv₁, _⟩ := throughGuestScratchLoad hv hw hbound P ω s guest hmem
    literals header j (-6) hj hjl (Or.inl rfl) hfirst
  have hp : P.getD s₁.pc Instr.halt = .coin (-6) (-6) := by
    rw [hpc₁]
    simpa only [Nat.add_zero, List.getD_cons_zero] using hmiddle 0 (Nat.zero_lt_succ 1)
  let value := BitVec.ofNat v (draw (ω s.coin) (guest j).toNat)
  let s₂ : ExecutionPoint w := ⟨s₁.pc + 1, s₁.coin + 1, fun a => if a = -6 then value.setWidth w else s₁.memory a⟩
  have hdraw : BitVec.ofNat w (draw (ω s₁.coin) (s₁.memory (-6)).toNat) = value.setWidth w := by
    rw [hc₁, hv₁]
    exact embeddedGuestCoin hvw _ _
  have hrun₂ : RunsThrough P ω 1 s₁ s₂ := throughMachineStep (by simp only [machineStep, hp, hdraw, s₂])
  have hm₂ : MemoryEmbeds base guest s₂.memory := hm₁.writeScratch (by omega : (-6 : ℤ) < base) (value.setWidth w)
  have hd₂ : GuestFrameHeader v w base count literals original s₂.memory := hd₁.preserved (by
    intro a _ _ h6 _
    simp only [s₂, if_neg h6])
  have hinc : P.getD s₂.pc Instr.halt = .add (-8) (-8) (-15) := by
    simp only [s₂, hpc₁]
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hmiddle 1 (Nat.lt_succ_self 1)
  let s₃ : ExecutionPoint w :=
    ⟨s₂.pc + 1, s₂.coin, fun a => if a = -8 then BitVec.ofNat w (count + 1) else s₂.memory a⟩
  have hrun₃ : RunsThrough P ω 1 s₂ s₃ := by
    apply throughMachineStep
    simp only [machineStep, hinc, hd₂.coinCount, hd₂.oneWord, BitVec.ofNat_add, s₃]
    rfl
  have hm₃ : MemoryEmbeds base guest s₃.memory := hm₂.writeScratch (by omega : (-8 : ℤ) < base) _
  have hd₃ : GuestFrameHeader v w base (count + 1) literals original s₃.memory := hd₂.incrementCount
  have hc₃ : CodeAt P s₃.pc (guestStoreCode i (-6) ++ [Instr.bltz (-4) target]) := by
    simp only [s₃, s₂, hpc₁]
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using htail
  obtain ⟨n, hn, u, hu, hupc, hucoin, hd, hm⟩ := throughGuestStoreAndJump hv hw hbound P ω s₃ guest hm₃
    literals hd₃ i hi hil value (by simp [s₃, s₂]) target hc₃
  have hlen : (guestLoadCode j (-6)).length + 1 + 1 + n ≤ 16 := by
    by_cases hs : j < 0 <;> simp [guestLoadCode, guestAddressCode, hs] <;> omega
  exact ⟨_, hlen, u, ((hrun₁.trans hrun₂).trans hrun₃).trans hu, hupc,
    hucoin.trans (congrArg (· + 1) hc₁), hd, hm⟩

private theorem throughTranslatedBranch {v w base count : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (guest : ℤ → BitVec v) (hmem : MemoryEmbeds base guest s.memory)
    (literals : List ℤ) (header : GuestFrameHeader v w base count literals original s.memory)
    (i : ℤ) (hi : signedAddress v i) (hil : i ∈ literals) (next target : ℕ)
    (hcode : CodeAt P s.pc (guestLoadCode i (-6) ++
      [.sub (-6) (-6) (-3), .bltz (-6) next, .bltz (-4) target])) :
    ∃ steps ≤ 16, ∃ u, RunsThrough P ω steps s u ∧ u.pc = (if (guest i).toInt < 0 then target else next) ∧
      u.coin = s.coin ∧ GuestFrameHeader v w base count literals original u.memory ∧ MemoryEmbeds base guest u.memory := by
  have hw : 0 < w := by omega
  obtain ⟨h1, h2⟩ := hcode.split
  obtain ⟨s₁, hrun₁, hpc₁, hc₁, hd₁, hm₁, hv₁, _⟩ := throughGuestScratchLoad hv hw hbound P ω s guest hmem
    literals header i (-6) hi hil (Or.inl rfl) h1
  have h2' : CodeAt P s₁.pc [.sub (-6) (-6) (-3), .bltz (-6) next, .bltz (-4) target] := by rwa [hpc₁]
  have hp₀ : P.getD s₁.pc Instr.halt = .sub (-6) (-6) (-3) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using h2' 0 (Nat.zero_lt_succ 2)
  let flag := s₁.memory (-6) - s₁.memory (-3)
  let s₂ : ExecutionPoint w := ⟨s₁.pc + 1, s₁.coin, fun a => if a = -6 then flag else s₁.memory a⟩
  have hrun₂ : RunsThrough P ω 1 s₁ s₂ := throughMachineStep (by simp only [machineStep, hp₀, s₂, flag])
  have hp₁ : P.getD s₂.pc Instr.halt = .bltz (-6) next := by
    simpa only [s₂, List.getD_cons_succ, List.getD_cons_zero] using h2' 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  have hm₂ : MemoryEmbeds base guest s₂.memory := hm₁.writeScratch (by omega : (-6 : ℤ) < base) flag
  have hd₂ : GuestFrameHeader v w base count literals original s₂.memory := hd₁.preserved (by
    intro a _ _ h6 _
    simp only [s₂, if_neg h6])
  have htest : (guest i).toInt < 0 ↔ 0 ≤ (s₂.memory (-6)).toInt := by
    simpa only [s₂, if_pos rfl, if_true, flag, hv₁, hd₁.halfModulus] using embeddedGuestBranch hv hvw (guest i)
  have hlen : (guestLoadCode i (-6)).length ≤ 3 := by
    by_cases h : i < 0 <;> simp [guestLoadCode, guestAddressCode, h]
  by_cases h : (guest i).toInt < 0
  · let s₃ : ExecutionPoint w := ⟨s₂.pc + 1, s₂.coin, s₂.memory⟩
    have hrun₃ : RunsThrough P ω 1 s₂ s₃ := by
      apply throughMachineStep
      simp only [machineStep, hp₁, if_neg (not_lt_of_ge (htest.1 h)), s₃]
    have hp₂ : P.getD s₃.pc Instr.halt = .bltz (-4) target := by
      simpa only [s₃, s₂, List.getD_cons_succ, List.getD_cons_zero] using h2' 2 (Nat.lt_succ_self 2)
    have hrun₄ := throughUnconditionalJump P ω s₃ (-4) target hp₂ hd₂.jumpFlag
    exact ⟨_, by omega, _, ((hrun₁.trans hrun₂).trans hrun₃).trans hrun₄,
      by simp [h], hc₁, hd₂, hm₂⟩
  · have hflag : (s₂.memory (-6)).toInt < 0 := lt_of_not_ge (fun h' => h (htest.2 h'))
    have hrun₃ := throughUnconditionalJump P ω s₂ (-6) next hp₁ hflag
    exact ⟨_, by omega, _, (hrun₁.trans hrun₂).trans hrun₃, by simp [h], hc₁, hd₂, hm₂⟩

private theorem compiledBinaryAdvance {v w base : ℕ} {original : ℤ → BitVec w} (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (guest host : List Instr) (ω : Coins)
    (entry ret offset : ℕ) (s t : ExecutionPoint v) (g : ExecutionPoint w)
    (hrel : RelatedGuestState guest entry base offset original s g)
    (op : BinaryOpcode) (i j k : ℤ)
    (hcode : CodeAt host g.pc (guestInstructionCode entry ret guest.length s.pc (op.instr i j k)))
    (hinstr : guest.getD s.pc Instr.halt = op.instr i j k)
    (hfits : ∀ a ∈ instructionAddresses (op.instr i j k),
      signedAddress v a ∧ a ∈ guest.flatMap instructionAddresses)
    (hstep : machineStep guest (fun p => ω (p + offset)) s = some t) :
    ∃ steps ≤ 16, ∃ g', RunsThrough host ω steps g g' ∧ RelatedGuestState guest entry base offset original t g' := by
  have hi : i ∈ instructionAddresses (op.instr i j k) := by cases op <;> simp [BinaryOpcode.instr, instructionAddresses]
  have hj : j ∈ instructionAddresses (op.instr i j k) := by cases op <;> simp [BinaryOpcode.instr, instructionAddresses]
  have hk : k ∈ instructionAddresses (op.instr i j k) := by cases op <;> simp [BinaryOpcode.instr, instructionAddresses]
  let mem : ℤ → BitVec v := fun a => if a = i then op.eval (s.memory j) (s.memory k) else s.memory a
  have hs : machineStep guest (fun p => ω (p + offset)) s = some ⟨s.pc + 1, s.coin, mem⟩ := by
    cases op <;> simp only [machineStep, hinstr, BinaryOpcode.instr, BinaryOpcode.eval, mem]
  rw [hs, Option.some.injEq] at hstep
  subst t
  have hbody : CodeAt host g.pc (guestLoadCode j (-6) ++ guestLoadCode k (-7) ++ op.scratchCode ++
      guestStoreCode i (-6) ++ [Instr.bltz (-4) (guestBlockStart entry guest.length (s.pc + 1))]) := by
    have raw := hcode.body
    cases op <;>
      simpa only [guestInstructionBody, BinaryOpcode.instr, guestBinaryCode, BinaryOpcode.scratchCode,
        BinaryOpcode.truncateResult, Bool.false_eq_true, if_false, if_true, List.nil_append,
        List.append_nil, List.append_assoc] using raw
  obtain ⟨steps, hlen, g', hg, hpc, hcoin, hheader, hmem⟩ := throughTranslatedBinary hv hvw hbound host ω g
    s.memory hrel.2.2.2 (guest.flatMap instructionAddresses) hrel.2.2.1 op i j k (hfits i hi).1
    (hfits j hj).1 (hfits k hk).1 (hfits i hi).2 (hfits j hj).2 (hfits k hk).2 _ hbody
  exact ⟨steps, hlen, g', hg, hpc, hcoin.trans hrel.2.1, hheader, hmem⟩

private theorem compiledSubroutineAdvance {v w base : ℕ} {original : ℤ → BitVec w} (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (guest front rear : List Instr) (ω : Coins)
    (offset ret : ℕ) (hwidth : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (s t : ExecutionPoint v) (g : ExecutionPoint w)
    (hrel : RelatedGuestState guest front.length base offset original s g)
    (hstep : machineStep guest (fun p => ω (p + offset)) s = some t) :
    ∃ steps ≤ 16, ∃ g', RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps g g' ∧
      RelatedGuestState guest front.length base offset original t g' := by
  let host := front ++ guestProgramCode front.length ret guest ++ rear
  have hw : 0 < w := by omega
  have hnotHalt : guest.getD s.pc Instr.halt ≠ .halt := by
    intro hh
    simp only [machineStep, hh] at hstep
    cases hstep
  have hpc : s.pc < guest.length := by
    by_contra hh
    exact hnotHalt (List.getD_eq_default guest Instr.halt (Nat.le_of_not_gt hh))
  have hguestInstr : guest.getD s.pc Instr.halt ∈ guest := by
    rw [List.getD_eq_getElem guest Instr.halt hpc]
    exact List.getElem_mem hpc
  have hfits (ins : Instr) (he : guest.getD s.pc Instr.halt = ins) (a : ℤ)
      (ha : a ∈ instructionAddresses ins) : signedAddress v a ∧ a ∈ guest.flatMap instructionAddresses := by
    have ha' : a ∈ guest.flatMap instructionAddresses := List.mem_flatMap.2 ⟨ins, he ▸ hguestInstr, ha⟩
    exact ⟨addressesFitGuestWord guest hwidth ha', ha'⟩
  have hc := codeAtGuestBlock (front := front) (rear := rear) (guest := guest) (ret := ret) rfl s.pc
  rw [Nat.min_eq_right hpc.le, ← hrel.1] at hc
  let next := guestBlockStart front.length guest.length (s.pc + 1)
  have hd := hrel.2.2.1
  have hm := hrel.2.2.2
  cases hi : guest.getD s.pc Instr.halt with
  | halt => exact False.elim (hnotHalt hi)
  | one a =>
    have hfa := hfits (.one a) hi a (by simp [instructionAddresses])
    have hC : CodeAt host g.pc (guestInstructionCode front.length ret guest.length s.pc (.one a)) := by
      simpa only [hi] using hc
    obtain ⟨steps, hlen, u, hu, hupc, hucoin, humem, hukeep⟩ := throughTranslatedOne hv hw hbound host ω g
      s.memory hm front.length ret guest.length s.pc a hfa.1 hC hd.baseWord hd.modulus
      (hd.literalWords a hfa.2) hd.jumpFlag
    simp only [machineStep, hi, Option.some.injEq] at hstep
    subst t
    exact ⟨steps, hlen, u, hu, hupc, hucoin.trans hrel.2.1,
      hd.preserved (fun r hr h5 h6 _ => hukeep r hr h5 h6), humem⟩
  | add i j k =>
    exact compiledBinaryAdvance hv hvw hbound guest host ω front.length ret offset s t g hrel .add i j k
      (by simpa only [hi, BinaryOpcode.instr] using hc) hi (hfits _ hi) hstep
  | sub i j k =>
    exact compiledBinaryAdvance hv hvw hbound guest host ω front.length ret offset s t g hrel .sub i j k
      (by simpa only [hi, BinaryOpcode.instr] using hc) hi (hfits _ hi) hstep
  | mul i j k =>
    exact compiledBinaryAdvance hv hvw hbound guest host ω front.length ret offset s t g hrel .mul i j k
      (by simpa only [hi, BinaryOpcode.instr] using hc) hi (hfits _ hi) hstep
  | udiv i j k =>
    exact compiledBinaryAdvance hv hvw hbound guest host ω front.length ret offset s t g hrel .udiv i j k
      (by simpa only [hi, BinaryOpcode.instr] using hc) hi (hfits _ hi) hstep
  | umod i j k =>
    exact compiledBinaryAdvance hv hvw hbound guest host ω front.length ret offset s t g hrel .umod i j k
      (by simpa only [hi, BinaryOpcode.instr] using hc) hi (hfits _ hi) hstep
  | load i j =>
    have hi' := hfits (.load i j) hi i (by simp [instructionAddresses])
    have hj' := hfits (.load i j) hi j (by simp [instructionAddresses])
    have hbody : CodeAt host g.pc (guestLoadCode j (-6) ++ [.add (-5) (-1) (-6), .load (-6) (-5)] ++
        (guestStoreCode i (-6) ++ [Instr.bltz (-4) next])) := by
      simpa only [hi, guestInstructionBody, next, host, List.append_assoc] using hc.body
    obtain ⟨steps, hlen, u, hu, hupc, hucoin, hH, hM⟩ := throughTranslatedIndirectLoad hv hw hbound host ω g
      s.memory hm (guest.flatMap instructionAddresses) hd i j hi'.1 hj'.1 hi'.2 hj'.2 next hbody
    simp only [machineStep, hi, Option.some.injEq] at hstep
    subst t
    exact ⟨steps, hlen, u, hu, hupc, hucoin.trans hrel.2.1, hH, hM⟩
  | store i j =>
    have hi' := hfits (.store i j) hi i (by simp [instructionAddresses])
    have hj' := hfits (.store i j) hi j (by simp [instructionAddresses])
    have hbody : CodeAt host g.pc (guestLoadCode i (-6) ++ guestLoadCode j (-7) ++
        [.add (-5) (-1) (-6), .store (-5) (-7), .bltz (-4) next]) := by
      simpa only [hi, guestInstructionBody, next] using hc.body
    obtain ⟨steps, hlen, u, hu, hupc, hucoin, hH, hM⟩ := throughTranslatedIndirectStore hv hw hbound host ω g
      s.memory hm (guest.flatMap instructionAddresses) hd i j hi'.1 hj'.1 hi'.2 hj'.2 next hbody
    simp only [machineStep, hi, Option.some.injEq] at hstep
    subst t
    exact ⟨steps, hlen, u, hu, hupc, hucoin.trans hrel.2.1, hH, hM⟩
  | bltz i target =>
    have hi' := hfits (.bltz i target) hi i (by simp [instructionAddresses])
    let jump := guestBlockStart front.length guest.length target
    have hbody : CodeAt host g.pc (guestLoadCode i (-6) ++
        [.sub (-6) (-6) (-3), .bltz (-6) next, .bltz (-4) jump]) := by
      simpa only [hi, guestInstructionBody, next, jump] using hc.body
    obtain ⟨steps, hlen, u, hu, hupc, hucoin, hH, hM⟩ := throughTranslatedBranch hv hvw hbound host ω g
      s.memory hm (guest.flatMap instructionAddresses) hd i hi'.1 hi'.2 next jump hbody
    simp only [machineStep, hi, Option.some.injEq] at hstep
    subst t
    have hpc' : u.pc = guestBlockStart front.length guest.length
        (if (s.memory i).toInt < 0 then target else s.pc + 1) := by
      rw [hupc]
      split_ifs <;> rfl
    exact ⟨steps, hlen, u, hu, hpc', hucoin.trans hrel.2.1, hH, hM⟩
  | coin i j =>
    have hi' := hfits (.coin i j) hi i (by simp [instructionAddresses])
    have hj' := hfits (.coin i j) hi j (by simp [instructionAddresses])
    have hbody : CodeAt host g.pc (guestLoadCode j (-6) ++ [.coin (-6) (-6), .add (-8) (-8) (-15)] ++
        (guestStoreCode i (-6) ++ [Instr.bltz (-4) next])) := by
      simpa only [hi, guestInstructionBody, next, host, List.append_assoc] using hc.body
    obtain ⟨steps, hlen, u, hu, hupc, hucoin, hH, hM⟩ := throughTranslatedCoin hv hvw hbound host ω g
      s.memory hm (guest.flatMap instructionAddresses) hd i j hi'.1 hj'.1 hi'.2 hj'.2 next hbody
    simp only [machineStep, hi, Option.some.injEq] at hstep
    subst t
    have hcoin' : u.coin = s.coin + 1 + offset := by
      have h₀ := hrel.2.1
      omega
    exact ⟨steps, hlen, u, hu, hupc, hcoin', hH, by simpa only [hrel.2.1] using hM⟩

private theorem exactGuestProgramReturn {v w base : ℕ} {original : ℤ → BitVec w} (hv : 0 < v) (hvw : v < w)
    (hbound : base + 2 ^ v ≤ 2 ^ (w - 1)) (guest front rear : List Instr) (ω : Coins)
    (offset ret : ℕ) (hwidth : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (fuel : ℕ) (s : ExecutionPoint v) (g : ExecutionPoint w) (mem : ℤ → BitVec v)
    (hrel : RelatedGuestState guest front.length base offset original s g)
    (hrun : exec guest (fun p => ω (p + offset)) fuel s.pc s.coin s.memory = some mem) :
    ∃ steps ≤ 16 * fuel, ∃ u, RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps g u ∧
      ∃ count ≤ s.coin + fuel, u.pc = ret ∧ u.coin = count + offset ∧
        GuestFrameHeader v w base count (guest.flatMap instructionAddresses) original u.memory ∧
        MemoryEmbeds base mem u.memory :=
  compiledSubroutineReturn guest front rear base offset ret ω
    (compiledSubroutineAdvance hv hvw hbound guest front rear ω offset ret hwidth) fuel s g mem hrel hrun

private theorem logAccuracy (ℓ : ℕ) : Real.logb 2 (2 / epsOf ℓ) = (ℓ : ℝ) + 1 := by
  rw [epsOf, div_inv_eq_mul, ← pow_succ', Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_add, Nat.cast_one]

private theorem logNatLe (n : ℕ) (hn : 0 < n) : Real.logb 2 (n : ℝ) ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn').2
  rw [Real.rpow_natCast]
  exact_mod_cast n.lt_two_pow_self.le

private theorem logAfterBudgetSplit {N H ℓ m : ℕ} (hN : 0 < N) (hH : 0 < H)
    (hcount : N ≤ H * (ℓ + 1) ^ m) {q q' : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hq' : 0 < q') (hsplit : q / (2 * (N : ℝ)) ≤ q') :
    Real.logb 2 (2 / q') ≤ ((H : ℝ) + m + 2) * ((ℓ : ℝ) + 1) * Real.logb 2 (2 / q) := by
  let E : ℝ := (ℓ : ℝ) + 1
  let Q := Real.logb 2 (2 / q)
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hhr : (0 : ℝ) < H := by exact_mod_cast hH
  have hE : 0 < E := by dsimp [E]; positivity
  have hE₁ : 1 ≤ E := le_add_of_nonneg_left (Nat.cast_nonneg ℓ)
  have hC : (0 : ℝ) ≤ H + (m : ℝ) := by positivity
  have hQ : 1 ≤ Q := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hq).2 (by linarith))
  have hNcap : (N : ℝ) ≤ H * E ^ m := by dsimp [E]; exact_mod_cast hcount
  have hNlog : Real.logb 2 (N : ℝ) ≤ ((H : ℝ) + m) * E := calc
    _ ≤ Real.logb 2 ((H : ℝ) * E ^ m) := Real.logb_le_logb_of_le (by norm_num) hnr hNcap
    _ = Real.logb 2 (H : ℝ) + (m : ℝ) * Real.logb 2 E := by
      rw [Real.logb_mul hhr.ne' (pow_ne_zero _ hE.ne'), Real.logb_pow]
    _ ≤ (H : ℝ) + m * E := by
      have h₁ : Real.logb 2 E ≤ E := by dsimp [E]; exact_mod_cast logNatLe (ℓ + 1) (by omega)
      exact add_le_add (logNatLe H hH) (mul_le_mul_of_nonneg_left h₁ (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE₁ hhr.le]
  have hratio : 2 / q' ≤ 4 * (N : ℝ) / q := by
    apply (div_le_div_iff₀ hq' hq).2
    have hr := (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).1 hsplit
    nlinarith only [hr]
  calc
    _ ≤ Real.logb 2 (4 * (N : ℝ) / q) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
    _ = 1 + Real.logb 2 (N : ℝ) + Q := by
      rw [show 4 * (N : ℝ) / q = (2 * (N : ℝ)) * (2 / q) by ring,
        Real.logb_mul (by positivity : 0 < 2 * (N : ℝ)).ne' (by positivity : 0 < 2 / q).ne',
        Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hnr.ne', Real.logb_self_eq_one (by norm_num)]
    _ ≤ 1 + ((H : ℝ) + m) * E + Q := by linarith
    _ ≤ ((H : ℝ) + m + 2) * E * Q := by
      have hQ' : Q ≤ E * Q := by nlinarith [mul_le_mul_of_nonneg_right hE₁ (by linarith : 0 ≤ Q)]
      have hE' : E ≤ E * Q := by nlinarith [mul_le_mul_of_nonneg_left hQ hE.le]
      have hEC : 1 ≤ E * Q := hE₁.trans hE'
      have hh := mul_le_mul_of_nonneg_left hE' hC
      nlinarith only [hQ', hEC, hh]

private theorem polylogAfterBudgetSplit (n ℓ c m H N : ℕ) (hN : 0 < N) (hH : 0 < H)
    (hcount : N ≤ H * (ℓ + 1) ^ m) {q q' : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hq' : 0 < q') (hq'₁ : q' ≤ 1) (hsplit : q / (2 * (N : ℝ)) ≤ q') :
    polylog3 n (epsOf ℓ) q' c ≤ ((H : ℝ) + m + 2) ^ c * polylog3 n (epsOf ℓ) q (2 * c) := by
  simp only [polylog3, logAccuracy]
  rw [pow_mul, ← mul_pow]
  set A := Real.logb 2 ((n : ℝ) + 2)
  set E := (ℓ : ℝ) + 1
  set Q := Real.logb 2 (2 / q)
  set Q' := Real.logb 2 (2 / q')
  set C := ((H : ℝ) + m + 2)
  have hA : 1 ≤ A := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hE : 1 ≤ E := le_add_of_nonneg_left (Nat.cast_nonneg ℓ)
  have hQ₁ (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) : 1 ≤ Real.logb 2 (2 / p) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hp).2 (by linarith))
  have hQ : 1 ≤ Q := hQ₁ q hq hq₁
  have hQ' : 1 ≤ Q' := hQ₁ q' hq' hq'₁
  have hA₀ : 0 ≤ A := by linarith
  have hE₀ : 0 ≤ E := by linarith
  have hQ₀ : 0 ≤ Q := by linarith
  have hQ'₀ : 0 ≤ Q' := by linarith
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hEbase : E ≤ A * E * Q := calc
    _ ≤ A * E := by nlinarith [mul_le_mul_of_nonneg_right hA hE₀]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hQ (mul_nonneg hA₀ hE₀)]
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hA₀ hE₀) hQ'₀)
  calc
    A * E * Q' ≤ A * E * (C * E * Q) :=
      mul_le_mul_of_nonneg_left (logAfterBudgetSplit hN hH hcount hq hq₁ hq' hsplit) (mul_nonneg hA₀ hE₀)
    _ = (C * (A * E * Q)) * E := by ring
    _ ≤ (C * (A * E * Q)) * (A * E * Q) := mul_le_mul_of_nonneg_left hEbase (by positivity)
    _ = _ := by ring

private theorem widenInputWord {v w : ℕ} (hvw : v ≤ w) {a : ℤ} (ha : 0 ≤ a) (hfit : a < (2 : ℤ) ^ v) :
    (BitVec.ofInt v a).setWidth w = BitVec.ofInt w a := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hNa : a.toNat < 2 ^ v := by exact_mod_cast (show (a.toNat : ℤ) < (2 : ℤ) ^ v by rwa [ha'])
  rw [← ha', BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le hvw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNa,
    Nat.mod_eq_of_lt (hNa.trans_le (Nat.pow_le_pow_right (by decide) hvw))]

private theorem embeddedInputFromWrittenWords {v w base : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    (xs : List ℤ) (hlen : xs.length ≤ 2 ^ (v - 1)) (hwords : ∀ a ∈ xs, 0 ≤ a ∧ a < (2 : ℤ) ^ v)
    (host : ℤ → BitVec w)
    (hwrote : ∀ j < xs.length, host ((base : ℤ) + j) = BitVec.ofInt w (xs.getD j 0))
    (hzero : ∀ j : ℕ, xs.length ≤ j → j < 2 ^ v → host ((base : ℤ) + j) = 0) :
    MemoryEmbeds base (loadWords v xs) host := by
  intro a ha
  let j := (BitVec.ofInt v a).toNat
  have hvalid : j < 2 ^ v := (BitVec.ofInt v a).isLt
  change host ((base : ℤ) + j) = (loadWords v xs a).setWidth w
  by_cases hs : a < 0
  · have hlow : xs.length ≤ j := by
      have hj : (j : ℤ) = a + 2 ^ v := by
        simpa only [j, if_pos hs] using literalUnsignedValue hv ha
      have hpow : (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
      have hr : (xs.length : ℤ) ≤ (2 : ℤ) ^ (v - 1) := by exact_mod_cast hlen
      have habs := ha.1
      exact_mod_cast (show (xs.length : ℤ) ≤ (j : ℤ) by omega)
    rw [hzero j hlow hvalid]
    simp only [loadWords, if_pos hs]
    exact (BitVec.setWidth_zero w v).symm
  · have hj : j = a.toNat := by
      have hj' : (j : ℤ) = a := by simpa only [j, if_neg hs] using literalUnsignedValue hv ha
      rw [← Int.toNat_of_nonneg (le_of_not_gt hs)] at hj'
      exact_mod_cast hj'
    rw [hj]
    simp only [loadWords, if_neg hs]
    by_cases h : a.toNat < xs.length
    · have hm : xs.getD a.toNat 0 ∈ xs := by
        rw [List.getD_eq_getElem xs 0 h]
        exact List.getElem_mem h
      rw [hwrote a.toNat h, widenInputWord hvw (hwords _ hm).1 (hwords _ hm).2]
    · rw [hzero a.toNat (Nat.le_of_not_gt h) (hj ▸ hvalid), List.getD_eq_default xs 0 (Nat.le_of_not_gt h)]
      exact (BitVec.setWidth_zero w v).symm

private theorem readEmbeddedNat {v w base : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    {guest : ℤ → BitVec v} {host : ℤ → BitVec w} (hmem : MemoryEmbeds base guest host)
    {a : ℤ} (ha₀ : 0 ≤ a) (ha₁ : a < (2 : ℤ) ^ (v - 1)) :
    (host ((base : ℤ) + a)).toNat = (guest a).toNat := by
  have ha : signedAddress v a := ⟨by
    have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ (v - 1) := by positivity
    omega, ha₁⟩
  have haddr : guestAddress v base a = (base : ℤ) + a := by
    simp only [guestAddress, literalUnsignedValue hv ha, if_neg (not_lt_of_ge ha₀)]
  rw [← haddr, hmem a ha, BitVec.toNat_setWidth_of_le hvw]

private theorem embeddedRationalOutput {v w base : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    {guest : ℤ → BitVec v} {host : ℤ → BitVec w} (hmem : MemoryEmbeds base guest host)
    (d : ℕ) (hsize : 2 * (outCount guest * d) + 2 ≤ 2 ^ (v - 1)) :
    outRatSet d (fun a => host ((base : ℤ) + a)) = outRatSet d guest := by
  let view : ℤ → BitVec w := fun a => host ((base : ℤ) + a)
  have hcount : outCount view = outCount guest := readEmbeddedNat hv hvw hmem (by decide) (by positivity)
  have hrow (r : ℕ) (hr : r < outCount guest) : outRatVec d view r = outRatVec d guest r := by
    funext i
    have hidx : r * d + i.val < outCount guest * d := calc
      _ < r * d + d := Nat.add_lt_add_left i.isLt _
      _ = (r + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hb₁ : 1 + 2 * (r * d + i.val) < 2 ^ (v - 1) := by omega
    have hb₂ : 2 + 2 * (r * d + i.val) < 2 ^ (v - 1) := by omega
    have h1 := readEmbeddedNat hv hvw hmem (a := 1 + 2 * ((r * d + i.val : ℕ) : ℤ))
      (by positivity) (by exact_mod_cast hb₁)
    have h2 := readEmbeddedNat hv hvw hmem (a := 2 + 2 * ((r * d + i.val : ℕ) : ℤ))
      (by positivity) (by exact_mod_cast hb₂)
    simp only [outRatVec, view, h1, h2]
  change outRatSet d view = outRatSet d guest
  ext x
  simp only [outRatSet, Set.mem_ofPred_eq, hcount]
  exact exists_congr (fun r => and_congr_right (fun hr => by rw [hrow r hr]))

private def copyFrameWordsCode (entry exit : ℕ) : List Instr :=
  [.bltz (-9) exit, .add (-12) (-10) (-9), .load (-14) (-12),
    .add (-13) (-11) (-9), .store (-13) (-14), .sub (-9) (-9) (-15), .bltz (-16) entry]

private theorem copyFrameWordStep {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit src dst n c : ℕ) (memory : ℤ → BitVec w)
    (hcode : CodeAt P entry (copyFrameWordsCode entry exit))
    (hs : src + n < 2 ^ (w - 1)) (hd : dst + n < 2 ^ (w - 1))
    (hSrc : memory (-10) = BitVec.ofInt w (src : ℤ))
    (hDst : memory (-11) = BitVec.ofInt w (dst : ℤ))
    (hIndex : memory (-9) = BitVec.ofInt w (n : ℤ))
    (hOne : memory (-15) = BitVec.ofInt w 1) (hJump : (memory (-16)).toInt < 0) :
    ∃ next : ℤ → BitVec w, RunsThrough P ω 7 ⟨entry, c, memory⟩ ⟨entry, c, next⟩ ∧
      next (-9) = BitVec.ofInt w ((n : ℤ) - 1) ∧
      (∀ j : ℤ, j ≠ -9 → j ≠ -12 → j ≠ -13 → j ≠ -14 → j ≠ (dst : ℤ) + n → next j = memory j) ∧
      next ((dst : ℤ) + n) = memory ((src : ℤ) + n) := by
  let a : ℤ := (src : ℤ) + n
  let b : ℤ := (dst : ℤ) + n
  let av := BitVec.ofInt w a
  let bv := BitVec.ofInt w b
  let word := memory a
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hws : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by positivity
  have hsa : a < (2 : ℤ) ^ (w - 1) := by dsimp [a]; exact_mod_cast hs
  have hdb : b < (2 : ℤ) ^ (w - 1) := by dsimp [b]; exact_mod_cast hd
  have hSa : av.toInt = a := int_word hw (by omega) hsa
  have hDb : bv.toInt = b := int_word hw (by omega) hdb
  have hIdx : ¬ (memory (-9)).toInt < 0 := by
    rw [hIndex, int_word hw (by omega) (by dsimp [a] at hsa; omega)]
    omega
  have hsrcAdd : memory (-10) + memory (-9) = av := by rw [hSrc, hIndex, ← BitVec.ofInt_add]
  have hdstAdd : memory (-11) + memory (-9) = bv := by rw [hDst, hIndex, ← BitVec.ofInt_add]
  have hdec : memory (-9) - memory (-15) = BitVec.ofInt w ((n : ℤ) - 1) := by
    rw [hIndex, hOne, word_sub]
  let next : ℤ → BitVec w := fun j =>
    if j = -9 then BitVec.ofInt w ((n : ℤ) - 1)
    else if j = b then word
    else if j = -13 then bv
    else if j = -14 then word
    else if j = -12 then av else memory j
  have hc (i : ℕ) (hi : i < 7) : P.getD (entry + i) Instr.halt = (copyFrameWordsCode entry exit).getD i Instr.halt :=
    hcode i hi
  have h₀ : P.getD entry Instr.halt = .bltz (-9) exit := by simpa [copyFrameWordsCode] using hc 0 (by decide)
  have h₁ : P.getD (entry + 1) Instr.halt = .add (-12) (-10) (-9) := by
    simpa [copyFrameWordsCode] using hc 1 (by decide)
  have h₂ : P.getD (entry + 2) Instr.halt = .load (-14) (-12) := by
    simpa [copyFrameWordsCode] using hc 2 (by decide)
  have h₃ : P.getD (entry + 3) Instr.halt = .add (-13) (-11) (-9) := by
    simpa [copyFrameWordsCode] using hc 3 (by decide)
  have h₄ : P.getD (entry + 4) Instr.halt = .store (-13) (-14) := by
    simpa [copyFrameWordsCode] using hc 4 (by decide)
  have h₅ : P.getD (entry + 5) Instr.halt = .sub (-9) (-9) (-15) := by
    simpa [copyFrameWordsCode] using hc 5 (by decide)
  have h₆ : P.getD (entry + 6) Instr.halt = .bltz (-16) entry := by
    simpa [copyFrameWordsCode] using hc 6 (by decide)
  have ha₁ : a ≠ -12 := by omega
  have hb₁ : (-9 : ℤ) ≠ b := by omega
  have hb₂ : (-15 : ℤ) ≠ b := by omega
  have hb₃ : (-16 : ℤ) ≠ b := by omega
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro fuel
    change exec P ω (7 + fuel) entry c memory = exec P ω fuel entry c next
    rw [show 7 + fuel = ((((((fuel + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [h₀, if_neg hIdx]
      rw [exec]
      simp only [h₁, hsrcAdd]
      rw [exec]
      simp (config := { decide := true }) only [h₂, if_true, if_false, hSa, ha₁, show memory a = word from rfl]
      rw [exec]
      simp (config := { decide := true }) only [h₃, if_true, if_false, hdstAdd]
      rw [exec]
      simp (config := { decide := true }) only [h₄, if_true, if_false, hDb]
      rw [exec]
      simp (config := { decide := true }) only [h₅, if_true, if_false, hb₁, hb₂, hdec]
      rw [exec]
      simp (config := { decide := true }) only [h₆, if_true, if_false, hb₃, hJump]
  · simp [next]
  · intro j hj₉ hj₁₂ hj₁₃ hj₁₄ hjd
    simp [next, hj₉, hj₁₂, hj₁₃, hj₁₄, hjd, b]
  · simp [next, show b ≠ -9 by omega, b, word, a]

private theorem copyFrameWordLoop {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit src dst n c : ℕ) (memory : ℤ → BitVec w)
    (hcode : CodeAt P entry (copyFrameWordsCode entry exit))
    (hs : src + n ≤ 2 ^ (w - 1)) (hd : dst + n ≤ 2 ^ (w - 1)) (hdisj : src + n ≤ dst ∨ dst + n ≤ src)
    (hSrc : memory (-10) = BitVec.ofInt w (src : ℤ))
    (hDst : memory (-11) = BitVec.ofInt w (dst : ℤ))
    (hIndex : memory (-9) = BitVec.ofInt w ((n : ℤ) - 1))
    (hOne : memory (-15) = BitVec.ofInt w 1) (hJump : (memory (-16)).toInt < 0) :
    ∃ out : ℤ → BitVec w, RunsThrough P ω (7 * n + 1) ⟨entry, c, memory⟩ ⟨exit, c, out⟩ ∧
      ∀ j : ℤ, j ≠ -9 → j ≠ -12 → j ≠ -13 → j ≠ -14 → out j =
        if (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + n then
        memory ((src : ℤ) + (j - dst)) else memory j := by
  induction n generalizing memory with
  | zero =>
    have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
    have hneg : (memory (-9)).toInt < 0 := by
      rw [hIndex, int_word hw (by omega) (by omega)]
      norm_num
    have hpc : P.getD entry Instr.halt = .bltz (-9) exit := by
      simpa [copyFrameWordsCode] using hcode 0 (by change 0 < 7; decide)
    refine ⟨memory, throughUnconditionalJump P ω ⟨entry, c, memory⟩ (-9) exit hpc hneg, ?_⟩
    intro j _ _ _ _
    simp
  | succ n ih =>
    have hs' : src + n < 2 ^ (w - 1) := by omega
    have hd' : dst + n < 2 ^ (w - 1) := by omega
    have hn : memory (-9) = BitVec.ofInt w (n : ℤ) := by rw [hIndex]; congr 1; omega
    obtain ⟨next, hstep, hnNext, hkeep, hcopy⟩ := copyFrameWordStep hw P ω entry exit src dst n c memory
      hcode hs' hd' hSrc hDst hn hOne hJump
    have hdisj' : src + n ≤ dst ∨ dst + n ≤ src := by rcases hdisj with h | h <;> omega
    obtain ⟨out, htail, hout⟩ := ih next (by omega) (by omega) hdisj'
      (by rw [hkeep (-10) (by decide) (by decide) (by decide) (by decide) (by omega), hSrc])
      (by rw [hkeep (-11) (by decide) (by decide) (by decide) (by decide) (by omega), hDst]) hnNext
      (by rw [hkeep (-15) (by decide) (by decide) (by decide) (by decide) (by omega), hOne])
      (by rwa [hkeep (-16) (by decide) (by decide) (by decide) (by decide) (by omega)])
    refine ⟨out, ?_, ?_⟩
    · rw [show 7 * (n + 1) + 1 = 7 + (7 * n + 1) by omega]
      exact hstep.trans htail
    · intro j hj9 hj12 hj13 hj14
      have hold (a : ℤ) (ha : 0 ≤ a) (hne : a ≠ (dst : ℤ) + n) : next a = memory a :=
        hkeep a (by omega) (by omega) (by omega) (by omega) hne
      rw [hout j hj9 hj12 hj13 hj14]
      by_cases hPrev : (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + n
      · have hFull : (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + (n + 1 : ℕ) := ⟨hPrev.1, by omega⟩
        rw [if_pos hPrev, if_pos hFull]
        have hneq : (src : ℤ) + (j - dst) ≠ (dst : ℤ) + n := by
          rcases hdisj with h | h <;> omega
        exact hold _ (by omega) hneq
      · by_cases hFull : (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + (n + 1 : ℕ)
        · have hEq : j = (dst : ℤ) + n := by omega
          rw [if_neg hPrev, if_pos hFull, hEq, hcopy]
          congr 1
          omega
        · rw [if_neg hPrev, if_neg hFull]
          exact hkeep j hj9 hj12 hj13 hj14 (by omega)

private def copyStoredArrayCode (entry exit : ℕ) : List Instr :=
  [.sub (-9) (-18) (-15), .add (-10) (-19) (-28), .add (-11) (-20) (-28)] ++
    copyFrameWordsCode (entry + 3) exit

private theorem throughCopyStoredArray {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (exit src dst n : ℕ) (hCode : CodeAt P s.pc (copyStoredArrayCode s.pc exit))
    (hs : src + n ≤ 2 ^ (w - 1)) (hd : dst + n ≤ 2 ^ (w - 1)) (hdisj : src + n ≤ dst ∨ dst + n ≤ src)
    (hSrc : s.memory (-19) = BitVec.ofInt w (src : ℤ)) (hDst : s.memory (-20) = BitVec.ofInt w (dst : ℤ))
    (hLength : s.memory (-18) = BitVec.ofInt w (n : ℤ)) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (7 * n + 4) s ⟨exit, s.coin, out⟩ ∧
      (∀ j : ℤ, 0 ≤ j → out j = if (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + n then
        s.memory ((src : ℤ) + (j - dst)) else s.memory j) ∧
      (∀ j : ℤ, j < 0 → (j < -14 ∨ -9 < j) → out j = s.memory j) := by
  obtain ⟨hInit, hTail⟩ := (show CodeAt P s.pc
    ([.sub (-9) (-18) (-15), .add (-10) (-19) (-28), .add (-11) (-20) (-28)] ++
      copyFrameWordsCode (s.pc + 3) exit) from hCode).split
  have hp₀ : P.getD s.pc Instr.halt = .sub (-9) (-18) (-15) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hInit 0 (Nat.zero_lt_succ 2)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .add (-10) (-19) (-28) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hInit 1 (by decide)
  have hp₂ : P.getD (s.pc + 2) Instr.halt = .add (-11) (-20) (-28) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hInit 2 (by decide)
  have hPlusZero (i : ℤ) : s.memory i + s.memory (-28) = s.memory i := by
    rw [hZero]
    exact BitVec.add_zero _
  have hAddSrc := hPlusZero (-19)
  have hAddDst := hPlusZero (-20)
  rw [hSrc] at hAddSrc
  rw [hDst] at hAddDst
  let mid : ExecutionPoint w :=
    ⟨s.pc + 3, s.coin, fun j => if j = -11 then BitVec.ofInt w (dst : ℤ)
      else if j = -10 then BitVec.ofInt w (src : ℤ)
      else if j = -9 then BitVec.ofInt w ((n : ℤ) - 1) else s.memory j⟩
  have hSetup : RunsThrough P ω 3 s mid := by
    intro fuel
    rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hLength, hOne, word_sub]
      rw [exec]
      simp (config := { decide := true }) only [hp₁, if_false, hSrc, hAddSrc]
      rw [exec]
      simp (config := { decide := true }) only [show s.pc + 1 + 1 = s.pc + 2 by omega, hp₂, if_false, hDst, hAddDst]
  obtain ⟨out, hRun, hMem⟩ := copyFrameWordLoop hw P ω (s.pc + 3) exit src dst n s.coin mid.memory
    hTail hs hd hdisj (by simp [mid]) (by simp [mid]) (by simp [mid])
    (by simp [mid, hOne]) (by simpa [mid] using hJump)
  have hUnchanged (j : ℤ) (hj₉ : j ≠ -9) (hj₁₀ : j ≠ -10) (hj₁₁ : j ≠ -11) :
      mid.memory j = s.memory j := by simp only [mid, if_neg hj₉, if_neg hj₁₀, if_neg hj₁₁]
  refine ⟨out, ?_, ?_, ?_⟩
  · rw [show 7 * n + 4 = 3 + (7 * n + 1) by omega]
    exact hSetup.trans hRun
  · intro j hj
    rw [hMem j (by omega) (by omega) (by omega) (by omega)]
    by_cases hIn : (dst : ℤ) ≤ j ∧ j < (dst : ℤ) + n
    · simp only [if_pos hIn]
      exact hUnchanged _ (by omega) (by omega) (by omega)
    · simp only [if_neg hIn]
      exact hUnchanged j (by omega) (by omega) (by omega)
  · intro j hj hj'
    have hj9 : j ≠ -9 := by rcases hj' with h | h <;> omega
    have hj10 : j ≠ -10 := by rcases hj' with h | h <;> omega
    have hj11 : j ≠ -11 := by rcases hj' with h | h <;> omega
    have hj12 : j ≠ -12 := by rcases hj' with h | h <;> omega
    have hj13 : j ≠ -13 := by rcases hj' with h | h <;> omega
    have hj14 : j ≠ -14 := by rcases hj' with h | h <;> omega
    rw [hMem j hj9 hj12 hj13 hj14, if_neg (by omega)]
    exact hUnchanged j hj9 hj10 hj11

private def writeIndirectWordsCode (ptr one : ℤ) (sources : List ℤ) : List Instr :=
  sources.flatMap fun j => [.store ptr j, .add ptr ptr one]

private theorem writeIndirectWordsCode_length (ptr one : ℤ) (sources : List ℤ) :
    (writeIndirectWordsCode ptr one sources).length = 2 * sources.length := by
  induction sources with
  | nil => rfl
  | cons head tail ih =>
    change ([Instr.store ptr head, Instr.add ptr ptr one] ++ writeIndirectWordsCode ptr one tail).length =
      2 * (head :: tail).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem throughWriteIndirectWords {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (ptr one : ℤ) (hPtr : ptr < 0) (hOne : one < 0) (hPtrOne : ptr ≠ one)
    (sources : List ℤ) (hSource : ∀ j ∈ sources, j < 0 ∧ j ≠ ptr) (start : ℕ)
    (hFit : start + sources.length ≤ 2 ^ (w - 1))
    (hStart : s.memory ptr = BitVec.ofInt w (start : ℤ)) (hUnit : s.memory one = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (writeIndirectWordsCode ptr one sources)) :
    ∃ t, RunsThrough P ω (2 * sources.length) s t ∧ t.pc = s.pc + 2 * sources.length ∧
      t.coin = s.coin ∧ t.memory ptr = BitVec.ofInt w ((start + sources.length : ℕ) : ℤ) ∧
      (∀ j : ℤ, j ≠ ptr → t.memory j = if (start : ℤ) ≤ j ∧ j < (start : ℤ) + sources.length then
        s.memory (sources.getD (j - (start : ℤ)).toNat 0) else s.memory j) := by
  induction sources generalizing start s with
  | nil =>
    refine ⟨s, by simp [RunsThrough], by simp, rfl, by simpa using hStart, ?_⟩
    intro j _
    simp
  | cons a tail ih =>
    obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc
      ([.store ptr a, .add ptr ptr one] ++ writeIndirectWordsCode ptr one tail) from hCode).split
    have hp₀ : P.getD s.pc Instr.halt = .store ptr a := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hHead 0 (Nat.zero_lt_succ 1)
    have hp₁ : P.getD (s.pc + 1) Instr.halt = .add ptr ptr one := by
      simpa only [List.getD_cons_succ, List.getD_cons_zero] using hHead 1 (Nat.lt_succ_self 1)
    have hPtrValue : (s.memory ptr).toInt = start := by
      have hPow : 0 ≤ (2 : ℤ) ^ (w - 1) := by positivity
      rw [hStart, int_word hw (by omega) (by simp only [List.length_cons] at hFit; exact_mod_cast (show start < 2 ^ (w - 1) by omega))]
    let written : ℤ → BitVec w := fun j => if j = start then s.memory a else s.memory j
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, written⟩
    let next : ExecutionPoint w := ⟨s.pc + 2, s.coin, fun j =>
      if j = ptr then BitVec.ofInt w ((start + 1 : ℕ) : ℤ) else written j⟩
    have hMid : RunsThrough P ω 1 s mid := throughMachineStep (by simp only [machineStep, hp₀, hPtrValue, mid, written])
    have hPlus : mid.memory ptr + mid.memory one = BitVec.ofInt w ((start + 1 : ℕ) : ℤ) := by
      simp only [mid, written, if_neg (show ptr ≠ (start : ℤ) by omega), if_neg (show one ≠ (start : ℤ) by omega),
        hStart, hUnit, ← BitVec.ofInt_add, Nat.cast_add, Nat.cast_one]
    have hNext : RunsThrough P ω 1 mid next := throughMachineStep (by
      have hI : P.getD mid.pc Instr.halt = .add ptr ptr one := hp₁
      simp only [machineStep, hI, hPlus, mid, next])
    have hTail' : CodeAt P next.pc (writeIndirectWordsCode ptr one tail) := hTail
    have hSource' (j : ℤ) (hj : j ∈ tail) := hSource j (List.mem_cons_of_mem _ hj)
    have hUnit' : next.memory one = BitVec.ofInt w 1 := by
      simp only [next, written, if_neg hPtrOne.symm, if_neg (show one ≠ (start : ℤ) by omega), hUnit]
    obtain ⟨t, hRun, hPc, hCoin, hVal, hKeep⟩ := ih next hSource' (start + 1)
      (by simp only [List.length_cons] at hFit; omega) (by simp [next]) hUnit' hTail'
    refine ⟨t, ?_, ?_, hCoin, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm] using (hMid.trans hNext).trans hRun
    · simp only [hPc, next, List.length_cons, Nat.mul_succ]
      omega
    · rw [hVal]
      congr 2
      simp only [List.length_cons]
      omega
    · intro j hj
      rw [hKeep j hj]
      by_cases hAfter : (↑(start + 1) : ℤ) ≤ j ∧ j < (↑(start + 1) : ℤ) + tail.length
      · have hWhole : (start : ℤ) ≤ j ∧ j < (start : ℤ) + (a :: tail).length := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *
          omega
        have hTailIndex : (j - (↑(start + 1) : ℤ)).toNat < tail.length := by omega
        have hTailSource := hSource' (tail.getD (j - (↑(start + 1) : ℤ)).toNat 0)
          (by rw [List.getD_eq_getElem _ _ hTailIndex]; exact List.getElem_mem hTailIndex)
        have hTailNeg : tail.getD (j - (↑(start + 1) : ℤ)).toNat 0 ≠ (start : ℤ) := by
          have h := hTailSource.1
          omega
        have hShift : (j - (start : ℤ)).toNat = (j - (↑(start + 1) : ℤ)).toNat + 1 := by omega
        rw [if_pos hAfter, if_pos hWhole, hShift, List.getD_cons_succ]
        simp only [next, if_neg hTailSource.2, written, if_neg hTailNeg]
      · rw [if_neg hAfter]
        by_cases hFirst : j = (start : ℤ)
        · subst j
          have hWhole : (start : ℤ) ≤ (start : ℤ) ∧ (start : ℤ) < (start : ℤ) + (a :: tail).length := by simp
          simp only [if_pos hWhole, next, if_neg (show (start : ℤ) ≠ ptr by omega), written, if_true, sub_self,
            Int.toNat_zero, List.getD_cons_zero]
        · have hOut : ¬ ((start : ℤ) ≤ j ∧ j < (start : ℤ) + (a :: tail).length) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *
            omega
          simp only [if_neg hOut, next, if_neg hj, written, if_neg hFirst]

private def readIndirectWordsCode (ptr one : ℤ) (destinations : List ℤ) : List Instr :=
  destinations.flatMap fun j => [.load j ptr, .add ptr ptr one]

private theorem throughReadIndirectWords {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (ptr one : ℤ) (hPtr : ptr < 0) (hPtrOne : ptr ≠ one)
    (destinations : List ℤ) (hDest : ∀ j ∈ destinations, j < 0 ∧ j ≠ ptr ∧ j ≠ one)
    (hDistinct : destinations.Nodup) (start : ℕ)
    (hFit : start + destinations.length ≤ 2 ^ (w - 1))
    (hStart : s.memory ptr = BitVec.ofInt w (start : ℤ)) (hUnit : s.memory one = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (readIndirectWordsCode ptr one destinations)) :
    ∃ t, RunsThrough P ω (2 * destinations.length) s t ∧ t.pc = s.pc + 2 * destinations.length ∧
      t.coin = s.coin ∧ t.memory ptr = BitVec.ofInt w ((start + destinations.length : ℕ) : ℤ) ∧
      (∀ i < destinations.length, t.memory (destinations.getD i 0) = s.memory ((start : ℤ) + i)) ∧
      (∀ j : ℤ, j ≠ ptr → j ∉ destinations → t.memory j = s.memory j) := by
  have hPow : 0 ≤ (2 : ℤ) ^ (w - 1) := by positivity
  induction destinations generalizing start s with
  | nil =>
    refine ⟨s, by simp [RunsThrough], by simp, rfl, by simpa using hStart, ?_, fun _ _ _ => rfl⟩
    simp
  | cons a tail ih =>
    obtain ⟨hA, hTailDistinct⟩ := List.nodup_cons.1 hDistinct
    obtain ⟨ha, haP, haO⟩ := hDest a List.mem_cons_self
    obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc
      ([.load a ptr, .add ptr ptr one] ++ readIndirectWordsCode ptr one tail) from hCode).split
    have hp₀ : P.getD s.pc Instr.halt = .load a ptr := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hHead 0 (Nat.zero_lt_succ 1)
    have hp₁ : P.getD (s.pc + 1) Instr.halt = .add ptr ptr one := by
      simpa only [List.getD_cons_succ, List.getD_cons_zero] using hHead 1 (Nat.lt_succ_self 1)
    have hPValue : (s.memory ptr).toInt = start := by
      rw [hStart, int_word hw (by omega) (by simp only [List.length_cons] at hFit; exact_mod_cast (show start < 2 ^ (w - 1) by omega))]
    let read : ℤ → BitVec w := fun j => if j = a then s.memory (start : ℤ) else s.memory j
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, read⟩
    let next : ExecutionPoint w := ⟨s.pc + 2, s.coin, fun j =>
      if j = ptr then BitVec.ofInt w ((start + 1 : ℕ) : ℤ) else read j⟩
    have hMid : RunsThrough P ω 1 s mid := throughMachineStep (by simp only [machineStep, hp₀, hPValue, mid, read])
    have hPlus : mid.memory ptr + mid.memory one = BitVec.ofInt w ((start + 1 : ℕ) : ℤ) := by
      simp only [mid, read, if_neg haP.symm, if_neg haO.symm, hStart, hUnit,
        ← BitVec.ofInt_add, Nat.cast_add, Nat.cast_one]
    have hNext : RunsThrough P ω 1 mid next := throughMachineStep (by
      have hI : P.getD mid.pc Instr.halt = .add ptr ptr one := hp₁
      simp only [machineStep, hI, hPlus, mid, next])
    have hTail' : CodeAt P next.pc (readIndirectWordsCode ptr one tail) := hTail
    have hDest' (j : ℤ) (hj : j ∈ tail) := hDest j (List.mem_cons_of_mem _ hj)
    have hUnit' : next.memory one = BitVec.ofInt w 1 := by
      simp only [next, read, if_neg hPtrOne.symm, if_neg haO.symm, hUnit]
    obtain ⟨t, hRun, hPc, hCoin, hVal, hRead, hKeep⟩ := ih next hDest' hTailDistinct (start + 1)
      (by simp only [List.length_cons] at hFit; omega) (by simp [next]) hUnit' hTail'
    refine ⟨t, ?_, ?_, hCoin, ?_, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm] using (hMid.trans hNext).trans hRun
    · simp only [hPc, next, List.length_cons, Nat.mul_succ]
      omega
    · rw [hVal]
      congr 2
      simp only [List.length_cons]
      omega
    · intro i hi
      cases i with
      | zero =>
        rw [List.getD_cons_zero, hKeep a haP hA]
        simp only [next, if_neg haP, read, if_true, Nat.cast_zero, add_zero]
      | succ i =>
        have hi' : i < tail.length := by simp only [List.length_cons] at hi; omega
        rw [List.getD_cons_succ, hRead i hi']
        simp only [next, read, if_neg (show (↑(start + 1) : ℤ) + i ≠ ptr by omega),
          if_neg (show (↑(start + 1) : ℤ) + i ≠ a by omega)]
        congr 1
        omega
    · intro j hj hn
      have ha' : j ≠ a := fun h => hn (List.mem_cons.2 (Or.inl h))
      have ht' : j ∉ tail := fun h => hn (List.mem_cons_of_mem _ h)
      rw [hKeep j hj ht']
      simp only [next, read, if_neg hj, if_neg ha']

private theorem ordinalOfBoxDigits {B k : ℕ} (hB : 1 < B) (digits : Fin k → Fin B) :
    ∃ ordinal < B ^ k, ∀ i : Fin k, ordinal / B ^ i.val % B = (digits i).val := by
  let words := List.ofFn (fun i : Fin k => (digits i).val)
  have hwords : ∀ a ∈ words, a < B := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact (digits i).isLt
  refine ⟨Nat.ofDigits B words, ?_, ?_⟩
  · simpa only [words, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hB hwords
  · intro i
    have hi : i.val < words.length := by simpa only [words, List.length_ofFn] using i.isLt
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (by omega) words hwords, Nat.ofDigits_mod_eq_head!,
      List.drop_eq_getElem_cons hi]
    have hv : words[i.val] = (digits i).val := by simp [words]
    rw [List.head!_cons, hv, Nat.mod_eq_of_lt (digits i).isLt]

private def digitsOfOrdinal {B k : ℕ} (hB : 0 < B) (o : Fin (B ^ k)) (i : Fin k) : Fin B :=
  ⟨o.val / B ^ i.val % B, Nat.mod_lt _ hB⟩

private theorem digitsOfOrdinal_bijective {B k : ℕ} (hB : 1 < B) :
    Function.Bijective (digitsOfOrdinal (k := k) (by omega : 0 < B)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro digits
    obtain ⟨o, ho, hx⟩ := ordinalOfBoxDigits hB digits
    refine ⟨⟨o, ho⟩, funext (fun i => Fin.ext (hx i))⟩
  · simp

private theorem successiveOrdinalQuotients {B o : ℕ} (i : ℕ) :
    o / B ^ i / B = o / B ^ (i + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem boxOrdinalCount (D ℓ m : ℕ) :
    (D * (ℓ + 1) + 1) ^ m ≤ (D + 1) ^ m * (ℓ + 1) ^ m := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul, Nat.one_mul]
  omega

private def readBaseDigitCode (ordinal base digit : ℤ) : List Instr :=
  [.umod digit ordinal base, .udiv ordinal ordinal base]

private theorem readBaseDigit {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (ordinal base digit : ℤ) (hd₁ : digit ≠ ordinal) (hd₂ : digit ≠ base)
    (hcode : CodeAt P s.pc (readBaseDigitCode ordinal base digit)) :
    let next : ℤ → BitVec w := fun a =>
      if a = ordinal then s.memory ordinal / s.memory base
      else if a = digit then s.memory ordinal % s.memory base else s.memory a
    RunsThrough P ω 2 s ⟨s.pc + 2, s.coin, next⟩ := by
  have hp₀ : P.getD s.pc Instr.halt = .umod digit ordinal base := by
    simpa only [Nat.add_zero, readBaseDigitCode, List.getD_cons_zero] using hcode 0 (Nat.zero_lt_succ 1)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .udiv ordinal ordinal base := by
    simpa only [readBaseDigitCode, List.getD_cons_succ, List.getD_cons_zero] using hcode 1 (Nat.lt_succ_self 1)
  let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin,
    fun a => if a = digit then s.memory ordinal % s.memory base else s.memory a⟩
  have hmid : RunsThrough P ω 1 s mid := throughMachineStep (by simp only [machineStep, hp₀, mid])
  have hEnd : RunsThrough P ω 1 mid ⟨s.pc + 2, s.coin,
      fun a => if a = ordinal then s.memory ordinal / s.memory base else mid.memory a⟩ := by
    apply throughMachineStep
    simp only [machineStep, show P.getD mid.pc Instr.halt = .udiv ordinal ordinal base from hp₁,
      show mid.memory ordinal = s.memory ordinal by simp [mid, Ne.symm hd₁],
      show mid.memory base = s.memory base by simp [mid, Ne.symm hd₂]]
    rfl
  exact hmid.trans hEnd

private theorem executeCountedBranchLoop {w : ℕ} (P : List Instr) (ω : Coins)
    (entry exit count : ℕ) (test : ℤ) (states : ℕ → ExecutionPoint w) (bodySteps : ℕ → ℕ)
    (hcode : P.getD entry Instr.halt = .bltz test exit)
    (hpc : ∀ i ≤ count, (states i).pc = entry)
    (hguard : ∀ i < count, 0 ≤ ((states i).memory test).toInt)
    (hbody : ∀ i < count, RunsThrough P ω (bodySteps i) ⟨entry + 1, (states i).coin, (states i).memory⟩ (states (i + 1)))
    (hstop : ((states count).memory test).toInt < 0) :
    RunsThrough P ω ((∑ i ∈ Finset.range count, (1 + bodySteps i)) + 1) (states 0)
      ⟨exit, (states count).coin, (states count).memory⟩ := by
  have hloop (n : ℕ) (hn : n ≤ count) :
      RunsThrough P ω (∑ i ∈ Finset.range n, (1 + bodySteps i)) (states 0) (states n) := by
    induction n with
    | zero => simp [RunsThrough]
    | succ n ih =>
      have htest : ¬ ((states n).memory test).toInt < 0 := not_lt_of_ge (hguard n hn)
      have htestStep : RunsThrough P ω 1 (states n) ⟨entry + 1, (states n).coin, (states n).memory⟩ := by
        apply throughMachineStep
        simp only [machineStep, hpc n (by omega), hcode, if_neg htest]
      rw [Finset.sum_range_succ]
      exact (ih (by omega)).trans (htestStep.trans (hbody n hn))
  have hstopStep : RunsThrough P ω 1 (states count) ⟨exit, (states count).coin, (states count).memory⟩ :=
    throughUnconditionalJump P ω (states count) test exit (by rwa [hpc count le_rfl]) hstop
  exact (hloop count le_rfl).trans hstopStep

private theorem throughInvariantCountedLoop {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit : ℕ) (test : ℤ) (stepLimit : ℕ) (Inv : ℕ → ExecutionPoint w → Prop)
    (hCode : P.getD entry Instr.halt = .bltz test exit) (count : ℕ) (hFits : count ≤ 2 ^ (w - 1))
    (hEntry : ∀ n s, Inv n s → s.pc = entry)
    (hCounter : ∀ n s, Inv n s → s.memory test = BitVec.ofInt w ((n : ℤ) - 1))
    (hAdvance : ∀ n (s : ExecutionPoint w), Inv (n + 1) s →
      ∃ steps ≤ stepLimit, ∃ t, RunsThrough P ω steps ⟨entry + 1, s.coin, s.memory⟩ t ∧ Inv n t)
    (s : ExecutionPoint w) (hInv : Inv count s) :
    ∃ steps ≤ (stepLimit + 1) * count + 1, ∃ t, Inv 0 t ∧
      RunsThrough P ω steps s ⟨exit, t.coin, t.memory⟩ := by
  have hPow : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction count generalizing s with
  | zero =>
    have hNeg : (s.memory test).toInt < 0 := by
      rw [hCounter _ _ hInv, int_word hw (by push_cast; omega) (by push_cast; omega)]
      norm_num
    exact ⟨1, by simp, s, hInv, throughUnconditionalJump P ω s test exit
        (by rwa [hEntry _ _ hInv]) hNeg⟩
  | succ n ih =>
    have hBound : (n : ℤ) < 2 ^ (w - 1) := by exact_mod_cast (show n < 2 ^ (w - 1) by omega)
    have hNonNeg : ¬ (s.memory test).toInt < 0 := by
      rw [hCounter _ _ hInv, show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega,
        int_word hw (by omega) hBound]
      omega
    have hStep : RunsThrough P ω 1 s ⟨entry + 1, s.coin, s.memory⟩ := by
      apply throughMachineStep
      simp only [machineStep, hEntry _ _ hInv, hCode, if_neg hNonNeg]
    obtain ⟨steps, hn, t, hRun, ht⟩ := hAdvance n s hInv
    obtain ⟨later, hl, u, hu, hTail⟩ := ih (by omega) t ht
    refine ⟨1 + steps + later, ?_, u, hu, (hStep.trans hRun).trans hTail⟩
    rw [Nat.mul_succ]
    omega

private def decrementAndRepeatCode (counter : ℤ) (entry : ℕ) : List Instr :=
  [.sub counter counter (-15), .bltz (-16) entry]

private theorem throughDecrementAndRepeat {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (counter : ℤ) (entry : ℕ) (value : ℤ) (hCounterJump : counter ≠ -16)
    (hVal : s.memory counter = BitVec.ofInt w value) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hJump : (s.memory (-16)).toInt < 0) (hCode : CodeAt P s.pc (decrementAndRepeatCode counter entry)) :
    RunsThrough P ω 2 s
      ⟨entry, s.coin, fun j => if j = counter then BitVec.ofInt w (value - 1) else s.memory j⟩ := by
  have h₀ : P.getD s.pc Instr.halt = .sub counter counter (-15) := by
    simpa [decrementAndRepeatCode] using hCode 0 (by change 0 < 2; decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .bltz (-16) entry := by
    simpa [decrementAndRepeatCode] using hCode 1 (by change 1 < 2; decide)
  let mem : ℤ → BitVec w := fun j => if j = counter then BitVec.ofInt w (value - 1) else s.memory j
  let middle : ExecutionPoint w := ⟨s.pc + 1, s.coin, mem⟩
  have hFirst : RunsThrough P ω 1 s middle :=
    throughMachineStep (by simp only [machineStep, h₀, hVal, hOne, word_sub, middle, mem])
  have hJump' : (middle.memory (-16)).toInt < 0 := by
    simpa only [middle, mem, if_neg hCounterJump.symm] using hJump
  exact hFirst.trans (throughUnconditionalJump P ω middle (-16) entry h₁ hJump')

private theorem liftApproximationToMachineCoordinates {n k m : ℕ} (e : Fin k ↪ Fin m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (U B : Set (Fin k → ℝ))
    (δ : Fin k → ℝ) (largeErr : Fin m → ℝ)
    (hErr : ∀ i : Fin k, δ i ≤ largeErr (e i)) (hnonneg : ∀ j, 0 ≤ largeErr j)
    (hU : ApproxAdd (workProfiles k p) U B δ) :
    ApproxAdd (workProfiles m p) (insertZeroCoordinates e '' U)
      {x | (∀ j ∉ Set.range e, x j = 0) ∧ (fun i => x (e i)) ∈ B} largeErr := by
  classical
  obtain ⟨_, _, hUn, hUnonneg, hForward, hReverse⟩ := hU
  let lift := insertZeroCoordinates e
  have hL (y z : Fin k → ℝ) (hlo : y - δ ≤ z) (hhi : z ≤ y + δ) :
      lift y - largeErr ≤ lift z ∧ lift z ≤ lift y + largeErr := by
    constructor
    · intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        change insertZeroCoordinates e y (e i) - largeErr (e i) ≤ insertZeroCoordinates e z (e i)
        rw [insertZeroCoordinates_apply, insertZeroCoordinates_apply]
        exact (sub_le_sub_left (hErr i) (y i)).trans (hlo i)
      · change insertZeroCoordinates e y j - largeErr j ≤ insertZeroCoordinates e z j
        simp only [insertZeroCoordinates, dif_neg hj, zero_sub, neg_nonpos]
        exact hnonneg j
    · intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        change insertZeroCoordinates e z (e i) ≤ insertZeroCoordinates e y (e i) + largeErr (e i)
        rw [insertZeroCoordinates_apply, insertZeroCoordinates_apply]
        exact (hhi i).trans (add_le_add_right (hErr i) (y i))
      · change insertZeroCoordinates e z j ≤ insertZeroCoordinates e y j + largeErr j
        simp only [insertZeroCoordinates, dif_neg hj, zero_add]
        exact hnonneg j
  refine ⟨Set.finite_range _, ?_, hUn.image lift, ?_, ?_, ?_⟩
  · rintro _ ⟨σ, rfl⟩ i
    exact Finset.sum_nonneg (fun j _ => (hp j).le)
  · rintro x ⟨y, hy, rfl⟩ j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [insertZeroCoordinates_apply]
      exact hUnonneg hy i
    · simp only [insertZeroCoordinates, dif_neg hj, le_rfl]
  · intro x hx
    have hpre : x ∈ lift '' workProfiles k p := by
      change x ∈ insertZeroCoordinates e '' workProfiles k p
      rw [workProfilesOnCoordinates e p hp]
      exact ⟨hx.1, hx.2.1⟩
    obtain ⟨y, hy, rfl⟩ := hpre
    have hyB : y ∈ B := by
      have heq : (fun i => lift y (e i)) = y := funext (insertZeroCoordinates_apply e y)
      exact heq ▸ hx.2.2
    obtain ⟨z, hz, hlo, hhi⟩ := hForward y ⟨hy, hyB⟩
    exact ⟨lift z, ⟨z, hz, rfl⟩, hL y z hlo hhi⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, ⟨σ, rfl⟩, hlo, hhi⟩ := hReverse y hy
    have hz : lift (workProfile p σ) ∈ workProfiles m p :=
      ⟨e ∘ σ, (insertZeroCoordinates_eq_workProfile e p σ).symm⟩
    exact ⟨lift (workProfile p σ), hz, hL y _ hlo hhi⟩

private theorem enumeratedProfileBoxCoverage (r : ℚ) (hr : 1 < r) (a : ℕ) (ha : 0 < a) :
    ∃ D : ℕ, 0 < D ∧ ∀ {m ℓ : ℕ} (J : List ℕ), JobsInRange ℓ J →
      ∀ (t : Fin m → ℚ), (∀ i, t i ≤ a * 4 ^ ℓ) →
      ∀ (x : Fin m → ℝ), x ∈ workProfiles m (jobsOf J) ∩ Set.Icc 0 (fun i => (t i : ℝ)) →
      ∃ k ≤ m, ∃ (e : Fin k ↪ Fin m) (ordinal : ℕ), ordinal < (D * (ℓ + 1) + 1) ^ k ∧
        let b (i : Fin k) := ordinal / (D * (ℓ + 1) + 1) ^ i.val % (D * (ℓ + 1) + 1)
        let κ (i : Fin k) := r ^ b i
        Monotone κ ∧ (∀ i, 1 ≤ κ i ∧ κ i ≤ a * 2 ^ ℓ) ∧
        (∀ i, (κ i : ℝ) / epsOf ℓ ≤ x (e i) ∧ x (e i) < (r : ℝ) * (κ i : ℝ) / epsOf ℓ) ∧
        (∀ j ∉ Set.range e, x j = 0) ∧
        (∑ i, (κ i : ℝ) / epsOf ℓ) ≤ (J.sum : ℝ) := by
  classical
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨D₀, hchoose⟩ := chooseSortedGeometricSlice hr' a ha
  let D := D₀ + 1
  refine ⟨D, by omega, ?_⟩
  intro m ℓ J hJobs t ht x hx
  have hmin (i : Fin m) (hi : 0 < x i) : 1 / epsOf ℓ ≤ x i := by
    by_contra h
    obtain ⟨σ, hσ⟩ := hx.1
    have hsmall : workProfile (jobsOf J) σ i < 1 / epsOf ℓ := by rw [hσ]; exact lt_of_not_ge h
    have hzero := integralWorkBelowMinimum J hJobs σ i hsmall
    rw [hσ] at hzero
    rw [hzero] at hi
    exact (lt_irrefl 0) hi
  have ht' : ∀ i, (t i : ℝ) ≤ a * 4 ^ ℓ := by intro i; exact_mod_cast ht i
  obtain ⟨k, hk, e, b, hb, hbound, hs, hzero⟩ := hchoose ℓ m x (fun i => (t i : ℝ))
    (fun i => hx.2.1 i) (fun i => hx.2.2 i) ht' hmin
  let radix := D * (ℓ + 1) + 1
  have hRadix : 1 < radix := by
    have hp : 0 < D * (ℓ + 1) := Nat.mul_pos (by dsimp [D]; omega) (by omega)
    dsimp [radix]
    omega
  have hscale : D₀ * (ℓ + 1) ≤ D * (ℓ + 1) := Nat.mul_le_mul_right _ (by dsimp [D]; omega)
  let digits (i : Fin k) : Fin radix := ⟨b i, by have h := (hbound i).trans hscale; dsimp [radix]; omega⟩
  obtain ⟨ordinal, hord, hOrdinal⟩ := ordinalOfBoxDigits hRadix digits
  refine ⟨k, hk, e, ordinal, hord, ?_⟩
  have hdecoded (i : Fin k) : ordinal / radix ^ i.val % radix = b i := hOrdinal i
  have hdecoded' (i : Fin k) : ordinal / (D * (ℓ + 1) + 1) ^ i.val % (D * (ℓ + 1) + 1) = b i := hOrdinal i
  have hκReal (i : Fin k) : ((r ^ b i : ℚ) : ℝ) = (r : ℝ) ^ b i := Rat.cast_pow _ _
  change Monotone (fun i : Fin k => r ^ (ordinal / radix ^ i.val % radix)) ∧ _
  simp_rw [hdecoded, hdecoded']
  have hLower (i : Fin k) : ((r ^ b i : ℚ) : ℝ) / epsOf ℓ ≤ x (e i) := by
    rw [hκReal]
    exact (hs i).1
  have hp (j : Fin J.length) : 0 < jobsOf J j := by
    have hmem : J.get j ∈ J := List.getElem_mem j.isLt
    change (0 : ℝ) < (J.get j : ℝ)
    have hpow : 0 < (2 : ℕ) ^ ℓ := by positivity
    exact_mod_cast hpow.trans_le (hJobs (J.get j) hmem).1
  refine ⟨fun i j h => pow_le_pow_right₀ hr.le (hb h), ?_, ?_, hzero, ?_⟩
  · intro i
    have hrealA : (r : ℝ) ^ b i ≤ (a : ℝ) * 2 ^ ℓ := by simpa [epsOf] using (hs i).2.2.2
    exact ⟨one_le_pow₀ hr.le, by exact_mod_cast hrealA⟩
  · intro i
    refine ⟨hLower i, ?_⟩
    rw [hκReal, ← pow_succ']
    exact (hs i).2.1
  · have hx' : x ∈ insertZeroCoordinates e '' workProfiles k (jobsOf J) := by
      rw [workProfilesOnCoordinates e (jobsOf J) hp]
      exact ⟨hx.1, hzero⟩
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := hx'
    calc
      _ ≤ ∑ i, x (e i) := Finset.sum_le_sum (fun i _ => hLower i)
      _ = ∑ i, workProfile (jobsOf J) σ i := by simp_rw [← hσ, insertZeroCoordinates_apply]
      _ = (J.sum : ℝ) := (workProfileTotal (jobsOf J) σ).trans (sumJobsOf J)

private def consecutiveRatio (d : ℕ) (hd : 0 < d) : ℚ :=
  ⟨Int.ofNat (1 + d), d, hd.ne', by change Nat.Coprime (1 + d) d; simp [Nat.coprime_add_self_left]⟩

private theorem consecutiveRatioReal (d : ℕ) (hd : 0 < d) :
    (consecutiveRatio d hd : ℝ) = (1 + (d : ℝ)) / d := by
  simp [consecutiveRatio, Rat.cast_def]

private theorem consecutiveRatioWordPowers (d : ℕ) (hd : 0 < d) (k : ℕ) :
    ratWords ((consecutiveRatio d hd) ^ k) = [((1 + d : ℕ) ^ k : ℤ), (d ^ k : ℤ)] := by
  simp [ratWords, consecutiveRatio]

private def dyadicBudgetRational (ℓ : ℕ) : ℚ :=
  ⟨1, 2 ^ ℓ, by positivity, by simp⟩

private theorem dyadicBudgetRationalReal (ℓ : ℕ) : (dyadicBudgetRational ℓ : ℝ) = epsOf ℓ := by
  simp [dyadicBudgetRational, Rat.cast_def, epsOf, one_div]

private theorem dyadicBudgetRationalWords (ℓ : ℕ) : ratWords (dyadicBudgetRational ℓ) = [1, (2 ^ ℓ : ℤ)] := by
  simp [dyadicBudgetRational, ratWords]

private theorem compareUnsignedRationals (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (a : ℝ) / b ≤ (c : ℝ) / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  norm_cast

private theorem addUnsignedRationals (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    ((a * d + c * b : ℕ) : ℝ) / ((b * d : ℕ) : ℝ) = (a : ℝ) / b + (c : ℝ) / d := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

private theorem clippedSubtractUnsignedRationals (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    ((a * d - c * b : ℕ) : ℝ) / ((b * d : ℕ) : ℝ) = max 0 ((a : ℝ) / b - (c : ℝ) / d) := by
  by_cases h : c * b ≤ a * d
  · have hcmp := (compareUnsignedRationals c d a b hd hb).2 h
    rw [max_eq_right (sub_nonneg.2 hcmp), Nat.cast_sub h]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  · have hcb := le_of_lt (lt_of_not_ge h)
    have hcmp := (compareUnsignedRationals a b c d hb hd).2 hcb
    rw [max_eq_left (sub_nonpos.2 hcmp), Nat.sub_eq_zero_of_le hcb]
    simp

private def rationalWordCoreCode (subtract : Bool) : List Instr :=
  [.mul (-24) (-20) (-23), .mul (-25) (-22) (-21),
    if subtract then .sub (-26) (-24) (-25) else .add (-26) (-24) (-25), .mul (-27) (-21) (-23)]

private theorem throughRationalWordCore {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (subtract : Bool) (a b c d : ℕ) (hcode : CodeAt P s.pc (rationalWordCoreCode subtract))
    (ha : s.memory (-20) = BitVec.ofNat w a) (hb : s.memory (-21) = BitVec.ofNat w b)
    (hc : s.memory (-22) = BitVec.ofNat w c) (hd : s.memory (-23) = BitVec.ofNat w d) :
    ∃ t, RunsThrough P ω 4 s t ∧ t.pc = s.pc + 4 ∧ t.coin = s.coin ∧
      t.memory (-26) = (if subtract then BitVec.ofInt w (((a * d : ℕ) : ℤ) - (c * b : ℕ))
        else BitVec.ofNat w (a * d + c * b)) ∧ t.memory (-27) = BitVec.ofNat w (b * d) ∧
      ∀ j : ℤ, j ≠ -24 → j ≠ -25 → j ≠ -26 → j ≠ -27 → t.memory j = s.memory j := by
  let r₁ := BitVec.ofNat w (a * d)
  let r₂ := BitVec.ofNat w (c * b)
  let outNum := if subtract then BitVec.ofInt w (((a * d : ℕ) : ℤ) - (c * b : ℕ))
    else BitVec.ofNat w (a * d + c * b)
  let outDen := BitVec.ofNat w (b * d)
  let out : ℤ → BitVec w := fun j =>
    if j = -27 then outDen else if j = -26 then outNum else if j = -25 then r₂
    else if j = -24 then r₁ else s.memory j
  have h₀ : P.getD s.pc Instr.halt = .mul (-24) (-20) (-23) := by
    simpa [rationalWordCoreCode] using hcode 0 (by change 0 < 4; decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .mul (-25) (-22) (-21) := by
    simpa [rationalWordCoreCode] using hcode 1 (by change 1 < 4; decide)
  have h₂ : P.getD (s.pc + 2) Instr.halt =
      (if subtract then .sub (-26) (-24) (-25) else .add (-26) (-24) (-25)) := by
    simpa [rationalWordCoreCode] using hcode 2 (by change 2 < 4; decide)
  have h₃ : P.getD (s.pc + 3) Instr.halt = .mul (-27) (-21) (-23) := by
    simpa [rationalWordCoreCode] using hcode 3 (by change 3 < 4; decide)
  have hR₁ : s.memory (-20) * s.memory (-23) = r₁ := by rw [ha, hd, BitVec.ofNat_mul_ofNat]
  have hR₂ : s.memory (-22) * s.memory (-21) = r₂ := by rw [hc, hb, BitVec.ofNat_mul_ofNat]
  have hAdd : (if subtract then r₁ - r₂ else r₁ + r₂) = outNum := by
    cases subtract
    · exact BitVec.ofNat_add_ofNat _ _
    · change BitVec.ofInt w (a * d : ℕ) - BitVec.ofInt w (c * b : ℕ) =
        BitVec.ofInt w (((a * d : ℕ) : ℤ) - (c * b : ℕ))
      exact word_sub _ _
  have hDen : s.memory (-21) * s.memory (-23) = outDen := by rw [hb, hd, BitVec.ofNat_mul_ofNat]
  refine ⟨⟨s.pc + 4, s.coin, out⟩, ?_, rfl, rfl, by simp [out, outNum], by simp [out, outDen], ?_⟩
  · intro fuel
    rw [show 4 + fuel = (((fuel + 1) + 1) + 1) + 1 by omega]
    cases subtract <;> simp only [Bool.false_eq_true, if_false, if_true] at h₂ hAdd <;>
      conv_lhs =>
        rw [exec]
        simp only [h₀, hR₁]
        rw [exec]
        simp (config := { decide := true }) only [h₁, if_false, hR₂]
        rw [exec]
        simp (config := { decide := true }) only [h₂, if_true, if_false, hAdd]
        rw [exec]
        simp (config := { decide := true }) only [h₃, if_false, hDen]
  · intro j h24 h25 h26 h27
    simp only [out, if_neg h24, if_neg h25, if_neg h26, if_neg h27]

private abbrev addRationalWordsCode : List Instr := rationalWordCoreCode false

private theorem throughAddRationalWords {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (a b c d : ℕ) (hcode : CodeAt P s.pc addRationalWordsCode)
    (ha : s.memory (-20) = BitVec.ofNat w a) (hb : s.memory (-21) = BitVec.ofNat w b)
    (hc : s.memory (-22) = BitVec.ofNat w c) (hd : s.memory (-23) = BitVec.ofNat w d) :
    ∃ t, RunsThrough P ω 4 s t ∧ t.pc = s.pc + 4 ∧ t.coin = s.coin ∧
      t.memory (-26) = BitVec.ofNat w (a * d + c * b) ∧ t.memory (-27) = BitVec.ofNat w (b * d) ∧
      ∀ j : ℤ, j ≠ -24 → j ≠ -25 → j ≠ -26 → j ≠ -27 → t.memory j = s.memory j :=
  throughRationalWordCore P ω s false a b c d hcode ha hb hc hd

private theorem rationalComparisonAtWord {w a b c d : ℕ} (hw : 0 < w)
    (hLeft : a * d < 2 ^ (w - 1)) (hRight : c * b < 2 ^ (w - 1)) :
    (BitVec.ofInt w (((a * d : ℕ) : ℤ) - (c * b : ℕ))).toInt < 0 ↔ a * d < c * b := by
  have hL : (((a * d : ℕ) : ℤ)) < 2 ^ (w - 1) := by exact_mod_cast hLeft
  have hR : (((c * b : ℕ) : ℤ)) < 2 ^ (w - 1) := by exact_mod_cast hRight
  rw [int_word hw (by omega) (by omega)]
  omega

private def clipRationalNumeratorCode (entry exit : ℕ) : List Instr :=
  [.bltz (-26) (entry + 2), .bltz (-16) exit, .sub (-26) (-26) (-26), .bltz (-16) exit]

private theorem throughClipRationalNumerator {w a b c d : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (exit : ℕ)
    (hCode : CodeAt P s.pc (clipRationalNumeratorCode s.pc exit))
    (hL : a * d < 2 ^ (w - 1)) (hR : c * b < 2 ^ (w - 1))
    (hNum : s.memory (-26) = BitVec.ofInt w (((a * d : ℕ) : ℤ) - (c * b : ℕ)))
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 3, ∃ out, RunsThrough P ω steps s ⟨exit, s.coin, out⟩ ∧
      out (-26) = BitVec.ofNat w (a * d - c * b) ∧ ∀ j : ℤ, j ≠ -26 → out j = s.memory j := by
  have hp₀ : P.getD s.pc Instr.halt = .bltz (-26) (s.pc + 2) := by
    simpa [clipRationalNumeratorCode] using hCode 0 (by change 0 < 4; decide)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .bltz (-16) exit := by
    simpa [clipRationalNumeratorCode] using hCode 1 (by change 1 < 4; decide)
  have hp₂ : P.getD (s.pc + 2) Instr.halt = .sub (-26) (-26) (-26) := by
    simpa [clipRationalNumeratorCode] using hCode 2 (by change 2 < 4; decide)
  have hp₃ : P.getD (s.pc + 3) Instr.halt = .bltz (-16) exit := by
    simpa [clipRationalNumeratorCode] using hCode 3 (by change 3 < 4; decide)
  have hTest : (s.memory (-26)).toInt < 0 ↔ a * d < c * b := by
    rw [hNum]
    exact rationalComparisonAtWord hw hL hR
  by_cases hNeg : a * d < c * b
  · let mid : ExecutionPoint w := ⟨s.pc + 2, s.coin, s.memory⟩
    have h₁ : RunsThrough P ω 1 s mid := throughUnconditionalJump P ω s (-26) (s.pc + 2) hp₀ (hTest.2 hNeg)
    let out : ℤ → BitVec w := fun j => if j = -26 then s.memory (-26) - s.memory (-26) else s.memory j
    let next : ExecutionPoint w := ⟨s.pc + 3, s.coin, out⟩
    have h₂ : RunsThrough P ω 1 mid next := by
      apply throughMachineStep
      have hi : P.getD mid.pc Instr.halt = .sub (-26) (-26) (-26) := hp₂
      simp only [machineStep, hi, mid, next, out]
    have hJump' : (next.memory (-16)).toInt < 0 := by simpa [next, out] using hJump
    have h₃ : RunsThrough P ω 1 next ⟨exit, s.coin, out⟩ := throughUnconditionalJump P ω next (-16) exit hp₃ hJump'
    refine ⟨3, le_rfl, out, (h₁.trans h₂).trans h₃, ?_, ?_⟩
    · rw [Nat.sub_eq_zero_of_le hNeg.le]
      simp [out]
    · intro j hj
      simp [out, hj]
  · let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, s.memory⟩
    have h₁ : RunsThrough P ω 1 s mid := throughMachineStep (by
      simp only [machineStep, hp₀, if_neg (fun h => hNeg (hTest.1 h)), mid])
    have h₂ : RunsThrough P ω 1 mid ⟨exit, s.coin, s.memory⟩ := throughUnconditionalJump P ω mid (-16) exit hp₁ hJump
    refine ⟨2, by decide, s.memory, h₁.trans h₂, ?_, fun _ _ => rfl⟩
    rw [hNum, ← Int.ofNat_sub (Nat.le_of_not_gt hNeg), BitVec.ofInt_natCast]

private def rejectSmallRationalCode (reject : ℕ) : List Instr :=
  rationalWordCoreCode true ++ [.bltz (-26) reject]

private theorem throughRejectSmallRational {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (left right : ℕ × ℕ)
    (hLeft : left.1 * right.2 < 2 ^ (w - 1)) (hRight : right.1 * left.2 < 2 ^ (w - 1))
    (hLeftDen : 0 < left.2) (hRightDen : 0 < right.2)
    (h₀ : s.memory (-20) = BitVec.ofNat w left.1) (h₁ : s.memory (-21) = BitVec.ofNat w left.2)
    (h₂ : s.memory (-22) = BitVec.ofNat w right.1) (h₃ : s.memory (-23) = BitVec.ofNat w right.2)
    (hCode : CodeAt P s.pc (rejectSmallRationalCode reject)) :
    ∃ t, RunsThrough P ω 5 s t ∧ t.coin = s.coin ∧
      t.pc = (if (left.1 : ℝ) / (left.2 : ℝ) < (right.1 : ℝ) / (right.2 : ℝ) then reject else s.pc + 5) ∧
      ∀ j : ℤ, j ≠ -24 → j ≠ -25 → j ≠ -26 → j ≠ -27 → t.memory j = s.memory j := by
  obtain ⟨hCore, hTest⟩ := (show CodeAt P s.pc (rationalWordCoreCode true ++ [.bltz (-26) reject]) from hCode).split
  obtain ⟨mid, hRun, hPc, hCoin, hDiff, _, hKeep⟩ := throughRationalWordCore P ω s true left.1 left.2 right.1 right.2
    hCore h₀ h₁ h₂ h₃
  have hp : P.getD mid.pc Instr.halt = .bltz (-26) reject := by
    rw [hPc]
    have hLen : (rationalWordCoreCode true).length = 4 := rfl
    simpa only [hLen, Nat.add_zero, List.getD_cons_zero] using hTest 0 Nat.zero_lt_one
  have hSign : (mid.memory (-26)).toInt < 0 ↔ left.1 * right.2 < right.1 * left.2 := by
    simp only [hDiff, if_true, rationalComparisonAtWord hw hLeft hRight]
  have hCompare : left.1 * right.2 < right.1 * left.2 ↔
      (left.1 : ℝ) / (left.2 : ℝ) < (right.1 : ℝ) / (right.2 : ℝ) := by
    rw [← not_le, ← not_le, compareUnsignedRationals _ _ _ _ hRightDen hLeftDen]
  let t : ExecutionPoint w := ⟨if (mid.memory (-26)).toInt < 0 then reject else mid.pc + 1, mid.coin, mid.memory⟩
  have hTestRun : RunsThrough P ω 1 mid t := throughMachineStep (by simp only [machineStep, hp, t])
  refine ⟨t, hRun.trans hTestRun, hCoin, ?_, hKeep⟩
  simp only [t, hPc, hSign.trans hCompare]

private def normalizeRationalWordsCode (entry exit : ℕ) : List Instr :=
  [.sub (-24) (-21) (-15), .bltz (-24) (entry + 3), .bltz (-16) exit,
    .sub (-20) (-20) (-20), .one (-21), .bltz (-16) exit]

private theorem throughNormalizeRationalWords {w : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (exit a b : ℕ)
    (hCode : CodeAt P s.pc (normalizeRationalWordsCode s.pc exit))
    (hBound : b ≤ 2 ^ (w - 1)) (ha : s.memory (-20) = BitVec.ofNat w a)
    (hb : s.memory (-21) = BitVec.ofNat w b) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 5, ∃ out, RunsThrough P ω steps s ⟨exit, s.coin, out⟩ ∧
      out (-20) = BitVec.ofNat w (if b = 0 then 0 else a) ∧
      out (-21) = BitVec.ofNat w (max b 1) ∧
      ∀ j : ℤ, j ≠ -20 → j ≠ -21 → j ≠ -24 → out j = s.memory j := by
  have h₀ : P.getD s.pc Instr.halt = .sub (-24) (-21) (-15) := by
    simpa [normalizeRationalWordsCode] using hCode 0 (by change 0 < 6; decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .bltz (-24) (s.pc + 3) := by
    simpa [normalizeRationalWordsCode] using hCode 1 (by change 1 < 6; decide)
  have h₂ : P.getD (s.pc + 2) Instr.halt = .bltz (-16) exit := by
    simpa [normalizeRationalWordsCode] using hCode 2 (by change 2 < 6; decide)
  have h₃ : P.getD (s.pc + 3) Instr.halt = .sub (-20) (-20) (-20) := by
    simpa [normalizeRationalWordsCode] using hCode 3 (by change 3 < 6; decide)
  have h₄ : P.getD (s.pc + 4) Instr.halt = .one (-21) := by
    simpa [normalizeRationalWordsCode] using hCode 4 (by change 4 < 6; decide)
  have h₅ : P.getD (s.pc + 5) Instr.halt = .bltz (-16) exit := by
    simpa [normalizeRationalWordsCode] using hCode 5 (by change 5 < 6; decide)
  let compare : ℤ → BitVec w := fun j => if j = -24 then BitVec.ofInt w ((b : ℤ) - 1) else s.memory j
  let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, compare⟩
  have hCompare : RunsThrough P ω 1 s mid := by
    apply throughMachineStep
    simp only [machineStep, h₀, ← BitVec.ofInt_natCast w b, hb, hOne, word_sub, mid, compare]
  have hTest : (mid.memory (-24)).toInt < 0 ↔ b = 0 := by
    have hLimit : (b : ℤ) ≤ 2 ^ (w - 1) := by exact_mod_cast hBound
    have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
    simp only [mid, compare, if_true, int_word hw (z := (b : ℤ) - 1) (by omega) (by omega)]
    omega
  by_cases hZero : b = 0
  · let zeroed : ℤ → BitVec w := fun j =>
      if j = -21 then BitVec.ofNat w 1 else if j = -20 then BitVec.ofNat w 0 else compare j
    have hBranch : RunsThrough P ω 1 mid ⟨s.pc + 3, s.coin, compare⟩ :=
      throughUnconditionalJump P ω mid (-24) (s.pc + 3) h₁ (hTest.2 hZero)
    have hClean : RunsThrough P ω 3 ⟨s.pc + 3, s.coin, compare⟩ ⟨exit, s.coin, zeroed⟩ := by
      intro fuel
      rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
      conv_lhs =>
        rw [exec]
        simp only [h₃, BitVec.sub_self]
        rw [exec]
        simp only [show s.pc + 3 + 1 = s.pc + 4 by omega, h₄]
        rw [exec]
        simp (config := { decide := true }) only [show s.pc + 4 + 1 = s.pc + 5 by omega, h₅, if_false, compare,
          hJump, if_true]
      rfl
    exact ⟨5, le_rfl, zeroed, (hCompare.trans hBranch).trans hClean, by simp [zeroed, hZero],
      by simp [zeroed, hZero], fun j h20 h21 h24 => by simp [zeroed, compare, h20, h21, h24]⟩
  · have hStay : ¬ (mid.memory (-24)).toInt < 0 := fun h => hZero (hTest.1 h)
    have hBranch : RunsThrough P ω 1 mid ⟨s.pc + 2, s.coin, compare⟩ := by
      apply throughMachineStep
      have hpcs : P.getD mid.pc Instr.halt = .bltz (-24) (s.pc + 3) := h₁
      simp only [machineStep, hpcs, if_neg hStay, mid]
    have hJ : (compare (-16)).toInt < 0 := by simpa [compare] using hJump
    have hExit : RunsThrough P ω 1 ⟨s.pc + 2, s.coin, compare⟩ ⟨exit, s.coin, compare⟩ :=
      throughUnconditionalJump P ω ⟨s.pc + 2, s.coin, compare⟩ (-16) exit h₂ hJ
    exact ⟨3, by decide, compare, (hCompare.trans hBranch).trans hExit, by simpa [compare, hZero] using ha,
      by simpa [compare, max_eq_left (by omega : 1 ≤ b)] using hb, fun j _ _ hj => by simp [compare, hj]⟩

private theorem normalizedRationalValue (a b : ℕ) :
    (((if b = 0 then 0 else a : ℕ) : ℝ) / (max b 1 : ℕ)) = (a : ℝ) / b ∧ 0 < max b 1 := by
  by_cases h : b = 0
  · simp [h]
  · simp [h, max_eq_left (by omega : 1 ≤ b), Nat.pos_iff_ne_zero]

private def clippedRationalDifferenceCode (entry exit : ℕ) : List Instr :=
  rationalWordCoreCode true ++ clipRationalNumeratorCode (entry + 4) exit

private theorem throughClippedRationalDifference {w : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (exit a b c d : ℕ)
    (hCode : CodeAt P s.pc (clippedRationalDifferenceCode s.pc exit))
    (hLeft : a * d < 2 ^ (w - 1)) (hRight : c * b < 2 ^ (w - 1))
    (ha : s.memory (-20) = BitVec.ofNat w a) (hb : s.memory (-21) = BitVec.ofNat w b)
    (hc : s.memory (-22) = BitVec.ofNat w c) (hd : s.memory (-23) = BitVec.ofNat w d)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 7, ∃ out, RunsThrough P ω steps s ⟨exit, s.coin, out⟩ ∧
      out (-26) = BitVec.ofNat w (a * d - c * b) ∧ out (-27) = BitVec.ofNat w (b * d) ∧
      ∀ j : ℤ, j ≠ -24 → j ≠ -25 → j ≠ -26 → j ≠ -27 → out j = s.memory j := by
  obtain ⟨hFirst, hLast⟩ := (show CodeAt P s.pc
    (rationalWordCoreCode true ++ clipRationalNumeratorCode (s.pc + 4) exit) from hCode).split
  obtain ⟨mid, hMid, hPC, hCoin, hNum, hDen, hKeep⟩ :=
    throughRationalWordCore P ω s true a b c d hFirst ha hb hc hd
  have hCode' : CodeAt P mid.pc (clipRationalNumeratorCode mid.pc exit) := by
    rw [hPC]
    exact hLast
  have hJump' : (mid.memory (-16)).toInt < 0 := by
    rwa [hKeep (-16) (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨steps, hSteps, out, hOutRun, hOut, hOutKeep⟩ :=
    throughClipRationalNumerator hw P ω mid exit hCode' hLeft hRight hNum hJump'
  rw [hCoin] at hOutRun
  refine ⟨4 + steps, by omega, out, hMid.trans hOutRun, hOut, ?_, ?_⟩
  · rw [hOutKeep (-27) (by decide), hDen]
  · intro j h24 h25 h26 h27
    rw [hOutKeep j h26, hKeep j h24 h25 h26 h27]

private theorem clippedSubtractionsAgree (start : ℝ) (values : List ℝ)
    (hStart : 0 ≤ start) (hValues : ∀ x ∈ values, 0 ≤ x) :
    values.foldl (fun x y => max 0 (x - y)) start = max 0 (start - values.sum) := by
  induction values generalizing start with
  | nil => simp [max_eq_right hStart]
  | cons x xs ih =>
    have hTail : ∀ y ∈ xs, 0 ≤ y := fun y hy => hValues y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, List.sum_cons, ih _ (le_max_left _ _) hTail]
    have hS : 0 ≤ xs.sum := List.sum_nonneg hTail
    by_cases h : 0 ≤ start - x
    · rw [max_eq_right h, sub_sub]
    · have hNeg : start - x ≤ 0 := le_of_not_ge h
      have hLeft : 0 - xs.sum ≤ 0 := by linarith
      have hRight : start - (x + xs.sum) ≤ 0 := by linarith
      rw [max_eq_left hNeg, max_eq_left hLeft, max_eq_left hRight]

private abbrev RationalWords := ℕ × ℕ

private noncomputable def rationalWordsValue (x : RationalWords) : ℝ :=
  (x.1 : ℝ) / (x.2 : ℝ)

private def normalizeRationalPair (x : RationalWords) : RationalWords :=
  (if x.2 = 0 then 0 else x.1, max x.2 1)

private def clippedRationalPair (start part : RationalWords) : RationalWords :=
  let n := normalizeRationalPair part
  (start.1 * n.2 - n.1 * start.2, start.2 * n.2)

private theorem rationalWordsValue_nonneg (x : RationalWords) : 0 ≤ rationalWordsValue x := by
  unfold rationalWordsValue
  positivity

private theorem normalizedRationalPairDen_pos (x : RationalWords) : 0 < (normalizeRationalPair x).2 :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

private theorem valueOfClippedRationalPair (start part : RationalWords) (hDen : 0 < start.2) :
    rationalWordsValue (clippedRationalPair start part) =
      max 0 (rationalWordsValue start - rationalWordsValue part) := by
  have hPart : rationalWordsValue (normalizeRationalPair part) = rationalWordsValue part :=
    (normalizedRationalValue part.1 part.2).1
  rw [← hPart]
  exact clippedSubtractUnsignedRationals start.1 start.2 _ _ hDen (normalizedRationalPairDen_pos part)

private theorem rationalPairsFoldValue (start : RationalWords) (parts : List RationalWords)
    (hDen : 0 < start.2) :
    rationalWordsValue (parts.foldl clippedRationalPair start) =
      max 0 (rationalWordsValue start - (parts.map rationalWordsValue).sum) := by
  have hFold : rationalWordsValue (parts.foldl clippedRationalPair start) =
      (parts.map rationalWordsValue).foldl (fun a b => max 0 (a - b)) (rationalWordsValue start) := by
    induction parts generalizing start with
    | nil => rfl
    | cons p ps ih =>
      have hDen' : 0 < (clippedRationalPair start p).2 := Nat.mul_pos hDen (normalizedRationalPairDen_pos p)
      simp only [List.foldl_cons, List.map_cons, ih _ hDen', valueOfClippedRationalPair _ _ hDen]
  rw [hFold]
  refine clippedSubtractionsAgree _ _ (rationalWordsValue_nonneg start) ?_
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  exact rationalWordsValue_nonneg x

private theorem clippedRationalPairBounds {a v : ℕ} {start part : RationalWords}
    (hv : 0 < v) (hStart : start.1 < 2 ^ a ∧ start.2 < 2 ^ a)
    (hPart : part.1 < 2 ^ v ∧ part.2 < 2 ^ v) :
    start.1 * (normalizeRationalPair part).2 < 2 ^ (a + v) ∧
      (normalizeRationalPair part).1 * start.2 < 2 ^ (a + v) ∧
      (clippedRationalPair start part).1 < 2 ^ (a + v) ∧ (clippedRationalPair start part).2 < 2 ^ (a + v) := by
  have hv₂ : 1 < (2 : ℕ) ^ v := one_lt_pow₀ (by decide) (by omega)
  have hN : (normalizeRationalPair part).1 < 2 ^ v := by
    unfold normalizeRationalPair
    dsimp only
    split_ifs
    · positivity
    · exact hPart.1
  have hD : (normalizeRationalPair part).2 < 2 ^ v :=
    max_lt_iff.2 ⟨hPart.2, hv₂⟩
  have hMul {n d : ℕ} (hn : n ≤ 2 ^ a) (hd : d < 2 ^ v) : n * d < 2 ^ (a + v) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right d hn).trans_lt (Nat.mul_lt_mul_of_pos_left hd (by positivity))
  have hL := hMul hStart.1.le hD
  have hR := hMul hStart.2.le hN
  exact ⟨hL, by simpa only [Nat.mul_comm] using hR,
    (Nat.sub_le _ _).trans_lt hL, hMul hStart.2.le hD⟩

private theorem clippedRationalFoldBounds {a v : ℕ} (hv : 0 < v) (start : RationalWords)
    (parts : List RationalWords) (hStart : start.1 < 2 ^ a ∧ start.2 < 2 ^ a)
    (hParts : ∀ part ∈ parts, part.1 < 2 ^ v ∧ part.2 < 2 ^ v) :
    (parts.foldl clippedRationalPair start).1 < 2 ^ (a + v * parts.length) ∧
      (parts.foldl clippedRationalPair start).2 < 2 ^ (a + v * parts.length) := by
  induction parts generalizing a start with
  | nil => simpa using hStart
  | cons part tail ih =>
    have p := ih (a := a + v) (clippedRationalPair start part)
      (clippedRationalPairBounds hv hStart (hParts part List.mem_cons_self)).2.2
      (fun q hq => hParts q (List.mem_cons_of_mem _ hq))
    simpa only [List.foldl_cons, List.length_cons, Nat.mul_succ, Nat.add_left_comm, Nat.add_assoc,
      Nat.add_comm v (v * tail.length)] using p

private def multiplyPowersCode (entry exit : ℕ) : List Instr :=
  [.bltz (-17) exit, .mul (-18) (-18) (-20), .mul (-19) (-19) (-21),
    .sub (-17) (-17) (-15), .bltz (-16) entry]

private theorem throughMultiplyPowers {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit c n b₁ b₂ x₁ x₂ : ℕ) (memory : ℤ → BitVec w)
    (hcode : CodeAt P entry (multiplyPowersCode entry exit)) (hbound : n ≤ 2 ^ (w - 1))
    (hcounter : memory (-17) = BitVec.ofInt w ((n : ℤ) - 1))
    (h₁ : memory (-18) = BitVec.ofNat w x₁) (h₂ : memory (-19) = BitVec.ofNat w x₂)
    (hb₁ : memory (-20) = BitVec.ofNat w b₁) (hb₂ : memory (-21) = BitVec.ofNat w b₂)
    (hone : memory (-15) = BitVec.ofInt w 1) (hjump : (memory (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (5 * n + 1) ⟨entry, c, memory⟩ ⟨exit, c, out⟩ ∧
      out (-18) = BitVec.ofNat w (x₁ * b₁ ^ n) ∧ out (-19) = BitVec.ofNat w (x₂ * b₂ ^ n) ∧
      ∀ j : ℤ, j ≠ -17 → j ≠ -18 → j ≠ -19 → out j = memory j := by
  have hfetch (i : ℕ) (hi : i < 5) : P.getD (entry + i) Instr.halt = (multiplyPowersCode entry exit).getD i Instr.halt :=
    hcode i hi
  have h0pc : P.getD entry Instr.halt = .bltz (-17) exit := by simpa [multiplyPowersCode] using hfetch 0 (by decide)
  have hpower : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction n generalizing memory x₁ x₂ with
  | zero =>
    have hneg : (memory (-17)).toInt < 0 := by
      rw [hcounter, int_word hw (by omega) (by omega)]
      norm_num
    refine ⟨memory, throughUnconditionalJump P ω ⟨entry, c, memory⟩ (-17) exit h0pc hneg, ?_, ?_, ?_⟩
    · simpa only [pow_zero, Nat.mul_one] using h₁
    · simpa only [pow_zero, Nat.mul_one] using h₂
    · intros; rfl
  | succ n ih =>
    have hindex : memory (-17) = BitVec.ofInt w (n : ℤ) := by rw [hcounter]; congr 1; omega
    have hpos : ¬ (memory (-17)).toInt < 0 := by
      have hn : (n : ℤ) < (2 : ℤ) ^ (w - 1) := by
        exact_mod_cast (show n < 2 ^ (w - 1) by omega)
      rw [hindex, int_word hw (by omega) hn]
      omega
    have hm₁ : P.getD (entry + 1) Instr.halt = .mul (-18) (-18) (-20) := by
      simpa [multiplyPowersCode] using hfetch 1 (by decide)
    have hm₂ : P.getD (entry + 2) Instr.halt = .mul (-19) (-19) (-21) := by
      simpa [multiplyPowersCode] using hfetch 2 (by decide)
    have hd : P.getD (entry + 3) Instr.halt = .sub (-17) (-17) (-15) := by
      simpa [multiplyPowersCode] using hfetch 3 (by decide)
    have hj : P.getD (entry + 4) Instr.halt = .bltz (-16) entry := by
      simpa [multiplyPowersCode] using hfetch 4 (by decide)
    let next : ℤ → BitVec w := fun j =>
      if j = -17 then BitVec.ofInt w ((n : ℤ) - 1)
      else if j = -19 then BitVec.ofNat w (x₂ * b₂)
      else if j = -18 then BitVec.ofNat w (x₁ * b₁) else memory j
    have hStep : RunsThrough P ω 5 ⟨entry, c, memory⟩ ⟨entry, c, next⟩ := by
      intro fuel
      rw [show 5 + fuel = ((((fuel + 1) + 1) + 1) + 1) + 1 by omega]
      conv_lhs =>
        rw [exec]
        simp only [h0pc, if_neg hpos]
        rw [exec]
        simp only [hm₁, h₁, hb₁, BitVec.ofNat_mul_ofNat]
        rw [exec]
        simp (config := { decide := true }) only [hm₂, if_false, h₂, hb₂, BitVec.ofNat_mul_ofNat]
        rw [exec]
        simp (config := { decide := true }) only [hd, if_false, hindex, hone, word_sub]
        rw [exec]
        simp (config := { decide := true }) only [hj, if_true, if_false, hjump]
    obtain ⟨out, hrun, hO₁, hO₂, hkeep⟩ := ih (x₁ * b₁) (x₂ * b₂) next (by omega)
      (by simp [next]) (by simp [next]) (by simp [next]) (by simp [next, hb₁]) (by simp [next, hb₂])
      (by simp [next, hone]) (by simp [next, hjump])
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · rw [show 5 * (n + 1) + 1 = 5 + (5 * n + 1) by omega]
      exact hStep.trans hrun
    · simpa only [pow_succ', Nat.mul_assoc] using hO₁
    · simpa only [pow_succ', Nat.mul_assoc] using hO₂
    · intro j hj₁ hj₂ hj₃
      rw [hkeep j hj₁ hj₂ hj₃]
      simp only [next, if_neg hj₁, if_neg hj₂, if_neg hj₃]

private theorem integerDyadicSubcallBudget (num den N : ℕ) (hnum : 0 < num) (hden : num < den) (hN : 0 < N) :
    ∃ p : ℕ, 0 < p ∧ (∀ j < p, num * 2 ^ j ≤ den * N) ∧ den * N < num * 2 ^ p ∧
      num * 2 ^ p ≤ 2 * (den * N) ∧ (p : ℝ) ≤ Real.logb 2 ((N : ℝ) / ((num : ℝ) / den)) + 1 := by
  have hden₀ : 0 < den := hnum.trans hden
  let q : ℝ := (num : ℝ) / den
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := (div_le_one (by exact_mod_cast hden₀)).2 (by exact_mod_cast hden.le)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqN : q ≤ N := hq₁.trans (by exact_mod_cast (show 1 ≤ N from hN))
  obtain ⟨k, hk₀, hk₁, hlog⟩ := dyadicSubcallBudget hq hNR hqN
  let p := k + 1
  have hpow : (0 : ℕ) < 2 ^ p := by positivity
  have hk₀' : (num : ℝ) / ((den * (2 * N) : ℕ) : ℝ) ≤ 1 / ((2 ^ p : ℕ) : ℝ) := by
    simpa [q, p, epsOf, div_div, one_div] using hk₀
  have hk₁' : 1 / ((2 ^ p : ℕ) : ℝ) < (num : ℝ) / ((den * N : ℕ) : ℝ) := by
    simpa [q, p, epsOf, div_div, one_div] using hk₁
  have hUpperRaw := (compareUnsignedRationals num (den * (2 * N)) 1 (2 ^ p) (by positivity) hpow).1
    (by simpa only [Nat.cast_one] using hk₀')
  have hUpper : num * 2 ^ p ≤ 2 * (den * N) := by
    simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hUpperRaw
  have hLower : den * N < num * 2 ^ p := by
    by_contra h
    have h' : num * 2 ^ p ≤ 1 * (den * N) := by simp only [Nat.one_mul]; omega
    exact (not_le_of_gt hk₁') (by simpa only [Nat.cast_one] using
      (compareUnsignedRationals num (den * N) 1 (2 ^ p) (by positivity) hpow).2 h')
  have hPrev : num * 2 ^ k ≤ den * N := by
    have h' : 2 * (num * 2 ^ k) ≤ 2 * (den * N) := by
      simpa only [p, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hUpper
    omega
  refine ⟨p, by dsimp [p]; omega, ?_, hLower, hUpper, ?_⟩
  · intro j hj
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by dsimp [p] at hj; omega))).trans hPrev
  · simpa only [p, Nat.cast_add, Nat.cast_one] using hlog

private def dyadicBudgetLoopCode (entry exit : ℕ) : List Instr :=
  [.bltz (-21) exit, .add (-19) (-19) (-19), .add (-18) (-18) (-18), .add (-17) (-17) (-15),
    .sub (-21) (-20) (-19), .bltz (-16) entry]

private theorem throughDyadicBudgetLoop {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit c num threshold p : ℕ) (memory : ℤ → BitVec w)
    (hcode : CodeAt P entry (dyadicBudgetLoopCode entry exit)) (hWidth : 2 * threshold < 2 ^ (w - 1))
    (hBefore : ∀ j < p, num * 2 ^ j ≤ threshold) (hEnd : threshold < num * 2 ^ p)
    (hBound : num * 2 ^ p ≤ 2 * threshold)
    (hExp : memory (-17) = BitVec.ofNat w 0) (hDen : memory (-18) = BitVec.ofNat w 1)
    (hScaled : memory (-19) = BitVec.ofNat w num) (hThreshold : memory (-20) = BitVec.ofInt w (threshold : ℤ))
    (hDiff : memory (-21) = BitVec.ofInt w ((threshold : ℤ) - num))
    (hOne : memory (-15) = BitVec.ofNat w 1) (hJump : (memory (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (6 * p + 1) ⟨entry, c, memory⟩ ⟨exit, c, out⟩ ∧
      out (-17) = BitVec.ofNat w p ∧ out (-18) = BitVec.ofNat w (2 ^ p) ∧
      ∀ j : ℤ, j ≠ -17 → j ≠ -18 → j ≠ -19 → j ≠ -21 → out j = memory j := by
  let mem (i : ℕ) : ℤ → BitVec w := fun j =>
    if j = -21 then BitVec.ofInt w ((threshold : ℤ) - (num * 2 ^ i : ℕ))
    else if j = -17 then BitVec.ofNat w i
    else if j = -18 then BitVec.ofNat w (2 ^ i)
    else if j = -19 then BitVec.ofNat w (num * 2 ^ i) else memory j
  let states (i : ℕ) : ExecutionPoint w := ⟨entry, c, mem i⟩
  have hzero : mem 0 = memory := by
    funext j
    by_cases h21 : j = -21 <;> by_cases h17 : j = -17 <;> by_cases h18 : j = -18 <;> by_cases h19 : j = -19 <;>
      simp_all [mem]
  have hcastWidth : ((2 * threshold : ℕ) : ℤ) < (2 : ℤ) ^ (w - 1) := by exact_mod_cast hWidth
  have hcmp (i : ℕ) (hi : i ≤ p) : ((states i).memory (-21)).toInt = (threshold : ℤ) - (num * 2 ^ i : ℕ) := by
    have hMax : num * 2 ^ i ≤ 2 * threshold :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)).trans hBound
    have hMax' : ((num * 2 ^ i : ℕ) : ℤ) ≤ ((2 * threshold : ℕ) : ℤ) := by exact_mod_cast hMax
    have hNonneg : (0 : ℤ) ≤ (num * 2 ^ i : ℕ) := by positivity
    have hThresh₀ : (0 : ℤ) ≤ threshold := by positivity
    simp only [states, mem, if_pos rfl]
    rw [int_word hw (by omega) (by omega)]
  have hfetch (i : ℕ) (hi : i < 6) : P.getD (entry + i) Instr.halt = (dyadicBudgetLoopCode entry exit).getD i Instr.halt :=
    hcode i hi
  have h₀ : P.getD entry Instr.halt = .bltz (-21) exit := by simpa [dyadicBudgetLoopCode] using hfetch 0 (by decide)
  have h₁ : P.getD (entry + 1) Instr.halt = .add (-19) (-19) (-19) := by
    simpa [dyadicBudgetLoopCode] using hfetch 1 (by decide)
  have h₂ : P.getD (entry + 2) Instr.halt = .add (-18) (-18) (-18) := by
    simpa [dyadicBudgetLoopCode] using hfetch 2 (by decide)
  have h₃ : P.getD (entry + 3) Instr.halt = .add (-17) (-17) (-15) := by
    simpa [dyadicBudgetLoopCode] using hfetch 3 (by decide)
  have h₄ : P.getD (entry + 4) Instr.halt = .sub (-21) (-20) (-19) := by
    simpa [dyadicBudgetLoopCode] using hfetch 4 (by decide)
  have h₅ : P.getD (entry + 5) Instr.halt = .bltz (-16) entry := by
    simpa [dyadicBudgetLoopCode] using hfetch 5 (by decide)
  have hGuard (i : ℕ) (hi : i < p) : 0 ≤ ((states i).memory (-21)).toInt := by
    rw [hcmp i hi.le]
    have hBefore' : ((num * 2 ^ i : ℕ) : ℤ) ≤ threshold := by exact_mod_cast hBefore i hi
    omega
  have hStop : ((states p).memory (-21)).toInt < 0 := by
    rw [hcmp p le_rfl]
    have hEnd' : (threshold : ℤ) < (num * 2 ^ p : ℕ) := by exact_mod_cast hEnd
    omega
  have hBody (i : ℕ) (_ : i < p) : RunsThrough P ω 5 ⟨entry + 1, c, mem i⟩ (states (i + 1)) := by
    have hScaled' : mem i (-19) + mem i (-19) = BitVec.ofNat w (num * 2 ^ (i + 1)) := by
      simp (config := { decide := true }) only [mem, if_false, if_true, BitVec.ofNat_add_ofNat,
        Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    have hDen' : mem i (-18) + mem i (-18) = BitVec.ofNat w (2 ^ (i + 1)) := by
      simp (config := { decide := true }) only [mem, if_false, if_true, BitVec.ofNat_add_ofNat,
        Nat.pow_succ, Nat.mul_two]
    have hExp' : mem i (-17) + mem i (-15) = BitVec.ofNat w (i + 1) := by
      simp (config := { decide := true }) only [mem, if_true, if_false, hOne, BitVec.ofNat_add_ofNat]
    have hDiff' : mem i (-20) - BitVec.ofNat w (num * 2 ^ (i + 1)) =
        BitVec.ofInt w ((threshold : ℤ) - (num * 2 ^ (i + 1) : ℕ)) := by
      simp (config := { decide := true }) only [mem, if_false, hThreshold, ← BitVec.ofInt_natCast, word_sub]
    have hJump' : (mem i (-16)).toInt < 0 := by
      simpa (config := { decide := true }) only [mem, if_false] using hJump
    intro fuel
    rw [show 5 + fuel = ((((fuel + 1) + 1) + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [h₁, hScaled']
      rw [exec]
      simp (config := { decide := true }) only [h₂, if_false, hDen']
      rw [exec]
      simp (config := { decide := true }) only [h₃, if_false, hExp']
      rw [exec]
      simp (config := { decide := true }) only [h₄, if_true, if_false, hDiff']
      rw [exec]
      simp (config := { decide := true }) only [h₅, if_true, if_false, hJump']
    have hm : (fun j => if j = -21 then BitVec.ofInt w ((threshold : ℤ) - (num * 2 ^ (i + 1) : ℕ))
        else if j = -17 then BitVec.ofNat w (i + 1)
        else if j = -18 then BitVec.ofNat w (2 ^ (i + 1))
        else if j = -19 then BitVec.ofNat w (num * 2 ^ (i + 1)) else mem i j) = mem (i + 1) := by
      funext j
      by_cases h21 : j = -21 <;> by_cases h17 : j = -17 <;> by_cases h18 : j = -18 <;> by_cases h19 : j = -19 <;>
        simp [mem, h21, h17, h18, h19]
    simp only [states, hm]
  have hrun := executeCountedBranchLoop P ω entry exit p (-21) states (fun _ => 5) h₀
    (fun _ _ => rfl) hGuard hBody hStop
  refine ⟨mem p, ?_, ?_, ?_, ?_⟩
  · simpa [states, hzero, Nat.mul_comm] using hrun
  · simp [mem]
  · simp [mem]
  · intro j h17 h18 h19 h21
    simp only [mem, if_neg h17, if_neg h18, if_neg h19, if_neg h21]

private theorem restrictApproximationBox {k : ℕ} {S U B B' : Set (Fin k → ℝ)} {δ : Fin k → ℝ}
    (h : ApproxAdd S U B δ) (hsubset : B' ⊆ B) : ApproxAdd S U B' δ := by
  rcases h with ⟨hS, hS₀, hU, hU₀, hf, hr⟩
  exact ⟨hS, hS₀, hU, hU₀, fun x hx => hf x ⟨hx.1, hsubset hx.2⟩, hr⟩

private theorem approximateOneGeometricBox {n d m ℓ : ℕ} (hd : 0 < d) (hdm : d + 1 ≤ m)
    (e : Fin (d + 1) ↪ Fin m) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (κ : Fin (d + 1) → ℚ) (hκ : ∀ i, 0 ≤ κ i)
    (U : Set (Fin d → ℝ)) (δ : Fin d → ℝ) (wideErr : Fin m → ℝ)
    (hErr : ∀ i : Fin (d + 1), Fin.snoc (α := fun _ => ℝ) δ (2 * (∑ j, δ j)) i ≤ wideErr (e i))
    (hNonneg : ∀ j, 0 ≤ wideErr j)
    (hU : ApproxAdd (partialProfiles d p) U (partialBox ℓ (fun i => κ i.castSucc)) δ) :
    let extend (x : Fin d → ℝ) := insertZeroCoordinates e (Fin.snoc x ((∑ j, p j) - (∑ i, x i) + (∑ i, δ i)))
    ApproxAdd (workProfiles m p) (extend '' U)
      {x | (∀ j ∉ Set.range e, x j = 0) ∧ ∀ i,
        (κ i : ℝ) / epsOf ℓ ≤ x (e i) ∧
          x (e i) < ((2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) * (κ i : ℝ) / epsOf ℓ} wideErr := by
  dsimp only
  have hL := approximateRestoredProfiles p (fun j => (hp j).le) U (partialBox ℓ (fun i => κ i.castSucc)) δ hU
  have hlift := liftApproximationToMachineCoordinates e p hp _ _ _ wideErr hErr hNonneg hL
  rw [Set.image_image] at hlift
  refine restrictApproximationBox hlift ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro i
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  have hratio := relativeBoxRatio hd hdm
  have hκ' : (0 : ℝ) ≤ κ i.castSucc := by exact_mod_cast hκ i.castSucc
  have hUpper : ((2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) * (κ i.castSucc : ℝ) / epsOf ℓ ≤
      (2 * (d : ℝ) + 1) * (κ i.castSucc : ℝ) / (2 * (d : ℝ) * epsOf ℓ) := calc
    _ ≤ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ))) * (κ i.castSucc : ℝ) / epsOf ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hκ') hε.le
    _ = _ := by rw [div_mul_eq_mul_div₀, div_div]
  exact ⟨(hx.2 i.castSucc).1, (hx.2 i.castSucc).2.trans_le hUpper⟩

private theorem uniformErrorAfterOmission {d m : ℕ} (hdm : d + 1 ≤ m) (e : Fin (d + 1) ↪ Fin m)
    (κ : Fin (d + 1) → ℝ) (hκ : Monotone κ) (δ : Fin d → ℝ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j) (hbin : ∀ i, κ i ≤ ε * t (e i))
    (hδ : ∀ i, δ i ≤ C * κ i.castSucc) :
    ∀ i : Fin (d + 1), Fin.snoc (α := fun _ => ℝ) δ (2 * (∑ j, δ j)) i ≤ (2 * (m : ℝ) + 1) * C * ε * t (e i) := by
  have hdm' : (d : ℝ) ≤ m := by exact_mod_cast (Nat.le_trans (Nat.le_succ _) hdm)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  intro i
  induction i using Fin.lastCases with
  | cast i =>
    rw [Fin.snoc_castSucc]
    calc
      _ ≤ C * κ i.castSucc := hδ i
      _ ≤ C * (ε * t (e i.castSucc)) := mul_le_mul_of_nonneg_left (hbin i.castSucc) hC
      _ ≤ _ := by
        have hs : 0 ≤ C * ε * t (e i.castSucc) := mul_nonneg (mul_nonneg hC hε) (ht _)
        have hm2 : 0 ≤ 2 * (m : ℝ) := mul_nonneg (by norm_num) hm0
        nlinarith only [mul_nonneg hm2 hs]
  | last =>
    rw [Fin.snoc_last]
    have hsum : (∑ j, δ j) ≤ (d : ℝ) * (C * κ (Fin.last d)) := calc
      _ ≤ ∑ _j : Fin d, C * κ (Fin.last d) := Finset.sum_le_sum (fun j _ =>
        (hδ j).trans (mul_le_mul_of_nonneg_left (hκ (Fin.le_last j.castSucc)) hC))
      _ = _ := by simp
    calc
      _ ≤ 2 * ((d : ℝ) * (C * κ (Fin.last d))) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 2 * ((d : ℝ) * (C * (ε * t (e (Fin.last d))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbin (Fin.last d)) hC) (by positivity)) (by norm_num)
      _ ≤ _ := by
        have hprod : 0 ≤ C * ε * t (e (Fin.last d)) := mul_nonneg (mul_nonneg hC hε) (ht _)
        have hfactor : 2 * (d : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hfactor hprod]

private def consumeCoinPaddingCode (entry exit : ℕ) : List Instr :=
  [.bltz (-29) exit, .coin (-28) (-28), .sub (-29) (-29) (-15), .bltz (-16) entry]

private theorem throughConsumeCoinPadding {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit c n : ℕ) (memory : ℤ → BitVec w)
    (hcode : CodeAt P entry (consumeCoinPaddingCode entry exit)) (hbound : n ≤ 2 ^ (w - 1))
    (hCtr : memory (-29) = BitVec.ofInt w ((n : ℤ) - 1)) (hzero : memory (-28) = 0)
    (hone : memory (-15) = BitVec.ofInt w 1) (hjump : (memory (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (4 * n + 1) ⟨entry, c, memory⟩ ⟨exit, c + n, out⟩ ∧
      ∀ j : ℤ, j ≠ -29 → out j = memory j := by
  have hfetch (i : ℕ) (hi : i < 4) :
      P.getD (entry + i) Instr.halt = (consumeCoinPaddingCode entry exit).getD i Instr.halt := hcode i hi
  have h₀ : P.getD entry Instr.halt = .bltz (-29) exit := by
    simpa [consumeCoinPaddingCode] using hfetch 0 (by decide)
  have h₁ : P.getD (entry + 1) Instr.halt = .coin (-28) (-28) := by
    simpa [consumeCoinPaddingCode] using hfetch 1 (by decide)
  have h₂ : P.getD (entry + 2) Instr.halt = .sub (-29) (-29) (-15) := by
    simpa [consumeCoinPaddingCode] using hfetch 2 (by decide)
  have h₃ : P.getD (entry + 3) Instr.halt = .bltz (-16) entry := by
    simpa [consumeCoinPaddingCode] using hfetch 3 (by decide)
  have hpower : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction n generalizing c memory with
  | zero =>
    have hnegative : (memory (-29)).toInt < 0 := by
      rw [hCtr, int_word hw (by omega) (by omega)]
      norm_num
    exact ⟨memory, throughUnconditionalJump P ω ⟨entry, c, memory⟩ (-29) exit h₀ hnegative, fun _ _ => rfl⟩
  | succ n ih =>
    have hindex : memory (-29) = BitVec.ofInt w (n : ℤ) := by rw [hCtr]; congr 1; omega
    have htest : ¬ (memory (-29)).toInt < 0 := by
      have hlt : (n : ℤ) < (2 : ℤ) ^ (w - 1) := by exact_mod_cast (show n < 2 ^ (w - 1) by omega)
      rw [hindex, int_word hw (by omega) hlt]
      omega
    have hsample : BitVec.ofNat w (draw (ω c) (memory (-28)).toNat) = memory (-28) := by
      rw [hzero]
      simp [draw]
    let next : ℤ → BitVec w := fun j => if j = -29 then BitVec.ofInt w ((n : ℤ) - 1) else memory j
    have hstep : RunsThrough P ω 4 ⟨entry, c, memory⟩ ⟨entry, c + 1, next⟩ := by
      intro fuel
      rw [show 4 + fuel = (((fuel + 1) + 1) + 1) + 1 by omega]
      conv_lhs =>
        rw [exec]
        simp only [h₀, if_neg htest]
        rw [exec]
        simp only [h₁, hsample]
        rw [exec]
        simp (config := { decide := true }) only [h₂, if_false, hindex, hone, word_sub]
        rw [exec]
        simp (config := { decide := true }) only [h₃, if_true, if_false, hjump]
      have hmemEq : (fun j => if j = -29 then BitVec.ofInt w ((n : ℤ) - 1)
          else if j = -28 then memory (-28) else memory j) = next := by
        funext j
        by_cases h29 : j = -29 <;> by_cases h28 : j = -28 <;> simp_all [next]
      simp only [hmemEq]
    obtain ⟨out, htail, hkeep⟩ := ih (c + 1) next (by omega) (by simp [next])
      (by simp [next, hzero]) (by simp [next, hone]) (by simp [next, hjump])
    refine ⟨out, ?_, ?_⟩
    · rw [show 4 * (n + 1) + 1 = 4 + (4 * n + 1) by omega,
        show c + (n + 1) = c + 1 + n by omega]
      exact hstep.trans htail
    · intro j hne
      rw [hkeep j hne]
      simp only [next, if_neg hne]

private def coinPaddingAfterGuestCode (entry exit : ℕ) : List Instr :=
  [.sub (-29) (-30) (-8), .sub (-29) (-29) (-15)] ++ consumeCoinPaddingCode (entry + 2) exit

private theorem exactGuestReturnWithPadding {v w base : ℕ} {original : ℤ → BitVec w}
    (hv : 0 < v) (hvw : v < w) (hbound : base + 2 ^ v ≤ 2 ^ (w - 1))
    (guest front rear : List Instr) (ω : Coins) (offset ret exit : ℕ)
    (hwidth : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (fuel : ℕ) (hfuel : fuel ≤ 2 ^ (w - 1)) (s : ExecutionPoint v) (g : ExecutionPoint w)
    (mem : ℤ → BitVec v) (hStart : s.coin = 0)
    (hrel : RelatedGuestState guest front.length base offset original s g)
    (hrun : exec guest (fun p => ω (p + offset)) fuel s.pc s.coin s.memory = some mem)
    (hlimit : original (-30) = BitVec.ofNat w fuel) (hzero : original (-28) = 0)
    (hjump : (original (-16)).toInt < 0)
    (hcode : CodeAt (front ++ guestProgramCode front.length ret guest ++ rear) ret (coinPaddingAfterGuestCode ret exit)) :
    ∃ steps ≤ 20 * fuel + 3, ∃ out,
      RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps g ⟨exit, offset + fuel, out⟩ ∧
      MemoryEmbeds base mem out ∧
      (∀ j < (base : ℤ), j ≠ -5 → j ≠ -6 → j ≠ -7 → j ≠ -8 → j ≠ -29 → out j = original j) := by
  let host := front ++ guestProgramCode front.length ret guest ++ rear
  obtain ⟨steps, hSteps, u, hRun, count, hCount, hPc, hCoin, hHeader, hMem⟩ :=
    exactGuestProgramReturn hv hvw hbound guest front rear ω offset ret hwidth fuel s g mem hrel hrun
  have hCountFuel : count ≤ fuel := by omega
  obtain ⟨hSetup, hPad⟩ := (show CodeAt host ret ([.sub (-29) (-30) (-8), .sub (-29) (-29) (-15)] ++
    consumeCoinPaddingCode (ret + 2) exit) from hcode).split
  have hp₀ : host.getD u.pc Instr.halt = .sub (-29) (-30) (-8) := by
    rw [hPc]
    simpa only [Nat.add_zero, List.getD_cons_zero] using hSetup 0 (Nat.zero_lt_succ 1)
  have hL : u.memory (-30) = BitVec.ofInt w (fuel : ℤ) := by
    rw [hHeader.preservedMemory (-30) (by omega) (by decide) (by decide) (by decide) (by decide),
      hlimit, BitVec.ofInt_natCast]
  have hC : u.memory (-8) = BitVec.ofInt w (count : ℤ) := by rw [BitVec.ofInt_natCast, hHeader.coinCount]
  let first : ExecutionPoint w :=
    ⟨u.pc + 1, u.coin, fun j => if j = -29 then BitVec.ofInt w ((fuel : ℤ) - count) else u.memory j⟩
  have hFirst : RunsThrough host ω 1 u first := throughMachineStep (by
    simp only [machineStep, hp₀, hL, hC, word_sub, first])
  have hp₁ : host.getD first.pc Instr.halt = .sub (-29) (-29) (-15) := by
    simp only [first, hPc]
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hSetup 1 (Nat.lt_succ_self 1)
  let second : ExecutionPoint w :=
    ⟨ret + 2, u.coin, fun j => if j = -29 then BitVec.ofInt w ((fuel - count : ℕ) - (1 : ℤ))
      else u.memory j⟩
  have hOne : u.memory (-15) = BitVec.ofInt w 1 := hHeader.oneWord
  have hDiff : ((fuel - count : ℕ) : ℤ) = (fuel : ℤ) - count := Int.ofNat_sub hCountFuel
  have hSecond : RunsThrough host ω 1 first second := by
    apply throughMachineStep
    simp only [machineStep, hp₁]
    simp only [first, second, if_true, show (-15 : ℤ) ≠ -29 by decide,
      if_false, hOne, hDiff, word_sub, hPc, Nat.add_assoc, Option.some.injEq, ExecutionPoint.mk.injEq]
    refine ⟨True.intro, True.intro, ?_⟩
    funext j
    by_cases h : j = -29 <;> simp [h]
  have hPaddedCode : CodeAt host (ret + 2) (consumeCoinPaddingCode (ret + 2) exit) := hPad
  have hCs : second.memory (-29) = BitVec.ofInt w (((fuel - count : ℕ) : ℤ) - 1) := by simp [second]
  have hZ : second.memory (-28) = 0 := by
    simp only [second, show (-28 : ℤ) ≠ -29 by decide, if_false]
    exact (hHeader.preservedMemory (-28) (by omega) (by decide) (by decide) (by decide) (by decide)).trans hzero
  have hJ : (second.memory (-16)).toInt < 0 := by
    simp only [second, show (-16 : ℤ) ≠ -29 by decide, if_false]
    rw [hHeader.preservedMemory (-16) (by omega) (by decide) (by decide) (by decide) (by decide)]
    exact hjump
  obtain ⟨out, hOut, hKeep⟩ := throughConsumeCoinPadding (by omega : 0 < w)
    host ω (ret + 2) exit u.coin (fuel - count) second.memory hPaddedCode (by omega) hCs hZ
    (by simpa [second] using hOne) hJ
  have hFinishCoin : u.coin + (fuel - count) = offset + fuel := by omega
  rw [hFinishCoin] at hOut
  refine ⟨steps + 1 + 1 + (4 * (fuel - count) + 1), by omega, out,
    ((hRun.trans hFirst).trans hSecond).trans hOut, ?_, ?_⟩
  · intro j hj
    have hLoc : 0 ≤ guestAddress v base j := (Int.natCast_nonneg base).trans (guestAddress_bounds v base j).1
    rw [hKeep (guestAddress v base j) (by omega)]
    simp only [second, if_neg (show guestAddress v base j ≠ -29 by omega)]
    exact hMem j hj
  · intro j hj h5 h6 h7 h8 h29
    rw [hKeep j h29]
    exact (if_neg h29).trans (hHeader.preservedMemory j hj h5 h6 h7 h8)

private abbrev RawGeometricBoxChoice (m B : ℕ) :=
  Σ d : Fin m, (Fin (d.val + 1) → Fin m) × (Fin (d.val + 1) → Fin B)

private theorem geometricBoxChoiceBound (m B : ℕ) (hm : 0 < m) (hB : 0 < B) :
    Fintype.card (RawGeometricBoxChoice m B) ≤ m * (m ^ m * B ^ m) := by
  unfold RawGeometricBoxChoice
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, m ^ m * B ^ m := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hm i.isLt) (Nat.pow_le_pow_right hB i.isLt)
    _ = _ := by simp

private theorem polynomialGeometricBoxChoiceBound (m D ℓ : ℕ) (hm : 0 < m) :
    Fintype.card (RawGeometricBoxChoice m (D * (ℓ + 1) + 1)) ≤ (m * m ^ m * (D + 1) ^ m) * (ℓ + 1) ^ m := by
  calc
    _ ≤ m * (m ^ m * (D * (ℓ + 1) + 1) ^ m) := geometricBoxChoiceBound m _ hm (by omega)
    _ ≤ m * (m ^ m * ((D + 1) ^ m * (ℓ + 1) ^ m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (boxOrdinalCount D ℓ m))
    _ = _ := by simp only [Nat.mul_assoc]

private def rawBoxKappa {m B : ℕ} (r : ℚ) (c : RawGeometricBoxChoice m B)
    (i : Fin (c.1.val + 1)) : ℚ := r ^ (c.2.2 i).val

private def geometricBoxPasses {m B : ℕ} (r : ℚ) (ℓ a : ℕ) (J : List ℕ)
    (t : Fin m → ℚ) (c : RawGeometricBoxChoice m B) : Prop :=
  0 < c.1.val ∧ Function.Injective c.2.1 ∧ Monotone (rawBoxKappa r c) ∧
  (∀ i, 1 ≤ rawBoxKappa r c i ∧ rawBoxKappa r c i ≤ a * 2 ^ ℓ) ∧
  (∀ i, (rawBoxKappa r c i : ℝ) ≤ epsOf ℓ * (t (c.2.1 i) : ℝ)) ∧
  (∑ i, (rawBoxKappa r c i : ℝ) / epsOf ℓ) ≤ (J.sum : ℝ)

private theorem geometricBoxPassesIntegerTests {m B : ℕ} {r : ℚ} (hr : 1 < r) (ℓ a : ℕ)
    (J : List ℕ) (t : Fin m → ℚ) (ht : ∀ i, t i ≤ a * 4 ^ ℓ) (c : RawGeometricBoxChoice m B) :
    geometricBoxPasses r ℓ a J t c ↔
      0 < c.1.val ∧ Function.Injective c.2.1 ∧ Monotone c.2.2 ∧
      (∀ i, rawBoxKappa r c i * (2 ^ ℓ : ℚ) ≤ t (c.2.1 i)) ∧
      (∑ i, rawBoxKappa r c i * (2 ^ ℓ : ℚ)) ≤ (J.sum : ℚ) := by
  let κ := rawBoxKappa r c
  have hpow : (0 : ℚ) < 2 ^ ℓ := by positivity
  have hRel : Monotone κ ↔ Monotone c.2.2 := by
    constructor
    · intro h i j hij
      by_contra hne
      have hlt : (c.2.2 j).val < (c.2.2 i).val := Nat.lt_of_not_ge hne
      exact (not_lt_of_ge (h hij)) (pow_lt_pow_right₀ hr hlt)
    · intro h i j hij
      exact pow_le_pow_right₀ hr.le (h hij)
  have hCoord (i : Fin (c.1.val + 1)) :
      (κ i : ℝ) ≤ epsOf ℓ * (t (c.2.1 i) : ℝ) ↔ κ i * (2 ^ ℓ : ℚ) ≤ t (c.2.1 i) := by
    have hpow' : (0 : ℝ) < 2 ^ ℓ := by positivity
    rw [epsOf, inv_mul_eq_div, le_div_iff₀ hpow']
    constructor <;> intro h <;> exact_mod_cast h
  have hSum :
      (∑ i, (κ i : ℝ) / epsOf ℓ) ≤ (J.sum : ℝ) ↔
      (∑ i, κ i * (2 ^ ℓ : ℚ)) ≤ (J.sum : ℚ) := by
    rw [epsOf]
    simp only [div_inv_eq_mul]
    constructor <;> intro h <;> exact_mod_cast h
  constructor
  · rintro ⟨hd, he, hm, _, hCoord', hSum'⟩
    exact ⟨hd, he, hRel.1 hm, fun i => (hCoord i).1 (hCoord' i), hSum.1 hSum'⟩
  · rintro ⟨hd, he, hm, hCoord', hSum'⟩
    refine ⟨hd, he, hRel.2 hm, ?_, fun i => (hCoord i).2 (hCoord' i), hSum.2 hSum'⟩
    intro i
    refine ⟨one_le_pow₀ hr.le, ?_⟩
    have hBound := (hCoord' i).trans (ht (c.2.1 i))
    have hA : (a : ℚ) * 4 ^ ℓ = ((a : ℚ) * 2 ^ ℓ) * 2 ^ ℓ := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [hA] at hBound
    exact (mul_le_mul_iff_of_pos_right hpow).1 hBound

private abbrev AcceptedGeometricBox {m : ℕ} (r : ℚ) (ℓ a B : ℕ) (J : List ℕ) (t : Fin m → ℚ) :=
  {c : RawGeometricBoxChoice m B // geometricBoxPasses r ℓ a J t c}

private def geometricBoxEmbedding {m B : ℕ} {r : ℚ} {ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ}
    (c : AcceptedGeometricBox r ℓ a B J t) : Fin (c.val.1.val + 1) ↪ Fin m :=
  ⟨c.val.2.1, c.property.2.1⟩

private def geometricBoxRegion {m B : ℕ} {r : ℚ} {ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ}
    (c : AcceptedGeometricBox r ℓ a B J t) : Set (Fin m → ℝ) :=
  {x | (∀ j ∉ Set.range c.val.2.1, x j = 0) ∧ ∀ i,
    (rawBoxKappa r c.val i : ℝ) / epsOf ℓ ≤ x (c.val.2.1 i) ∧
      x (c.val.2.1 i) < (r : ℝ) * (rawBoxKappa r c.val i : ℝ) / epsOf ℓ}

private noncomputable def singleMachineProfile (J : List ℕ) {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  Pi.single i (J.sum : ℝ)

private theorem singleMachineProfile_feasible (J : List ℕ) {m : ℕ} (i : Fin m) :
    singleMachineProfile J i ∈ workProfiles m (jobsOf J) := by
  refine ⟨fun _ => i, ?_⟩
  ext j
  by_cases hij : j = i
  · subst j
    simpa [singleMachineProfile, workProfile] using sumJobsOf J
  · have hji : i ≠ j := Ne.symm hij
    simp [singleMachineProfile, workProfile, hji]

private theorem sparseSupportProfile {m k : ℕ} (hm : 0 < m) (hk : k ≤ 1) (J : List ℕ)
    {x : Fin m → ℝ} (hx : x ∈ workProfiles m (jobsOf J)) (e : Fin k ↪ Fin m)
    (hzero : ∀ j ∉ Set.range e, x j = 0) :
    x ∈ Set.range (singleMachineProfile J : Fin m → _) := by
  have hTotal : (∑ j, x j) = (J.sum : ℝ) := by
    obtain ⟨σ, rfl⟩ := hx
    exact (workProfileTotal (jobsOf J) σ).trans (sumJobsOf J)
  obtain hk₀ | hk₁ := show k = 0 ∨ k = 1 by omega
  · subst k
    have hz : ∀ j, x j = 0 := fun j => hzero j (fun ⟨i, _⟩ => Fin.elim0 i)
    have hsum : (J.sum : ℝ) = 0 := by simpa only [hz, Finset.sum_const_zero] using hTotal.symm
    refine ⟨⟨0, hm⟩, ?_⟩
    ext j
    rw [hz]
    simp [singleMachineProfile, hsum]
  · subst k
    let i := e 0
    have hz (j : Fin m) (hj : j ≠ i) : x j = 0 := by
      apply hzero
      rintro ⟨u, rfl⟩
      have hu : u = 0 := Subsingleton.elim _ _
      exact hj (congrArg e hu)
    have hxi : x i = (J.sum : ℝ) :=
      (Finset.sum_eq_single i (fun j _ hj => hz j hj) (fun h => (h (Finset.mem_univ _)).elim)).symm.trans hTotal
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simp [singleMachineProfile, hxi]
    · rw [hz j hj]
      exact Pi.single_eq_of_ne hj _

private theorem acceptedGeometricBoxCoverage {m : ℕ} (hm : 0 < m) (r : ℚ)
    (hr : 1 < r) (a : ℕ) (ha : 0 < a) :
    ∃ D : ℕ, 0 < D ∧ ∀ (ℓ : ℕ) (J : List ℕ), JobsInRange ℓ J →
      ∀ (t : Fin m → ℚ), (∀ i, t i ≤ a * 4 ^ ℓ) →
      ∀ x ∈ workProfiles m (jobsOf J) ∩ Set.Icc 0 (fun i => (t i : ℝ)),
      x ∈ Set.range (singleMachineProfile J : Fin m → _) ∨
        ∃ c : AcceptedGeometricBox r ℓ a (D * (ℓ + 1) + 1) J t, x ∈ geometricBoxRegion c := by
  obtain ⟨D, hD, hchoose⟩ := enumeratedProfileBoxCoverage r hr a ha
  refine ⟨D, hD, ?_⟩
  intro ℓ J hJ t ht x hx
  obtain ⟨k, hkm, e, ordinal, _, hmono, hκ, hbox, hzero, hsum⟩ := hchoose J hJ t ht x hx
  by_cases hk : k ≤ 1
  · exact Or.inl (sparseSupportProfile hm hk J hx.1 e hzero)
  · right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let d : Fin m := ⟨k, by omega⟩
    have hd : 0 < d.val := by dsimp [d]; omega
    let B := D * (ℓ + 1) + 1
    have hB : 0 < B := by dsimp [B]; omega
    let digits (i : Fin (d.val + 1)) : Fin B := ⟨ordinal / B ^ i.val % B, Nat.mod_lt _ hB⟩
    let c : RawGeometricBoxChoice m B := ⟨d, e, digits⟩
    have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
    have hupper (i : Fin (d.val + 1)) :
        (rawBoxKappa r c i : ℝ) ≤ epsOf ℓ * (t (e i) : ℝ) := by
      have hlo := (hbox i).1.trans (hx.2.2 (e i))
      change ((r ^ (ordinal / B ^ i.val % B) : ℚ) : ℝ) ≤ epsOf ℓ * (t (e i) : ℝ)
      simpa only [mul_comm (epsOf ℓ) (t (e i) : ℝ)] using (div_le_iff₀ hε).1 hlo
    refine ⟨⟨c, hd, e.injective, hmono, hκ, hupper, hsum⟩, ?_⟩
    exact ⟨hzero, hbox⟩

private noncomputable def geometricBoxError {m B : ℕ} {r : ℚ} {ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ}
    (A : ℝ) (c : AcceptedGeometricBox r ℓ a B J t) (i : Fin c.val.1.val) : ℝ :=
  A * (rawBoxKappa r c.val i.castSucc : ℝ)

private noncomputable def restoreGeometricBox {m B : ℕ} {r : ℚ} {ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ}
    (A : ℝ) (c : AcceptedGeometricBox r ℓ a B J t) (u : Fin c.val.1.val → ℝ) : Fin m → ℝ :=
  insertZeroCoordinates (geometricBoxEmbedding c)
    (Fin.snoc u (max 0 ((J.sum : ℝ) - (∑ i, u i) + (∑ i, geometricBoxError A c i))))

private theorem acceptedGeometricBoxAdmissible {m B ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ} {r : ℚ}
    (hℓ : 1 ≤ ℓ) (hJ : JobsInRange ℓ J) (hLen : J.length ≤ a * 2 ^ ℓ) (q : ℚ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (c : AcceptedGeometricBox r ℓ a B J t) :
    IsAdmissiblePartial a ℓ J (fun i : Fin c.val.1.val => rawBoxKappa r c.val i.castSucc) q :=
  partialAdmissibleFromLowerSum c.property.1 J hℓ hJ hLen _ c.property.2.2.1 c.property.2.2.2.1
    q hq₀ hq₁ c.property.2.2.2.2.2

private theorem restoreGeometricBoxApprox {m B ℓ a : ℕ} {J : List ℕ} {t : Fin m → ℚ} {r : ℚ}
    (hJ : JobsInRange ℓ J) (ht : ∀ i, 0 ≤ t i)
    (hr : (r : ℝ) = (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2))
    (A : ℝ) (hA : 0 ≤ A) (c : AcceptedGeometricBox r ℓ a B J t)
    (U : Set (Fin c.val.1.val → ℝ))
    (hU : ApproxAdd (partialProfiles c.val.1.val (jobsOf J)) U
      (partialBox ℓ (fun i => rawBoxKappa r c.val i.castSucc)) (geometricBoxError A c)) :
    ApproxAdd (workProfiles m (jobsOf J)) (restoreGeometricBox A c '' U) (geometricBoxRegion c)
      (fun j => (2 * (m : ℝ) + 1) * A * epsOf ℓ * (t j : ℝ)) := by
  let κ := rawBoxKappa r c.val
  let e := geometricBoxEmbedding c
  let δ := geometricBoxError A c
  let E (j : Fin m) := (2 * (m : ℝ) + 1) * A * epsOf ℓ * (t j : ℝ)
  let ext (u : Fin c.val.1.val → ℝ) :=
    insertZeroCoordinates e (Fin.snoc u ((∑ j, jobsOf J j) - (∑ i, u i) + (∑ i, δ i)))
  have hp (j : Fin J.length) : 0 < jobsOf J j := by
    have hlo := (hJ J[j] (List.getElem_mem j.isLt)).1
    change (0 : ℝ) < (J[j] : ℕ)
    exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).trans_le hlo
  have hκ (i : Fin (c.val.1.val + 1)) : 0 ≤ κ i := le_trans (by norm_num) (c.property.2.2.2.1 i).1
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  have ht' (j : Fin m) : 0 ≤ (t j : ℝ) := by exact_mod_cast ht j
  have hmono : Monotone fun i => (κ i : ℝ) := by
    intro i j h
    change (κ i : ℝ) ≤ (κ j : ℝ)
    have hκ' : κ i ≤ κ j := c.property.2.2.1 h
    exact_mod_cast hκ'
  have hErr := uniformErrorAfterOmission (Nat.succ_le_of_lt c.val.1.isLt) e
    (fun i => (κ i : ℝ)) hmono δ A (epsOf ℓ) hA hε.le (fun j => (t j : ℝ))
    ht' c.property.2.2.2.2.1 (fun _ => le_rfl)
  have hE (j : Fin m) : 0 ≤ E j :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) hε.le) (ht' j)
  have h := approximateOneGeometricBox c.property.1 (Nat.succ_le_of_lt c.val.1.isLt)
    e (jobsOf J) hp κ hκ U δ E hErr hE hU
  change ApproxAdd (workProfiles m (jobsOf J)) (ext '' U) _ E at h
  have hRegion : geometricBoxRegion c =
      {x | (∀ j ∉ Set.range e, x j = 0) ∧ ∀ i, (κ i : ℝ) / epsOf ℓ ≤ x (e i) ∧
        x (e i) < ((2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) * (κ i : ℝ) / epsOf ℓ} := by
    unfold geometricBoxRegion
    rw [← hr]
    rfl
  have hImage : restoreGeometricBox A c '' U = ext '' U := by
    apply Set.image_congr
    intro u hu
    have hnonneg := h.2.2.2.1 (Set.mem_image_of_mem ext hu) (e (Fin.last _))
    change 0 ≤ insertZeroCoordinates e _ (e (Fin.last _)) at hnonneg
    rw [insertZeroCoordinates_apply, Fin.snoc_last, sumJobsOf] at hnonneg
    unfold restoreGeometricBox ext
    rw [sumJobsOf, max_eq_right hnonneg]
  rw [hImage, hRegion]
  exact h

private theorem assembleGeometricApproximation {m B ℓ a : ℕ} {J : List ℕ}
    {t : Fin m → ℚ} {r : ℚ} (hJ : JobsInRange ℓ J) (ht : ∀ i, 0 ≤ t i)
    (hr : (r : ℝ) = (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2))
    (A : ℝ) (hA : 0 ≤ A) (U : (c : AcceptedGeometricBox r ℓ a B J t) → Set (Fin c.val.1.val → ℝ))
    (hU : ∀ c, ApproxAdd (partialProfiles c.val.1.val (jobsOf J)) (U c)
      (partialBox ℓ (fun i => rawBoxKappa r c.val i.castSucc)) (geometricBoxError A c))
    (hcover : ∀ x ∈ workProfiles m (jobsOf J) ∩ Set.Icc 0 (fun i => (t i : ℝ)),
      x ∈ Set.range (singleMachineProfile J : Fin m → _) ∨
        ∃ c : AcceptedGeometricBox r ℓ a B J t, x ∈ geometricBoxRegion c) :
    ApproxAdd (workProfiles m (jobsOf J))
      (Set.range (singleMachineProfile J : Fin m → _) ∪ ⋃ c, restoreGeometricBox A c '' U c)
      (Set.Icc 0 (fun i => (t i : ℝ))) (fun j => (2 * (m : ℝ) + 1) * A * epsOf ℓ * (t j : ℝ)) := by
  classical
  let W := workProfiles m (jobsOf J)
  let E (j : Fin m) := (2 * (m : ℝ) + 1) * A * epsOf ℓ * (t j : ℝ)
  have hε : 0 < epsOf ℓ := by unfold epsOf; positivity
  have ht' (j : Fin m) : 0 ≤ (t j : ℝ) := by exact_mod_cast ht j
  have hE (j : Fin m) : 0 ≤ E j :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) hε.le) (ht' j)
  have hW : W ⊆ nonneg m := by
    rintro _ ⟨σ, rfl⟩ i
    exact Finset.sum_nonneg (fun j _ => Nat.cast_nonneg (J.get j))
  have hbase : Set.range (singleMachineProfile J : Fin m → _) ⊆ W := by
    rintro _ ⟨i, rfl⟩
    exact singleMachineProfile_feasible J i
  have hBox (c : AcceptedGeometricBox r ℓ a B J t) :=
    restoreGeometricBoxApprox hJ ht hr A hA c (U c) (hU c)
  refine ⟨Set.finite_range _, hW, (Set.finite_range _).union (Set.finite_iUnion fun c => (hBox c).2.2.1), ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact hW (hbase hx)
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
      exact (hBox c).2.2.2.1 hc
  · intro x hx
    obtain h | ⟨c, hc⟩ := hcover x hx
    · exact ⟨x, Or.inl h, fun j => by specialize hE j; dsimp; linarith,
        fun j => by specialize hE j; dsimp; linarith⟩
    · obtain ⟨y, hy, hlo, hhi⟩ := (hBox c).2.2.2.2.1 x ⟨hx.1, hc⟩
      exact ⟨y, Or.inr (Set.mem_iUnion.2 ⟨c, hy⟩), hlo, hhi⟩
  · rintro x (hx | hx)
    · exact ⟨x, hbase hx, fun j => by specialize hE j; dsimp; linarith,
        fun j => by specialize hE j; dsimp; linarith⟩
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
      exact (hBox c).2.2.2.2.2 x hc

private theorem randomizedGeometricApproximation {m B ℓ a : ℕ} {J : List ℕ}
    {t : Fin m → ℚ} {r : ℚ} (hm : 0 < m) (hB : 0 < B) (hJ : JobsInRange ℓ J) (ht : ∀ i, 0 ≤ t i)
    (hr : (r : ℝ) = (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)) (A : ℝ) (hA : 0 ≤ A)
    (U : Coins → (c : AcceptedGeometricBox r ℓ a B J t) → Set (Fin c.val.1.val → ℝ))
    (small large : ℝ) (hSmall : 0 ≤ small) (hSplit : ((m * (m ^ m * B ^ m) : ℕ) : ℝ) * small ≤ large)
    (hLocal : ∀ c : AcceptedGeometricBox r ℓ a B J t,
      coinLaw {ω : Coins | ¬ ApproxAdd (partialProfiles c.val.1.val (jobsOf J)) (U ω c)
        (partialBox ℓ (fun i => rawBoxKappa r c.val i.castSucc)) (geometricBoxError A c)}
          ≤ ENNReal.ofReal small)
    (hcover : ∀ x ∈ workProfiles m (jobsOf J) ∩ Set.Icc 0 (fun i => (t i : ℝ)),
      x ∈ Set.range (singleMachineProfile J : Fin m → _) ∨
        ∃ c : AcceptedGeometricBox r ℓ a B J t, x ∈ geometricBoxRegion c) :
    coinLaw {ω : Coins | ¬ ApproxAdd (workProfiles m (jobsOf J))
      (Set.range (singleMachineProfile J : Fin m → _) ∪ ⋃ c, restoreGeometricBox A c '' U ω c)
      (Set.Icc 0 (fun i => (t i : ℝ))) (fun j => (2 * (m : ℝ) + 1) * A * epsOf ℓ * (t j : ℝ))}
      ≤ ENNReal.ofReal large := by
  classical
  let I := AcceptedGeometricBox r ℓ a B J t
  let E (c : I) := {ω : Coins | ¬ ApproxAdd (partialProfiles c.val.1.val (jobsOf J)) (U ω c)
        (partialBox ℓ (fun i => rawBoxKappa r c.val i.castSucc)) (geometricBoxError A c)}
  have hCard : Fintype.card I ≤ m * (m ^ m * B ^ m) :=
    (Fintype.card_le_of_injective (fun c : I => c.val) Subtype.val_injective).trans
      (geometricBoxChoiceBound m B hm hB)
  have hSum : (∑ _ : I, small) ≤ large := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hSmall).trans hSplit
  refine (measure_mono ?_).trans (combinedFailureBudget coinLaw E (fun _ => small) large (fun _ => hSmall) hSum hLocal)
  intro ω hω
  by_contra hGood
  apply hω
  refine assembleGeometricApproximation hJ ht hr A hA (U ω) (fun c => ?_) hcover
  by_contra hc
  exact hGood (Set.mem_iUnion.2 ⟨c, hc⟩)

private def integerPolylog (n ℓ p c : ℕ) : ℕ := ((Nat.log2 (n + 2) + 1) * (ℓ + 1) * (p + 1)) ^ c

private theorem integerPolylogComparison (n ℓ p c : ℕ) :
    polylog3 n (epsOf ℓ) (epsOf p) c ≤ (integerPolylog n ℓ p c : ℝ) ∧
      (integerPolylog n ℓ p c : ℝ) ≤ 2 ^ c * polylog3 n (epsOf ℓ) (epsOf p) c := by
  let x : ℕ := n + 2
  let A := Real.logb 2 (x : ℝ)
  let L := Nat.log2 x
  let E : ℝ := (ℓ : ℝ) + 1
  let Q : ℝ := (p : ℝ) + 1
  have hxCast : (x : ℝ) = (n : ℝ) + 2 := by simp [x]
  have hx₂ : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show (2 : ℕ) ≤ n + 2 by omega)
  have hA : 1 ≤ A := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx₂
  have hL : (L : ℝ) ≤ A := Real.log2_le_logb x
  have hupper : A ≤ (L : ℝ) + 1 := by
    have hlt : (x : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast (Nat.lt_log2_self : x < 2 ^ (L + 1))
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < x) hlt
    simpa only [A, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_add, Nat.cast_one]
      using hlog.le
  have hscale : (L : ℝ) + 1 ≤ 2 * A := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hA₀ : 0 ≤ A := by linarith
  have hL₀ : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
  have hBaseLower : A * E * Q ≤ ((L : ℝ) + 1) * E * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hupper hE) hQ
  have hBaseUpper : ((L : ℝ) + 1) * E * Q ≤ (2 * A) * E * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hE) hQ
  have hLo := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hA₀ hE) hQ) hBaseLower c
  have hHi := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hL₀ hE) hQ) hBaseUpper c
  simp only [polylog3, logAccuracy, integerPolylog, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← hxCast]
  change (A * E * Q) ^ c ≤ (((L : ℝ) + 1) * E * Q) ^ c ∧
    (((L : ℝ) + 1) * E * Q) ^ c ≤ 2 ^ c * (A * E * Q) ^ c
  refine ⟨hLo, ?_⟩
  rw [← mul_pow]
  simpa only [mul_assoc] using hHi

private theorem hostWidthCoversPolynomial {w n M k : ℕ}
    (hWidth : widthMin (k + 1) n M ≤ w) : (n + M + 2) ^ k ≤ 2 ^ (w - 1) := by
  let L := Nat.log2 (n + M + 2) + 1
  have hX : n + M + 2 < 2 ^ L := Nat.lt_log2_self
  have hL : 0 < L := by dsimp [L]; omega
  have hW : (k + 1) * L ≤ w := hWidth
  have hKL : L * k ≤ w - 1 := by
    rw [Nat.succ_mul] at hW
    simpa only [Nat.mul_comm L k] using (show k * L ≤ w - 1 by omega)
  calc
    _ ≤ (2 ^ L) ^ k := Nat.pow_le_pow_left hX.le _
    _ = 2 ^ (L * k) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hKL

private theorem completeInputMagnitude {m ℓ : ℕ} (J : List ℕ) (t : Fin m → ℚ) (q : ℚ)
    (hJ : JobsInRange ℓ J) (hNonempty : J ≠ []) :
    2 ^ ℓ ≤ maxWord (completeInput ℓ J t q) ∧ q.den ≤ maxWord (completeInput ℓ J t q) := by
  constructor
  · cases J with
    | nil => contradiction
    | cons j tail =>
      have hMember : (j : ℤ) ∈ completeInput ℓ (j :: tail) t q := by simp [completeInput]
      exact (hJ j (by simp)).1.trans (by simpa using le_maxWord_of_mem hMember)
  · have hMember : (q.den : ℤ) ∈ completeInput ℓ J t q := by simp [completeInput, ratWords]
    simpa using le_maxWord_of_mem hMember

private theorem maxWord_le_of_member_bounds (ws : List ℤ) (M : ℕ)
    (hWords : ∀ x ∈ ws, x.natAbs ≤ M) : maxWord ws ≤ M := by
  induction ws with
  | nil => simp [maxWord]
  | cons a tail ih =>
    have hA := hWords a List.mem_cons_self
    have hTail := ih (fun x hx => hWords x (List.mem_cons_of_mem _ hx))
    exact max_le_iff.2 ⟨hA, hTail⟩

private def partialWordExponent (a R D ℓ p : ℕ) : ℕ :=
  a + ℓ + p + 1 + (R + 1) * D * (ℓ + 1)

private theorem partialWordExponent_linear (a R D ℓ p : ℕ) :
    partialWordExponent a R D ℓ p ≤ (a + (R + 1) * D + 1) * (ℓ + p + 1) := by
  unfold partialWordExponent
  rw [Nat.add_mul (a + (R + 1) * D) 1 (ℓ + p + 1), Nat.add_mul a ((R + 1) * D) (ℓ + p + 1), Nat.one_mul]
  have hA : a ≤ a * (ℓ + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hR := Nat.mul_le_mul_left ((R + 1) * D) (show ℓ + 1 ≤ ℓ + p + 1 by omega)
  omega

private theorem projectedPartialWordBounds {d ℓ p a R D : ℕ} (hR : 0 < R) (J : List ℕ)
    (hJobs : JobsInRange ℓ J) (hCount : J.length ≤ a * 2 ^ ℓ)
    (digits : Fin d → ℕ) (hDigits : ∀ i, digits i ≤ D * (ℓ + 1)) :
    let κ i := consecutiveRatio R hR ^ digits i
    let E := partialWordExponent a R D ℓ p
    J.length ≤ 2 ^ E ∧ ∀ x ∈ partialInput ℓ J κ (dyadicBudgetRational p), 0 ≤ x ∧ x.natAbs ≤ 2 ^ E := by
  dsimp only
  let E := partialWordExponent a R D ℓ p
  have hExponent (k : ℕ) (hk : k ≤ E) : (2 : ℕ) ^ k ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hk
  have hCount' : J.length ≤ 2 ^ E := calc
    _ ≤ a * 2 ^ ℓ := hCount
    _ ≤ 2 ^ a * 2 ^ ℓ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (a + ℓ) := (pow_add _ _ _).symm
    _ ≤ _ := hExponent _ (by dsimp [E, partialWordExponent]; omega)
  have hJob (x : ℕ) (hx : x ∈ J) : x ≤ 2 ^ E :=
    ((hJobs x hx).2.le).trans (hExponent _ (by dsimp [E, partialWordExponent]; omega))
  have hK (i : Fin d) : (1 + R) ^ digits i ≤ 2 ^ E := calc
    _ ≤ (2 ^ (R + 1)) ^ digits i := Nat.pow_le_pow_left (by rw [Nat.add_comm 1 R]; exact Nat.lt_two_pow_self.le) _
    _ = 2 ^ ((R + 1) * digits i) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ E := hExponent _ (by
      have h := Nat.mul_le_mul_left (R + 1) (hDigits i)
      rw [← Nat.mul_assoc] at h
      dsimp [E, partialWordExponent]
      omega)
  have hCastList : (List.map (fun x : ℤ => x) (do let a ← J; pure (a : ℤ))) =
      J.map (fun x : ℕ => (x : ℤ)) := by
    rw [List.map_id']
    exact (@List.map_eq_flatMap ℕ ℤ (fun x : ℕ => (x : ℤ)) J).symm
  have hWrapped (x : ℕ) (h : x ≤ 2 ^ E) : 0 ≤ (x : ℤ) ∧ (x : ℤ).natAbs ≤ 2 ^ E :=
    ⟨Int.natCast_nonneg _, by simpa using h⟩
  refine ⟨hCount', ?_⟩
  intro x hx
  simp only [partialInput, hCastList, List.append_assoc, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · exact hWrapped ℓ (Nat.lt_two_pow_self.le.trans (hExponent _ (by dsimp [E, partialWordExponent]; omega)))
  · exact hWrapped J.length hCount'
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hWrapped j (hJob j hj)
  · obtain ⟨i, _, hx'⟩ := List.mem_flatMap.1 hx
    rw [consecutiveRatioWordPowers] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact hWrapped _ (hK i)
    · exact hWrapped _ ((Nat.pow_le_pow_left (by omega : R ≤ 1 + R) _).trans (hK i))
  · rw [dyadicBudgetRationalWords] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hWrapped 1 (Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    · exact hWrapped _ (hExponent _ (by dsimp [E, partialWordExponent]; omega))

private theorem partialWidthFromExponent {n E b v : ℕ} (ws : List ℤ)
    (hN : n ≤ 2 ^ E) (hWords : ∀ x ∈ ws, x.natAbs ≤ 2 ^ E)
    (hV : b * (E + 3) ≤ v) : widthMin b n (maxWord ws) ≤ v := by
  have hM := maxWord_le_of_member_bounds ws _ hWords
  have hp : (0 : ℕ) < 2 ^ E := by positivity
  have hX : n + maxWord ws + 2 < 2 ^ (E + 3) := by
    rw [pow_add]
    norm_num
    omega
  have hLog := (Nat.log2_lt (by omega : n + maxWord ws + 2 ≠ 0)).2 hX
  exact (Nat.mul_le_mul_left _ (by omega :
    Nat.log2 (n + maxWord ws + 2) + 1 ≤ E + 3)).trans hV

private theorem guestPrecisionPowerBound {ℓ p n M den num H N m : ℕ}
    (hNum : 0 < num) (hJobs : 2 ^ ℓ ≤ M) (hDen : den ≤ M)
    (hBoxes : N ≤ H * (ℓ + 1) ^ m) (hBudget : num * 2 ^ p ≤ 2 * (den * N)) :
    2 ^ (ℓ + p + 1) ≤ (n + M + 2) ^ (m + 2 + 4 * H) := by
  let X := n + M + 2
  have hMX : M ≤ X := by dsimp [X]; omega
  have h2X : 2 ≤ X := by dsimp [X]; omega
  have hℓ : ℓ + 1 ≤ X := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (hJobs.trans hMX)
  have hN : N ≤ H * X ^ m :=
    hBoxes.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hℓ m))
  have hPow : 2 ^ p ≤ 2 * (den * N) := (Nat.le_mul_of_pos_left _ hNum).trans hBudget
  have hPow' : 2 ^ p ≤ 2 * (X * (H * X ^ m)) :=
    hPow.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hDen.trans hMX) hN))
  have hConst : 4 * H ≤ X ^ (4 * H) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2X (4 * H))
  calc
    2 ^ (ℓ + p + 1) = 2 ^ ℓ * 2 ^ p * 2 := by rw [pow_add, pow_add, pow_one]
    _ ≤ X * (2 * (X * (H * X ^ m))) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hJobs.trans hMX) hPow')
    _ = X ^ (m + 2) * (4 * H) := by rw [pow_add]; ring
    _ ≤ X ^ (m + 2) * X ^ (4 * H) := Nat.mul_le_mul_left _ hConst
    _ = _ := by rw [← pow_add]

private theorem guestFrameFitsHost {ℓ p n M v w k f : ℕ}
    (hGuestPrecision : 2 ^ (ℓ + p + 1) ≤ (n + M + 2) ^ k)
    (hV : v ≤ f * (ℓ + p + 1)) (hWidth : widthMin (k * f + 1) n M ≤ w) :
    2 ^ v ≤ 2 ^ (w - 1) :=
  calc
    _ ≤ 2 ^ (f * (ℓ + p + 1)) := Nat.pow_le_pow_right (by decide) hV
    _ = (2 ^ (ℓ + p + 1)) ^ f := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (((n + M + 2) ^ k) ^ f) := Nat.pow_le_pow_left hGuestPrecision f
    _ = (n + M + 2) ^ (k * f) := (pow_mul _ _ _).symm
    _ ≤ _ := hostWidthCoversPolynomial hWidth

private def descendingGuestFrame (v capacity ordinal : ℕ) : ℕ :=
  (capacity + 1 - ordinal) * 2 ^ v

private theorem descendingGuestFrame_bounds {v capacity ordinal : ℕ} (h : ordinal < capacity) :
    2 * 2 ^ v ≤ descendingGuestFrame v capacity ordinal ∧
      descendingGuestFrame v capacity ordinal + 2 ^ v ≤ (capacity + 2) * 2 ^ v := by
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · unfold descendingGuestFrame
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem descendingGuestFramesSeparated {v capacity i j : ℕ} (hij : i < j) (hj : j < capacity) :
    descendingGuestFrame v capacity j + 2 ^ v ≤ descendingGuestFrame v capacity i := by
  unfold descendingGuestFrame
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem allGuestFramesFitHost {ℓ p n M v w k f e capacity : ℕ}
    (hGuestPrecision : 2 ^ (ℓ + p + 1) ≤ (n + M + 2) ^ k)
    (hV : v ≤ f * (ℓ + p + 1)) (hCapacity : capacity + 2 ≤ (n + M + 2) ^ e)
    (hWidth : widthMin (k * f + e + 1) n M ≤ w) :
    (capacity + 2) * 2 ^ v ≤ 2 ^ (w - 1) := by
  let X := n + M + 2
  have hPage : 2 ^ v ≤ X ^ (k * f) := calc
    _ ≤ 2 ^ (f * (ℓ + p + 1)) := Nat.pow_le_pow_right (by decide) hV
    _ = (2 ^ (ℓ + p + 1)) ^ f := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (X ^ k) ^ f := Nat.pow_le_pow_left hGuestPrecision f
    _ = X ^ (k * f) := (pow_mul _ _ _).symm
  calc
    _ ≤ X ^ e * X ^ (k * f) := Nat.mul_le_mul hCapacity hPage
    _ = X ^ (k * f + e) := by rw [pow_add, Nat.mul_comm]
    _ ≤ _ := hostWidthCoversPolynomial hWidth

private def partialIntegerClock (n d ℓ p C c : ℕ) : ℕ :=
  C * (n + (2 ^ ℓ) ^ d) * integerPolylog n ℓ p c + 1

private def partialIntegerOutputBound (n d ℓ p C c : ℕ) : ℕ :=
  C * (2 ^ ℓ) ^ d * integerPolylog n ℓ p c

private theorem integerPolylog_monoExponent (n ℓ p : ℕ) {c c' : ℕ} (h : c ≤ c') :
    integerPolylog n ℓ p c ≤ integerPolylog n ℓ p c' := by
  unfold integerPolylog
  exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) h

private theorem integerPolylogWordBound (n ℓ p c a : ℕ) (hLen : n ≤ a * 2 ^ ℓ) :
    integerPolylog n ℓ p c ≤ 2 ^ ((a + 3 + 2 * ℓ + p) * c) := by
  have hPow : 0 < (2 : ℕ) ^ ℓ := by positivity
  have hPlus : 3 ≤ 3 * (2 : ℕ) ^ ℓ := Nat.le_mul_of_pos_right _ hPow
  have hn : Nat.log2 (n + 2) + 1 ≤ (a + 3) * 2 ^ ℓ := calc
    _ ≤ n + 3 := by have h := Nat.log2_le_self (n + 2); omega
    _ ≤ _ := by rw [Nat.add_mul]; omega
  have hN : Nat.log2 (n + 2) + 1 ≤ 2 ^ (a + 3 + ℓ) := by
    rw [pow_add]
    exact hn.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hℓ : ℓ + 1 ≤ 2 ^ ℓ := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hp : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hBase : (Nat.log2 (n + 2) + 1) * (ℓ + 1) * (p + 1) ≤ 2 ^ (a + 3 + 2 * ℓ + p) := calc
    _ ≤ 2 ^ (a + 3 + ℓ) * 2 ^ ℓ * 2 ^ p := Nat.mul_le_mul (Nat.mul_le_mul hN hℓ) hp
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
  unfold integerPolylog
  rw [pow_mul]
  exact Nat.pow_le_pow_left hBase _

private theorem sumOfBinaryBounds {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x + y + 1 ≤ 2 ^ (a + b + 2) := by
  have hX : x ≤ 2 ^ (a + b) := hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hY : y ≤ 2 ^ (a + b) := hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hP : 0 < (2 : ℕ) ^ (a + b) := by positivity
  rw [pow_add]
  norm_num
  omega

private theorem partialIntegerClockWordBound (n d ℓ p C c a : ℕ) (hLen : n ≤ a * 2 ^ ℓ) :
    partialIntegerClock n d ℓ p C c ≤
      2 ^ (C + (a + ℓ + ℓ * d + 2) + (a + 3 + 2 * ℓ + p) * c + 1) := by
  have hn : n ≤ 2 ^ (a + ℓ) := by
    rw [pow_add]
    exact hLen.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hd : (2 ^ ℓ : ℕ) ^ d ≤ 2 ^ (ℓ * d) := by rw [pow_mul]
  have hSum : n + (2 ^ ℓ) ^ d ≤ 2 ^ (a + ℓ + ℓ * d + 2) :=
    (Nat.le_succ _).trans (sumOfBinaryBounds hn hd)
  have hP := integerPolylogWordBound n ℓ p c a hLen
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  let E := C + (a + ℓ + ℓ * d + 2) + (a + 3 + 2 * ℓ + p) * c
  have hProd : C * (n + (2 ^ ℓ) ^ d) * integerPolylog n ℓ p c ≤ 2 ^ E := calc
    _ ≤ 2 ^ C * 2 ^ (a + ℓ + ℓ * d + 2) * 2 ^ ((a + 3 + 2 * ℓ + p) * c) :=
      Nat.mul_le_mul (Nat.mul_le_mul hC hSum) hP
    _ = _ := by simp only [E, pow_add]
  have hp : (0 : ℕ) < 2 ^ E := by positivity
  change C * (n + (2 ^ ℓ) ^ d) * integerPolylog n ℓ p c + 1 ≤ 2 ^ (E + 1)
  rw [pow_succ]
  omega

private theorem binaryAffinePrecisionBound (A B C ℓ p : ℕ) :
    A + B * ℓ + C * p ≤ (A + B + C) * (ℓ + p + 1) := by
  rw [Nat.add_mul (A + B) C, Nat.add_mul A B]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))

private def clockWordExponent (d ℓ p C c a : ℕ) : ℕ :=
  C + (a + ℓ + ℓ * d + 2) + (a + 3 + 2 * ℓ + p) * c + 1

private theorem clockWordExponentLinear (d ℓ p C c a : ℕ) :
    clockWordExponent d ℓ p C c a ≤
      (C + a + 3 + (a + 3) * c + (1 + d + 2 * c) + c) * (ℓ + p + 1) := by
  unfold clockWordExponent
  rw [show C + (a + ℓ + ℓ * d + 2) + (a + 3 + 2 * ℓ + p) * c + 1 =
    (C + a + 3 + (a + 3) * c) + (1 + d + 2 * c) * ℓ + c * p by ring]
  exact binaryAffinePrecisionBound _ _ _ _ _

private theorem guestWordsForAllRows {m n ℓ p C c a H N : ℕ} (hLen : n ≤ a * 2 ^ ℓ)
    (hBoxes : N ≤ H * (ℓ + 1) ^ m) :
    let R := partialIntegerClock n (m - 1) ℓ p C c
    2 * m * (m + N * R) + 2 ≤ 2 ^ (3 * m + H + ℓ * m + clockWordExponent (m - 1) ℓ p C c a + 4) := by
  dsimp only
  let R := partialIntegerClock n (m - 1) ℓ p C c
  let E := clockWordExponent (m - 1) ℓ p C c a
  have hR : R ≤ 2 ^ E := partialIntegerClockWordBound n (m - 1) ℓ p C c a hLen
  have hN : N ≤ 2 ^ (H + ℓ * m) := calc
    _ ≤ H * (ℓ + 1) ^ m := hBoxes
    _ ≤ 2 ^ H * (2 ^ ℓ) ^ m := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)
    _ = _ := by rw [pow_add, pow_mul]
  have hProduct : N * R ≤ 2 ^ (H + ℓ * m + E) := by
    rw [pow_add]
    exact Nat.mul_le_mul hN hR
  have hTotal : m + N * R ≤ 2 ^ (m + (H + ℓ * m + E) + 2) :=
    (Nat.le_succ _).trans (sumOfBinaryBounds Nat.lt_two_pow_self.le hProduct)
  let L := 2 * m + (m + (H + ℓ * m + E) + 2)
  have hWords : 2 * m * (m + N * R) ≤ 2 ^ L := by
    rw [show L = 2 * m + (m + (H + ℓ * m + E) + 2) from rfl, pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hTotal
  have hP : (0 : ℕ) < 2 ^ L := by positivity
  have hSum : 2 * m * (m + N * R) + 2 ≤ 2 ^ (L + 2) := by
    rw [pow_add]
    norm_num
    omega
  convert hSum using 2
  dsimp [L, E, R]
  omega

private theorem partialIntegerOutput_le_clock (n d ℓ p C c : ℕ) :
    partialIntegerOutputBound n d ℓ p C c ≤ partialIntegerClock n d ℓ p C c := by
  unfold partialIntegerOutputBound partialIntegerClock
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).trans (Nat.le_succ _)

private theorem partialIntegerClock_mono (n ℓ p : ℕ) {d d' C C' c c' : ℕ}
    (hd : d ≤ d') (hC : C ≤ C') (hc : c ≤ c') :
    partialIntegerClock n d ℓ p C c ≤ partialIntegerClock n d' ℓ p C' c' := by
  have hPower : (2 ^ ℓ : ℕ) ^ d ≤ (2 ^ ℓ : ℕ) ^ d' := Nat.pow_le_pow_right (by positivity) hd
  exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.add_le_add_left hPower n))
    (integerPolylog_monoExponent n ℓ p hc))

private theorem geometricDriverPolylogBudget (n ℓ p c m H N : ℕ) (hN : 0 < N) (hH : 0 < H)
    (hcount : N ≤ H * (ℓ + 1) ^ m) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hSplit : q / (2 * (N : ℝ)) ≤ epsOf p) :
    (N : ℝ) * (integerPolylog n ℓ p c : ℝ) ≤
      ((H : ℝ) * 2 ^ c * ((H : ℝ) + m + 2) ^ c) * polylog3 n (epsOf ℓ) q (m + 2 * c) := by
  let L := Real.logb 2 (↑n + 2) * ((ℓ : ℝ) + 1) * Real.logb 2 (2 / q)
  have hε : 0 < epsOf p := by unfold epsOf; positivity
  have hε₁ : epsOf p ≤ 1 := by
    unfold epsOf
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hN₁ : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hQ₁ : (1 : ℝ) ≤ Real.logb 2 (2 / q) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hq).2 (by linarith))
  have hLE : (ℓ : ℝ) + 1 ≤ L := by
    dsimp [L]
    have h := mul_le_mul_of_nonneg_right hN₁ (show (0 : ℝ) ≤ (ℓ : ℝ) + 1 by positivity)
    rw [one_mul] at h
    calc
      _ ≤ _ := h
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hN₁) (by positivity)) hQ₁
  have hL : 0 ≤ L := (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1).trans hLE
  have hC : 0 ≤ ((H : ℝ) + m + 2) ^ c := by positivity
  have hNReal : (N : ℝ) ≤ (H : ℝ) * (((ℓ : ℝ) + 1) ^ m) := by exact_mod_cast hcount
  have hB := polylogAfterBudgetSplit n ℓ c m H N hN hH hcount hq hq₁ hε hε₁ hSplit
  have hA := (integerPolylogComparison n ℓ p c).2.trans
    (mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 ^ c))
  have hP (k : ℕ) : polylog3 n (epsOf ℓ) q k = L ^ k := by simp [polylog3, logAccuracy, L]
  rw [hP] at hA ⊢
  calc
    _ ≤ ((H : ℝ) * (((ℓ : ℝ) + 1) ^ m)) * (2 ^ c * (((H : ℝ) + m + 2) ^ c * L ^ (2 * c))) :=
      mul_le_mul hNReal hA (by positivity) (by positivity)
    _ ≤ ((H : ℝ) * L ^ m) * (2 ^ c * (((H : ℝ) + m + 2) ^ c * L ^ (2 * c))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hLE m) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg hC (pow_nonneg hL _)))
    _ = _ := by rw [pow_add]; ring

private theorem fixedPartialRun {d : ℕ} (P : List Instr) (C c ℓ p v : ℕ) (J : List ℕ)
    (κ : Fin d → ℚ) (hκ : ∀ i, 0 ≤ κ i)
    (T : ℝ) (hT : T = C * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) *
      polylog3 J.length (epsOf ℓ) (epsOf p) c)
    (hRun : ∀ ω : Coins, ∃ mem, runFor P v (partialInput ℓ J κ (dyadicBudgetRational p)) T ω = some mem ∧
      (outCount mem : ℝ) ≤ C * (1 / epsOf ℓ) ^ d * polylog3 J.length (epsOf ℓ) (epsOf p) c)
    (hSuccess : FailsAtMost P v (partialInput ℓ J κ (dyadicBudgetRational p)) T
      (fun mem => ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
        (fun i => C * (κ i : ℝ) * polylog3 J.length (epsOf ℓ) (epsOf p) c)) (epsOf p)) :
    let fuel := partialIntegerClock J.length d ℓ p C c
    let cap := partialIntegerOutputBound J.length d ℓ p C c
    let input := loadWords v (partialInput ℓ J κ (dyadicBudgetRational p))
    (∀ ω : Coins, ∃ mem, exec P ω fuel 0 0 input = some mem ∧ outCount mem ≤ cap) ∧
    coinLaw {ω : Coins | ¬ ∃ mem, exec P ω fuel 0 0 input = some mem ∧
      ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
        (fun i => C * (integerPolylog J.length ℓ p c : ℝ) * (κ i : ℝ))}
        ≤ ENNReal.ofReal (epsOf p) := by
  dsimp only
  let A := integerPolylog J.length ℓ p c
  let Q := polylog3 J.length (epsOf ℓ) (epsOf p) c
  have hA : Q ≤ (A : ℝ) := (integerPolylogComparison J.length ℓ p c).1
  have hB : (1 / epsOf ℓ) ^ d = (((2 ^ ℓ) ^ d : ℕ) : ℝ) := by simp [epsOf]
  have hTf : T ≤ (partialIntegerClock J.length d ℓ p C c : ℝ) := by
    simp only [hT, partialIntegerClock, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hB]
    have h := mul_le_mul_of_nonneg_left hA
      (show (0 : ℝ) ≤ C * ((J.length : ℝ) + (((2 ^ ℓ) ^ d : ℕ) : ℝ)) by positivity)
    linarith
  have hf : ⌊T⌋₊ ≤ partialIntegerClock J.length d ℓ p C c := Nat.floor_le_of_le hTf
  have hExtend (ω : Coins) (mem : ℤ → BitVec v)
      (h : runFor P v (partialInput ℓ J κ (dyadicBudgetRational p)) T ω = some mem) :
      exec P ω (partialIntegerClock J.length d ℓ p C c) 0 0
        (loadWords v (partialInput ℓ J κ (dyadicBudgetRational p))) = some mem := by
    rw [← Nat.add_sub_of_le hf]
    exact moreFuel P ω ⌊T⌋₊ _ 0 0 _ _ h
  constructor
  · intro ω
    obtain ⟨mem, hmem, hcount⟩ := hRun ω
    have hCap : (outCount mem : ℝ) ≤ (partialIntegerOutputBound J.length d ℓ p C c : ℝ) := by
      simp only [partialIntegerOutputBound, Nat.cast_mul]
      exact hcount.trans (by rw [hB]; exact mul_le_mul_of_nonneg_left hA (by positivity))
    exact ⟨mem, hExtend ω mem hmem, by exact_mod_cast hCap⟩
  · refine (measure_mono ?_).trans hSuccess
    intro ω hω hGood
    obtain ⟨mem, hmem, happ⟩ := hGood
    refine hω ⟨mem, hExtend ω mem hmem, enlargeApproximationError happ ?_⟩
    intro i
    have hκ' : 0 ≤ (κ i : ℝ) := by exact_mod_cast hκ i
    change (C : ℝ) * (κ i : ℝ) * Q ≤ C * (A : ℝ) * (κ i : ℝ)
    calc
      _ ≤ C * (κ i : ℝ) * (A : ℝ) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (Nat.cast_nonneg C) hκ')
      _ = _ := by ring

private def directCopiesCode (zero : ℤ) (source : ℤ → ℤ) (addresses : List ℤ) : List Instr :=
  addresses.map fun j => .add j (source j) zero

private theorem throughDirectCopies {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (zero : ℤ) (source : ℤ → ℤ) (addresses : List ℤ)
    (hz : s.memory zero = 0) (hZeroOutside : zero ∉ addresses)
    (hSourceOutside : ∀ j ∈ addresses, source j ∉ addresses)
    (hCode : CodeAt P s.pc (directCopiesCode zero source addresses)) :
    RunsThrough P ω addresses.length s ⟨s.pc + addresses.length, s.coin,
      fun j => if j ∈ addresses then s.memory (source j) else s.memory j⟩ := by
  induction addresses generalizing s with
  | nil => simp [RunsThrough]
  | cons a tail ih =>
    obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc
      ([.add a (source a) zero] ++ directCopiesCode zero source tail) from hCode).split
    have hHead' : P.getD s.pc Instr.halt = .add a (source a) zero := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hHead 0 Nat.zero_lt_one
    have hAdd : s.memory (source a) + s.memory zero = s.memory (source a) := by
      rw [hz]
      exact BitVec.add_zero _
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => if j = a then s.memory (source a) else s.memory j⟩
    have hMid : RunsThrough P ω 1 s mid := throughMachineStep (by
      simp only [machineStep, hHead', hAdd, mid])
    have hZne : zero ≠ a := fun h => hZeroOutside (List.mem_cons.2 (Or.inl h))
    have hZeroTail : zero ∉ tail := fun h => hZeroOutside (List.mem_cons_of_mem _ h)
    have hZmid : mid.memory zero = 0 := by simp [mid, hZne, hz]
    have hSrcTail : ∀ j ∈ tail, source j ∉ tail := by
      intro j hj h
      exact hSourceOutside j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ h)
    have hTail' : CodeAt P mid.pc (directCopiesCode zero source tail) := hTail
    have hRun := hMid.trans (ih mid hZmid hZeroTail hSrcTail hTail')
    have hMem : (fun j => if j ∈ tail then mid.memory (source j) else mid.memory j) =
        (fun j => if j ∈ a :: tail then s.memory (source j) else s.memory j) := by
      funext j
      by_cases hj : j ∈ tail
      · have hs : source j ≠ a := fun h =>
          hSourceOutside j (List.mem_cons_of_mem _ hj) (List.mem_cons.2 (Or.inl h))
        simp [mid, hj, hs]
      · by_cases hja : j = a
        · subst j
          simp [mid, hj]
        · simp [mid, hj, hja]
    simp only [List.length_cons]
    simpa only [mid, Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_comm tail.length 1, hMem] using hRun

private def copyRegisterPairCode (first second src₀ src₁ : ℤ) : List Instr :=
  directCopiesCode (-28) (fun j => if j = first then src₀ else src₁) [first, second]

private theorem throughCopyRegisterPair {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (first second src₀ src₁ : ℤ) (hDistinct : first ≠ second)
    (hDst₀ : first ≠ -28) (hDst₁ : second ≠ -28)
    (hSrc₀ : src₀ ≠ first ∧ src₀ ≠ second) (hSrc₁ : src₁ ≠ first ∧ src₁ ≠ second)
    (hZero : s.memory (-28) = 0) (hCode : CodeAt P s.pc (copyRegisterPairCode first second src₀ src₁)) :
    ∃ t, RunsThrough P ω 2 s t ∧ t.pc = s.pc + 2 ∧ t.coin = s.coin ∧
      t.memory first = s.memory src₀ ∧ t.memory second = s.memory src₁ ∧
      ∀ j : ℤ, j ≠ first → j ≠ second → t.memory j = s.memory j := by
  let source (j : ℤ) := if j = first then src₀ else src₁
  have hSrc : ∀ j ∈ [first, second], source j ∉ [first, second] := by
    intro j _
    by_cases h : j = first
    · simp [source, h, hSrc₀.1, hSrc₀.2]
    · simp [source, h, hSrc₁.1, hSrc₁.2]
  let t : ExecutionPoint w := ⟨s.pc + 2, s.coin, fun j =>
    if j ∈ [first, second] then s.memory (source j) else s.memory j⟩
  have hRun : RunsThrough P ω 2 s t := throughDirectCopies P ω s (-28) source [first, second]
    hZero (by simp [hDst₀.symm, hDst₁.symm]) hSrc hCode
  refine ⟨t, hRun, rfl, rfl, ?_, ?_, ?_⟩
  · simp [t, source]
  · simp [t, source, hDistinct.symm]
  · intro j h₁ h₂
    simp [t, h₁, h₂]

private def addRationalPair (x y : RationalWords) : RationalWords :=
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

private theorem mul_lt_binaryBound {x y a b : ℕ} (h₀ : x < 2 ^ a) (h₁ : y < 2 ^ b) :
    x * y < 2 ^ (a + b) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right y h₀.le).trans_lt (Nat.mul_lt_mul_of_pos_left h₁ (by positivity))

private theorem addRationalPairBound {x y : RationalWords} {a b : ℕ}
    (h₀ : x.1 < 2 ^ a ∧ x.2 < 2 ^ a) (h₁ : y.1 < 2 ^ b ∧ y.2 < 2 ^ b) :
    (addRationalPair x y).1 < 2 ^ (a + b + 1) ∧ (addRationalPair x y).2 < 2 ^ (a + b + 1) := by
  have hLeft := mul_lt_binaryBound h₀.1 h₁.2
  have hRight := mul_lt_binaryBound h₁.1 h₀.2
  rw [Nat.add_comm b a] at hRight
  have hDen := mul_lt_binaryBound h₀.2 h₁.2
  unfold addRationalPair
  rw [pow_succ]
  omega

private theorem foldAddRationalPairBound (terms : List RationalWords) (seed : RationalWords) {a b : ℕ}
    (hSeed : seed.1 < 2 ^ a ∧ seed.2 < 2 ^ a) (hTerms : ∀ word ∈ terms, word.1 < 2 ^ b ∧ word.2 < 2 ^ b) :
    (terms.foldl addRationalPair seed).1 < 2 ^ (a + (b + 1) * terms.length) ∧
      (terms.foldl addRationalPair seed).2 < 2 ^ (a + (b + 1) * terms.length) := by
  induction terms generalizing seed a with
  | nil => simpa using hSeed
  | cons x terms ih =>
    have h := ih (addRationalPair seed x) (addRationalPairBound hSeed (hTerms x List.mem_cons_self))
      (fun word hw => hTerms word (List.mem_cons_of_mem x hw))
    rw [show a + b + 1 + (b + 1) * terms.length = a + (b + 1) * (x :: terms).length by
      simp only [List.length_cons, Nat.mul_succ]; omega] at h
    exact h

private def addPlacedFractionCode (accumulator input : ℤ × ℤ) : List Instr :=
  copyRegisterPairCode (-20) (-21) accumulator.1 accumulator.2 ++
    copyRegisterPairCode (-22) (-23) input.1 input.2 ++
    addRationalWordsCode ++ copyRegisterPairCode accumulator.1 accumulator.2 (-26) (-27)

private theorem throughAddPlacedFraction {w : ℕ} (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (accumulator input : ℤ × ℤ) (a x : RationalWords)
    (hAcc : accumulator.1 ≠ accumulator.2)
    (hDeep : ∀ j ∈ [accumulator.1, accumulator.2, input.1, input.2], j < -31)
    (ha₀ : s.memory accumulator.1 = BitVec.ofNat w a.1) (ha₁ : s.memory accumulator.2 = BitVec.ofNat w a.2)
    (hx₀ : s.memory input.1 = BitVec.ofNat w x.1) (hx₁ : s.memory input.2 = BitVec.ofNat w x.2)
    (hZero : s.memory (-28) = 0) (hCode : CodeAt P s.pc (addPlacedFractionCode accumulator input)) :
    ∃ t, RunsThrough P ω 10 s t ∧ t.pc = s.pc + 10 ∧ t.coin = s.coin ∧
      t.memory accumulator.1 = BitVec.ofNat w (addRationalPair a x).1 ∧
      t.memory accumulator.2 = BitVec.ofNat w (addRationalPair a x).2 ∧
      ∀ j : ℤ, (j < -27 ∨ -20 < j) → j ≠ accumulator.1 → j ≠ accumulator.2 → t.memory j = s.memory j := by
  have haD₀ := hDeep accumulator.1 List.mem_cons_self
  have haD₁ := hDeep accumulator.2 (by simp)
  have hxD₀ := hDeep input.1 (by simp)
  have hxD₁ := hDeep input.2 (by simp)
  let aCode := copyRegisterPairCode (-20) (-21) accumulator.1 accumulator.2
  let xCode := copyRegisterPairCode (-22) (-23) input.1 input.2
  let sCode := copyRegisterPairCode accumulator.1 accumulator.2 (-26) (-27)
  obtain ⟨hAccCode, hTail⟩ := (show CodeAt P s.pc (aCode ++ (xCode ++ (addRationalWordsCode ++ sCode))) from hCode).split
  obtain ⟨hInput, hLast⟩ := hTail.split
  obtain ⟨hAdd, hSave⟩ := hLast.split
  obtain ⟨b, hBRun, hBPc, hBCoin, hBa₀, hBa₁, hBKeep⟩ :=
    throughCopyRegisterPair P ω s (-20) (-21) accumulator.1 accumulator.2 (by decide) (by decide) (by decide)
      (by omega) (by omega) hZero hAccCode
  have hInput' : CodeAt P b.pc xCode := by rw [hBPc]; exact hInput
  have hZero' : b.memory (-28) = 0 := (hBKeep _ (by decide) (by decide)).trans hZero
  obtain ⟨c, hCRun, hCPc, hCCoin, hCx₀, hCx₁, hCKeep⟩ :=
    throughCopyRegisterPair P ω b (-22) (-23) input.1 input.2 (by decide) (by decide) (by decide)
      (by omega) (by omega) hZero' hInput'
  have hAdd' : CodeAt P c.pc addRationalWordsCode := by rw [hCPc, hBPc]; exact hAdd
  have hh₀ : c.memory (-20) = BitVec.ofNat w a.1 :=
    (hCKeep _ (by decide) (by decide)).trans (hBa₀.trans ha₀)
  have hh₁ : c.memory (-21) = BitVec.ofNat w a.2 :=
    (hCKeep _ (by decide) (by decide)).trans (hBa₁.trans ha₁)
  have hh₂ : c.memory (-22) = BitVec.ofNat w x.1 := hCx₀.trans ((hBKeep _ (by omega) (by omega)).trans hx₀)
  have hh₃ : c.memory (-23) = BitVec.ofNat w x.2 := hCx₁.trans ((hBKeep _ (by omega) (by omega)).trans hx₁)
  obtain ⟨u, hURun, hUPc, hUCoin, hNum, hDen, hUKeep⟩ :=
    throughAddRationalWords P ω c a.1 a.2 x.1 x.2 hAdd' hh₀ hh₁ hh₂ hh₃
  have hSave' : CodeAt P u.pc sCode := by rw [hUPc, hCPc, hBPc]; exact hSave
  have hZero'' : u.memory (-28) = 0 := by
    rw [hUKeep _ (by decide) (by decide) (by decide) (by decide), hCKeep _ (by decide) (by decide)]
    exact hZero'
  obtain ⟨t, hTRun, hTPc, hTCoin, hTNum, hTDen, hTKeep⟩ :=
    throughCopyRegisterPair P ω u accumulator.1 accumulator.2 (-26) (-27) hAcc
      (by omega) (by omega) (by omega) (by omega) hZero'' hSave'
  refine ⟨t, ((hBRun.trans hCRun).trans hURun).trans hTRun, ?_, hTCoin.trans (hUCoin.trans (hCCoin.trans hBCoin)),
    hTNum.trans hNum, hTDen.trans hDen, ?_⟩
  · rw [hTPc, hUPc, hCPc, hBPc]
  · intro j hj hn hd
    have h₂₀ : j ≠ -20 := by rcases hj with h | h <;> omega
    have h₂₁ : j ≠ -21 := by rcases hj with h | h <;> omega
    have h₂₂ : j ≠ -22 := by rcases hj with h | h <;> omega
    have h₂₃ : j ≠ -23 := by rcases hj with h | h <;> omega
    have h₂₄ : j ≠ -24 := by rcases hj with h | h <;> omega
    have h₂₅ : j ≠ -25 := by rcases hj with h | h <;> omega
    have h₂₆ : j ≠ -26 := by rcases hj with h | h <;> omega
    have h₂₇ : j ≠ -27 := by rcases hj with h | h <;> omega
    rw [hTKeep j hn hd, hUKeep j h₂₄ h₂₅ h₂₆ h₂₇, hCKeep j h₂₂ h₂₃, hBKeep j h₂₀ h₂₁]

private def flattenedRegisterPairs (pairs : List (ℤ × ℤ)) : List ℤ :=
  pairs.flatMap fun p => [p.1, p.2]

private def fractionRegisterValues {w : ℕ} (mem : ℤ → BitVec w) (reg : ℤ × ℤ) (value : RationalWords) : Prop :=
  mem reg.1 = BitVec.ofNat w value.1 ∧ mem reg.2 = BitVec.ofNat w value.2

private def sumPlacedFractionsCode (accumulator : ℤ × ℤ) (inputs : List (ℤ × ℤ)) : List Instr :=
  inputs.flatMap (addPlacedFractionCode accumulator)

private theorem sumPlacedFractionsCode_length (accumulator : ℤ × ℤ) (inputs : List (ℤ × ℤ)) :
    (sumPlacedFractionsCode accumulator inputs).length = 10 * inputs.length := by
  induction inputs with
  | nil => rfl
  | cons p tail ih =>
    change (addPlacedFractionCode accumulator p ++ sumPlacedFractionsCode accumulator tail).length =
      10 * (p :: tail).length
    have h : (addPlacedFractionCode accumulator p).length = 10 := rfl
    simp only [List.length_append, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem throughSumPlacedFractions {w : ℕ} (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (accumulator : ℤ × ℤ) (inputs : List (ℤ × ℤ))
    (initial : RationalWords) (values : List RationalWords)
    (hAcc : accumulator.1 ≠ accumulator.2) (hAcc₀ : accumulator.1 < -31) (hAcc₁ : accumulator.2 < -31)
    (hDeep : ∀ j ∈ flattenedRegisterPairs inputs, j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2)
    (hInitial : fractionRegisterValues s.memory accumulator initial)
    (hInputs : List.Forall₂ (fractionRegisterValues s.memory) inputs values)
    (hZero : s.memory (-28) = 0) (hCode : CodeAt P s.pc (sumPlacedFractionsCode accumulator inputs)) :
    ∃ t, RunsThrough P ω (10 * inputs.length) s t ∧ t.pc = s.pc + 10 * inputs.length ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory accumulator (values.foldl addRationalPair initial) ∧
      ∀ j : ℤ, (j < -27 ∨ -20 < j) → j ≠ accumulator.1 → j ≠ accumulator.2 → t.memory j = s.memory j := by
  induction inputs generalizing s initial values with
  | nil =>
    cases hInputs
    exact ⟨s, by simp [RunsThrough], by simp, rfl, hInitial, fun _ _ _ _ => rfl⟩
  | cons pair tail ih =>
    cases values with
    | nil => cases hInputs
    | cons x rest =>
      obtain ⟨hX, hRestValues⟩ : fractionRegisterValues s.memory pair x ∧
          List.Forall₂ (fractionRegisterValues s.memory) tail rest := by
        cases hInputs with
        | cons h₀ h₁ => exact ⟨h₀, h₁⟩
      obtain ⟨hFirst, hRest⟩ := (show CodeAt P s.pc (addPlacedFractionCode accumulator pair ++
        sumPlacedFractionsCode accumulator tail) from hCode).split
      have hPair₀ := hDeep pair.1 (show pair.1 ∈ pair.1 :: pair.2 :: flattenedRegisterPairs tail from List.mem_cons_self)
      have hPair₁ := hDeep pair.2 (show pair.2 ∈ pair.1 :: pair.2 :: flattenedRegisterPairs tail from
        List.mem_cons_of_mem _ List.mem_cons_self)
      have hTemps : ∀ j ∈ [accumulator.1, accumulator.2, pair.1, pair.2], j < -31 := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact hAcc₀
        · exact hAcc₁
        · exact hPair₀.1
        · exact hPair₁.1
      obtain ⟨mid, hRun, hPc, hCoin, hNum, hDen, hKeep⟩ := throughAddPlacedFraction P ω s accumulator pair initial x
        hAcc hTemps hInitial.1 hInitial.2 hX.1 hX.2 hZero hFirst
      have hDeep' (j : ℤ) (hj : j ∈ flattenedRegisterPairs tail) :=
        hDeep j (show j ∈ pair.1 :: pair.2 :: flattenedRegisterPairs tail from
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
      have hRestInput : List.Forall₂ (fractionRegisterValues mid.memory) tail rest := by
        refine List.forall₂_iff_get.2 ⟨hRestValues.length_eq, fun i hi hr => ?_⟩
        have hMem := hRestValues.get hi hr
        let r := tail.get ⟨i, hi⟩
        have hr' : r ∈ tail := List.getElem_mem hi
        have hR₀ := hDeep' r.1 (List.mem_flatMap.2 ⟨r, hr', List.mem_cons_self⟩)
        have hR₁ := hDeep' r.2 (List.mem_flatMap.2 ⟨r, hr', by simp⟩)
        have hR := hKeep r.1 (Or.inl (by have h := hR₀.1; omega)) hR₀.2.1 hR₀.2.2
        have hS := hKeep r.2 (Or.inl (by have h := hR₁.1; omega)) hR₁.2.1 hR₁.2.2
        exact ⟨hR.trans hMem.1, hS.trans hMem.2⟩
      have hTail' : CodeAt P mid.pc (sumPlacedFractionsCode accumulator tail) := by rw [hPc]; exact hRest
      obtain ⟨t, hT, hTPc, hTCoin, hTVal, hTKeep⟩ := ih mid (addRationalPair initial x) rest
        hDeep' ⟨hNum, hDen⟩ hRestInput
        ((hKeep (-28) (Or.inl (by decide)) (by omega) (by omega)).trans hZero) hTail'
      refine ⟨t, ?_, ?_, hTCoin.trans hCoin, hTVal, ?_⟩
      · simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm] using hRun.trans hT
      · simp only [hTPc, hPc, List.length_cons, Nat.mul_succ]
        omega
      · intro j hj h0 h1
        exact (hTKeep j hj h0 h1).trans (hKeep j hj h0 h1)

private theorem addPlacedFractionsValue (initial : RationalWords) (values : List RationalWords)
    (hStart : 0 < initial.2) (hValues : ∀ v ∈ values, 0 < v.2) :
    rationalWordsValue (values.foldl addRationalPair initial) = rationalWordsValue initial + (values.map rationalWordsValue).sum ∧
      0 < (values.foldl addRationalPair initial).2 := by
  induction values generalizing initial with
  | nil => simpa using hStart
  | cons v tail ih =>
    have hv := hValues v List.mem_cons_self
    obtain ⟨hVal, hDen⟩ := ih (addRationalPair initial v) (Nat.mul_pos hStart hv)
      (fun a ha => hValues a (List.mem_cons_of_mem _ ha))
    refine ⟨?_, hDen⟩
    rw [List.foldl_cons, hVal, List.map_cons, List.sum_cons]
    change ((initial.1 * v.2 + v.1 * initial.2 : ℕ) : ℝ) / ((initial.2 * v.2 : ℕ) : ℝ) + _ = _
    rw [addUnsignedRationals _ _ _ _ hStart hv, add_assoc]
    rfl

private def compareScaledFractionsCode (reject : ℕ) (scale : ℤ) (target input : ℤ × ℤ) : List Instr :=
  copyRegisterPairCode (-20) (-21) target.1 target.2 ++ copyRegisterPairCode (-22) (-23) input.1 input.2 ++
    [.mul (-22) (-22) scale] ++ rejectSmallRationalCode reject

private theorem throughCompareScaledFractions {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (scale : ℤ) (target input : ℤ × ℤ)
    (multiplier : ℕ) (t x : RationalWords)
    (hDeep : ∀ j ∈ [scale, target.1, target.2, input.1, input.2], j < -31)
    (hLeft : t.1 * x.2 < 2 ^ (w - 1)) (hRight : (x.1 * multiplier) * t.2 < 2 ^ (w - 1))
    (hTargetDen : 0 < t.2) (hInputDen : 0 < x.2)
    (ht₀ : s.memory target.1 = BitVec.ofNat w t.1) (ht₁ : s.memory target.2 = BitVec.ofNat w t.2)
    (hx₀ : s.memory input.1 = BitVec.ofNat w x.1) (hx₁ : s.memory input.2 = BitVec.ofNat w x.2)
    (hS : s.memory scale = BitVec.ofNat w multiplier) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (compareScaledFractionsCode reject scale target input)) :
    ∃ out, RunsThrough P ω 10 s out ∧ out.coin = s.coin ∧
      out.pc = (if rationalWordsValue t < (multiplier : ℝ) * rationalWordsValue x then reject else s.pc + 10) ∧
      ∀ j : ℤ, (j < -27 ∨ -20 < j) → out.memory j = s.memory j := by
  have hsD := hDeep scale List.mem_cons_self
  have htD₀ := hDeep target.1 (by simp)
  have htD₁ := hDeep target.2 (by simp)
  have hxD₀ := hDeep input.1 (by simp)
  have hxD₁ := hDeep input.2 (by simp)
  let tCode := copyRegisterPairCode (-20) (-21) target.1 target.2
  let xCode := copyRegisterPairCode (-22) (-23) input.1 input.2
  obtain ⟨hTarget, hTail⟩ := (show CodeAt P s.pc
    (tCode ++ (xCode ++ ([.mul (-22) (-22) scale] ++ rejectSmallRationalCode reject))) from hCode).split
  obtain ⟨hInput, hLast⟩ := hTail.split
  obtain ⟨hScale, hTest⟩ := hLast.split
  obtain ⟨a, hARun, hAPc, hACoin, hAT₀, hAT₁, hAKeep⟩ :=
    throughCopyRegisterPair P ω s (-20) (-21) target.1 target.2 (by decide) (by decide) (by decide)
      (by omega) (by omega) hZero hTarget
  have hInput' : CodeAt P a.pc xCode := by rw [hAPc]; exact hInput
  have hZero' : a.memory (-28) = 0 := (hAKeep _ (by decide) (by decide)).trans hZero
  obtain ⟨b, hBRun, hBPc, hBCoin, hBX₀, hBX₁, hBKeep⟩ :=
    throughCopyRegisterPair P ω a (-22) (-23) input.1 input.2 (by decide) (by decide) (by decide)
      (by omega) (by omega) hZero' hInput'
  have hbPc : b.pc = s.pc + 4 := by rw [hBPc, hAPc]
  have hMul : P.getD b.pc Instr.halt = .mul (-22) (-22) scale := by
    rw [hbPc]
    exact hScale 0 Nat.zero_lt_one
  have hRightWord : b.memory (-22) = BitVec.ofNat w x.1 := by
    rw [hBX₀, hAKeep _ (by omega) (by omega), hx₀]
  have hScaleWord : b.memory scale = BitVec.ofNat w multiplier := by
    rw [hBKeep _ (by omega) (by omega), hAKeep _ (by omega) (by omega), hS]
  let mid : ExecutionPoint w := ⟨b.pc + 1, b.coin, fun j =>
    if j = -22 then BitVec.ofNat w (x.1 * multiplier) else b.memory j⟩
  have hMid : RunsThrough P ω 1 b mid := throughMachineStep (by
    simp only [machineStep, hMul, hRightWord, hScaleWord, BitVec.ofNat_mul_ofNat, mid])
  have hKeep (j : ℤ) (hj : j ≠ -22) : mid.memory j = b.memory j := by simp only [mid, if_neg hj]
  have hTest' : CodeAt P mid.pc (rejectSmallRationalCode reject) := by
    have hTLen : tCode.length = 2 := rfl
    have hXLen : xCode.length = 2 := rfl
    simpa only [mid, hbPc, hTLen, hXLen, List.length_cons, List.length_nil] using hTest
  have hh₀ : mid.memory (-20) = BitVec.ofNat w t.1 :=
    (hKeep _ (by decide)).trans ((hBKeep _ (by decide) (by decide)).trans (hAT₀.trans ht₀))
  have hh₁ : mid.memory (-21) = BitVec.ofNat w t.2 :=
    (hKeep _ (by decide)).trans ((hBKeep _ (by decide) (by decide)).trans (hAT₁.trans ht₁))
  have hh₂ : mid.memory (-22) = BitVec.ofNat w (x.1 * multiplier) := by simp [mid]
  have hh₃ : mid.memory (-23) = BitVec.ofNat w x.2 := by
    rw [hKeep _ (by decide), hBX₁, hAKeep _ (by omega) (by omega), hx₁]
  obtain ⟨out, hRun, hCoin, hPc, hMem⟩ := throughRejectSmallRational hw P ω mid reject t (x.1 * multiplier, x.2)
    hLeft hRight hTargetDen hInputDen hh₀ hh₁ hh₂ hh₃ hTest'
  refine ⟨out, ((hARun.trans hBRun).trans hMid).trans hRun, hCoin.trans (hBCoin.trans hACoin), ?_, ?_⟩
  · rw [hPc, show mid.pc + 5 = s.pc + 10 by simp [mid, hbPc]]
    have hScaled : ((x.1 * multiplier : ℕ) : ℝ) / (x.2 : ℝ) =
        (multiplier : ℝ) * ((x.1 : ℝ) / (x.2 : ℝ)) := by
      rw [Nat.cast_mul, mul_comm (x.1 : ℝ), mul_div_assoc]
    simp only [rationalWordsValue, hScaled]
    rfl
  · intro j hj
    have h₂₀ : j ≠ -20 := by rcases hj with h | h <;> omega
    have h₂₁ : j ≠ -21 := by rcases hj with h | h <;> omega
    have h₂₂ : j ≠ -22 := by rcases hj with h | h <;> omega
    have h₂₃ : j ≠ -23 := by rcases hj with h | h <;> omega
    have h₂₄ : j ≠ -24 := by rcases hj with h | h <;> omega
    have h₂₅ : j ≠ -25 := by rcases hj with h | h <;> omega
    have h₂₆ : j ≠ -26 := by rcases hj with h | h <;> omega
    have h₂₇ : j ≠ -27 := by rcases hj with h | h <;> omega
    rw [hMem j h₂₄ h₂₅ h₂₆ h₂₇, hKeep j h₂₂, hBKeep j h₂₂ h₂₃, hAKeep j h₂₀ h₂₁]

private def compareFractionRegisters {w : ℕ} (mem : ℤ → BitVec w)
    (registers : (ℤ × ℤ) × (ℤ × ℤ)) (values : RationalWords × RationalWords) : Prop :=
  fractionRegisterValues mem registers.1 values.1 ∧ fractionRegisterValues mem registers.2 values.2

private def validFractionComparison (w multiplier : ℕ) (values : RationalWords × RationalWords) : Prop :=
  values.1.1 * values.2.2 < 2 ^ (w - 1) ∧ (values.2.1 * multiplier) * values.1.2 < 2 ^ (w - 1) ∧
    0 < values.1.2 ∧ 0 < values.2.2

private def verifyScaledFractionsCode (reject : ℕ) (scale : ℤ) (tests : List ((ℤ × ℤ) × (ℤ × ℤ))) : List Instr :=
  tests.flatMap (fun p => compareScaledFractionsCode reject scale p.1 p.2)

private theorem verifyScaledFractionsCode_length (reject : ℕ) (scale : ℤ) (tests : List ((ℤ × ℤ) × (ℤ × ℤ))) :
    (verifyScaledFractionsCode reject scale tests).length = 10 * tests.length := by
  induction tests with
  | nil => rfl
  | cons p tail ih =>
    change (compareScaledFractionsCode reject scale p.1 p.2 ++ verifyScaledFractionsCode reject scale tail).length =
      10 * (p :: tail).length
    have h : (compareScaledFractionsCode reject scale p.1 p.2).length = 10 := rfl
    simp only [List.length_append, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem throughVerifyScaledFractions {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (scale : ℤ) (multiplier : ℕ) (tests : List ((ℤ × ℤ) × (ℤ × ℤ)))
    (values : List (RationalWords × RationalWords))
    (hScaleDeep : scale < -31) (hScale : s.memory scale = BitVec.ofNat w multiplier)
    (hDeep : ∀ p ∈ tests, ∀ j ∈ [p.1.1, p.1.2, p.2.1, p.2.2], j < -31)
    (hWords : List.Forall₂ (compareFractionRegisters s.memory) tests values)
    (hValid : ∀ p ∈ values, validFractionComparison w multiplier p)
    (hZero : s.memory (-28) = 0) (hCode : CodeAt P s.pc (verifyScaledFractionsCode reject scale tests)) :
    ∃ steps ≤ 10 * tests.length, ∃ out, RunsThrough P ω steps s out ∧ out.coin = s.coin ∧
      out.pc = (if ∀ p ∈ values, (multiplier : ℝ) * rationalWordsValue p.2 ≤ rationalWordsValue p.1
        then s.pc + 10 * tests.length else reject) ∧
      ∀ j : ℤ, (j < -27 ∨ -20 < j) → out.memory j = s.memory j := by
  classical
  induction tests generalizing s values with
  | nil =>
    cases hWords
    exact ⟨0, by simp, s, by simp [RunsThrough], rfl, by simp, fun _ _ => rfl⟩
  | cons test tail ih =>
    cases values with
    | nil => cases hWords
    | cons x rest =>
      obtain ⟨hX, hRestValues⟩ : compareFractionRegisters s.memory test x ∧
          List.Forall₂ (compareFractionRegisters s.memory) tail rest := by
        cases hWords with
        | cons h₀ h₁ => exact ⟨h₀, h₁⟩
      obtain ⟨hFirst, hRest⟩ := (show CodeAt P s.pc (compareScaledFractionsCode reject scale test.1 test.2 ++
        verifyScaledFractionsCode reject scale tail) from hCode).split
      have hRegs : ∀ j ∈ [scale, test.1.1, test.1.2, test.2.1, test.2.2], j < -31 := by
        intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hScaleDeep
        · exact hDeep test List.mem_cons_self j hj
      have hx := hValid x List.mem_cons_self
      obtain ⟨mid, hm, hc, hp, hk⟩ := throughCompareScaledFractions hw P ω s reject scale test.1 test.2
        multiplier x.1 x.2 hRegs hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hX.1.1 hX.1.2 hX.2.1 hX.2.2 hScale hZero hFirst
      by_cases hFail : rationalWordsValue x.1 < (multiplier : ℝ) * rationalWordsValue x.2
      · have hNot : ¬ ∀ p ∈ x :: rest, (multiplier : ℝ) * rationalWordsValue p.2 ≤ rationalWordsValue p.1 :=
          fun h => hFail.not_ge (h x List.mem_cons_self)
        exact ⟨10, by simp only [List.length_cons, Nat.mul_succ]; omega, mid, hm, hc,
          by rw [hp, if_pos hFail, if_neg hNot], hk⟩
      · rw [if_neg hFail] at hp
        have hGo : (multiplier : ℝ) * rationalWordsValue x.2 ≤ rationalWordsValue x.1 := le_of_not_gt hFail
        have hPres (j : ℤ) (hj : j < -31) : mid.memory j = s.memory j := hk j (Or.inl (by omega))
        have hTailDeep (p : (ℤ × ℤ) × (ℤ × ℤ)) (hp : p ∈ tail) :=
          hDeep p (List.mem_cons_of_mem _ hp)
        have hTailValues : List.Forall₂ (compareFractionRegisters mid.memory) tail rest := by
          refine List.forall₂_iff_get.2 ⟨hRestValues.length_eq, fun i hi hr => ?_⟩
          have hx' := hRestValues.get hi hr
          let r := tail.get ⟨i, hi⟩
          have hr' : r ∈ tail := List.getElem_mem hi
          change compareFractionRegisters mid.memory r (rest.get ⟨i, hr⟩)
          exact ⟨⟨(hPres r.1.1 (hTailDeep r hr' r.1.1 List.mem_cons_self)).trans hx'.1.1,
            (hPres r.1.2 (hTailDeep r hr' r.1.2 (by simp))).trans hx'.1.2⟩,
            ⟨(hPres r.2.1 (hTailDeep r hr' r.2.1 (by simp))).trans hx'.2.1,
            (hPres r.2.2 (hTailDeep r hr' r.2.2 (by simp))).trans hx'.2.2⟩⟩
        have hTailCode : CodeAt P mid.pc (verifyScaledFractionsCode reject scale tail) := by rw [hp]; exact hRest
        obtain ⟨steps, hs, out, hRun, hCoin, hOutPc, hKeep⟩ := ih mid rest
          ((hPres _ hScaleDeep).trans hScale) hTailDeep hTailValues (fun y hy => hValid y (List.mem_cons_of_mem _ hy))
          ((hk (-28) (Or.inl (by decide))).trans hZero) hTailCode
        refine ⟨10 + steps, by simp only [List.length_cons, Nat.mul_succ]; omega, out,
          hm.trans hRun, hCoin.trans hc, ?_, fun j hj => (hKeep j hj).trans (hk j hj)⟩
        rw [hOutPc, hp]
        simp only [List.forall_mem_cons, hGo, true_and, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 10]

private def readGeometricDigitCode (entry exit : ℕ) (ordinal radix : ℤ) : List Instr :=
  readBaseDigitCode ordinal radix (-22) ++ [.sub (-17) (-22) (-15), .one (-18), .one (-19)] ++
    multiplyPowersCode (entry + 5) exit

private theorem throughReadGeometricDigit {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (exit : ℕ) (ordinal radix : ℤ) (Q B R : ℕ)
    (hOrdinal : ordinal < -31) (hRadix : radix < -31)
    (hBFits : B ≤ 2 ^ (w - 1)) (hBPos : 0 < B) (hQFits : Q < 2 ^ w)
    (hOrd : s.memory ordinal = BitVec.ofNat w Q) (hRad : s.memory radix = BitVec.ofNat w B)
    (hNum : s.memory (-20) = BitVec.ofNat w (1 + R)) (hDen : s.memory (-21) = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (readGeometricDigitCode s.pc exit ordinal radix)) :
    ∃ out, RunsThrough P ω (5 * (Q % B) + 6) s ⟨exit, s.coin, out⟩ ∧
      out ordinal = BitVec.ofNat w (Q / B) ∧ out (-22) = BitVec.ofNat w (Q % B) ∧
      out (-18) = BitVec.ofNat w ((1 + R) ^ (Q % B)) ∧ out (-19) = BitVec.ofNat w (R ^ (Q % B)) ∧
      ∀ j : ℤ, j ≠ ordinal → j ≠ -22 → j ≠ -17 → j ≠ -18 → j ≠ -19 → out j = s.memory j := by
  obtain ⟨hRead, hTail⟩ := (show CodeAt P s.pc (readBaseDigitCode ordinal radix (-22) ++
    ([.sub (-17) (-22) (-15), .one (-18), .one (-19)] ++ multiplyPowersCode (s.pc + 5) exit)) from hCode).split
  obtain ⟨hInit, hLoop⟩ := hTail.split
  let n := Q % B
  have hBFull : B < 2 ^ w := hBFits.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hn : n < B := Nat.mod_lt _ hBPos
  have hQDiv : Q / B < 2 ^ w := (Nat.div_le_self _ _).trans_lt hQFits
  have hQMod : Q % B < 2 ^ w := hn.trans hBFull
  have hDiv : s.memory ordinal / s.memory radix = BitVec.ofNat w (Q / B) := by
    rw [hOrd, hRad]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQFits, Nat.mod_eq_of_lt hBFull,
      Nat.mod_eq_of_lt hQDiv]
  have hMod : s.memory ordinal % s.memory radix = BitVec.ofNat w n := by
    rw [hOrd, hRad]
    apply BitVec.eq_of_toNat_eq
    simp only [n, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQFits, Nat.mod_eq_of_lt hBFull,
      Nat.mod_eq_of_lt hQMod]
  let afterRead (j : ℤ) := if j = ordinal then BitVec.ofNat w (Q / B)
    else if j = -22 then BitVec.ofNat w n else s.memory j
  have hReadRun : RunsThrough P ω 2 s ⟨s.pc + 2, s.coin, afterRead⟩ := by
    simpa only [afterRead, hDiv, hMod] using readBaseDigit P ω s ordinal radix (-22) (by omega) (by omega) hRead
  have hp₀ : P.getD (s.pc + 2) Instr.halt = .sub (-17) (-22) (-15) := by
    simpa only [Nat.add_zero, List.getD_cons_zero, readBaseDigitCode, List.length_cons, List.length_nil] using
      hInit 0 (Nat.zero_lt_succ 2)
  have hp₁ : P.getD (s.pc + 3) Instr.halt = .one (-18) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero, readBaseDigitCode, List.length_cons, List.length_nil] using
      hInit 1 (by decide)
  have hp₂ : P.getD (s.pc + 4) Instr.halt = .one (-19) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero, readBaseDigitCode, List.length_cons, List.length_nil] using
      hInit 2 (by decide)
  let data : ℤ → BitVec w := fun j => if j = -19 then 1 else if j = -18 then 1
    else if j = -17 then BitVec.ofInt w ((n : ℤ) - 1) else afterRead j
  have hOld (j : ℤ) (hOrdinal' : j ≠ ordinal) (h22 : j ≠ -22) : afterRead j = s.memory j := by
    simp only [afterRead, if_neg hOrdinal', if_neg h22]
  have hDigit : afterRead (-22) = BitVec.ofInt w (n : ℤ) := by
    simp only [afterRead, if_neg (show (-22 : ℤ) ≠ ordinal by omega), if_true, BitVec.ofInt_natCast]
  have hOldOne : afterRead (-15) = BitVec.ofInt w 1 := (hOld _ (by omega) (by decide)).trans hOne
  have hInitRun : RunsThrough P ω 3 ⟨s.pc + 2, s.coin, afterRead⟩ ⟨s.pc + 5, s.coin, data⟩ := by
    intro fuel
    rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hDigit, hOldOne, word_sub]
      rw [exec]
      simp only [show s.pc + 2 + 1 = s.pc + 3 by omega, hp₁]
      rw [exec]
      simp only [show s.pc + 3 + 1 = s.pc + 4 by omega, hp₂]
  have hUnchanged (j : ℤ) (hj₁ : j ≠ -17) (hj₂ : j ≠ -18) (hj₃ : j ≠ -19) : data j = afterRead j := by
    simp only [data, if_neg hj₁, if_neg hj₂, if_neg hj₃]
  have hLoop' : CodeAt P (s.pc + 5) (multiplyPowersCode (s.pc + 5) exit) := hLoop
  obtain ⟨out, hPow, hFirst, hSecond, hKeep⟩ := throughMultiplyPowers hw P ω (s.pc + 5) exit s.coin n
    (1 + R) R 1 1 data hLoop' (hn.le.trans hBFits) (by simp [data]) (by rfl) (by rfl)
    (by rw [hUnchanged _ (by decide) (by decide) (by decide), hOld _ (by omega) (by decide), hNum])
    (by rw [hUnchanged _ (by decide) (by decide) (by decide), hOld _ (by omega) (by decide), hDen])
    (by rw [hUnchanged _ (by decide) (by decide) (by decide), hOldOne])
    (by rw [hUnchanged _ (by decide) (by decide) (by decide), hOld _ (by omega) (by decide)]; exact hJump)
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 5 * (Q % B) + 6 = 2 + 3 + (5 * n + 1) by dsimp [n]; omega]
    exact (hReadRun.trans hInitRun).trans hPow
  · rw [hKeep _ (by omega) (by omega) (by omega), hUnchanged _ (by omega) (by omega) (by omega)]
    simp [afterRead]
  · rw [hKeep _ (by decide) (by decide) (by decide), hUnchanged _ (by decide) (by decide) (by decide),
      hDigit, BitVec.ofInt_natCast]
  · simpa only [Nat.one_mul, n] using hFirst
  · simpa only [Nat.one_mul, n] using hSecond
  · intro j hOrd' h22 h17 h18 h19
    rw [hKeep j h17 h18 h19, hUnchanged j h17 h18 h19, hOld j hOrd' h22]

private structure GeometricCoordinateWords where
  digit : ℤ
  numerator : ℤ
  denominator : ℤ

private def GeometricCoordinateWords.cells (regs : GeometricCoordinateWords) : List ℤ :=
  [regs.digit, regs.numerator, regs.denominator]

private def coordinateFractionRegisters (coordinate : GeometricCoordinateWords) : ℤ × ℤ :=
  (coordinate.numerator, coordinate.denominator)

private def saveGeometricDigitCode (entry : ℕ) (ordinal radix : ℤ) (regs : GeometricCoordinateWords) : List Instr :=
  readGeometricDigitCode entry (entry + 10) ordinal radix ++
    directCopiesCode (-28) (fun j => if j = regs.digit then -22 else if j = regs.numerator then -18 else -19) regs.cells

private theorem throughSaveGeometricDigit {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (ordinal radix : ℤ) (Q B R : ℕ) (regs : GeometricCoordinateWords)
    (hOrdinal : ordinal < -31) (hRadix : radix < -31)
    (hRegs : ∀ j ∈ regs.cells, j < -31 ∧ j ≠ ordinal)
    (hDistinct : regs.cells.Nodup)
    (hBFits : B ≤ 2 ^ (w - 1)) (hBPos : 0 < B) (hQFits : Q < 2 ^ w)
    (hOrd : s.memory ordinal = BitVec.ofNat w Q) (hRad : s.memory radix = BitVec.ofNat w B)
    (hNum : s.memory (-20) = BitVec.ofNat w (1 + R)) (hDen : s.memory (-21) = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (saveGeometricDigitCode s.pc ordinal radix regs)) :
    ∃ out, RunsThrough P ω (5 * (Q % B) + 9) s out ∧ out.pc = s.pc + 13 ∧ out.coin = s.coin ∧
      out.memory ordinal = BitVec.ofNat w (Q / B) ∧ out.memory regs.digit = BitVec.ofNat w (Q % B) ∧
      out.memory regs.numerator = BitVec.ofNat w ((1 + R) ^ (Q % B)) ∧
      out.memory regs.denominator = BitVec.ofNat w (R ^ (Q % B)) ∧
      ∀ j : ℤ, j ≠ ordinal → j ≠ -22 → j ≠ -17 → j ≠ -18 → j ≠ -19 → j ∉ regs.cells →
        out.memory j = s.memory j := by
  obtain ⟨hRead, hSave⟩ := (show CodeAt P s.pc
    (readGeometricDigitCode s.pc (s.pc + 10) ordinal radix ++
      directCopiesCode (-28) (fun j => if j = regs.digit then -22 else if j = regs.numerator then -18 else -19) regs.cells)
    from hCode).split
  obtain ⟨mem, hRun, hQuot, hDigit, hPowerNum, hPowerDen, hKeep⟩ := throughReadGeometricDigit hw P ω s
    (s.pc + 10) ordinal radix Q B R hOrdinal hRadix hBFits hBPos hQFits hOrd hRad hNum hDen hOne hJump hRead
  let mid : ExecutionPoint w := ⟨s.pc + 10, s.coin, mem⟩
  let source (j : ℤ) : ℤ := if j = regs.digit then -22 else if j = regs.numerator then -18 else -19
  have hZero' : mid.memory (-28) = 0 :=
    (hKeep (-28) (by omega) (by decide) (by decide) (by decide) (by decide)).trans hZero
  have hSafe₀ : (-28 : ℤ) ∉ regs.cells := fun h => by have hBad := (hRegs _ h).1; omega
  have hSafe (j : ℤ) (_ : j ∈ regs.cells) : source j ∉ regs.cells := by
    intro h
    have hBad := (hRegs _ h).1
    unfold source at hBad
    split_ifs at hBad <;> omega
  let out : ExecutionPoint w := ⟨s.pc + 13, s.coin, fun j =>
    if j ∈ regs.cells then mem (source j) else mem j⟩
  have hSave' : CodeAt P mid.pc (directCopiesCode (-28) source regs.cells) := hSave
  have hRunSave : RunsThrough P ω 3 mid out := throughDirectCopies P ω mid (-28) source regs.cells hZero' hSafe₀ hSafe hSave'
  have hOrdinalOutside : ordinal ∉ regs.cells := fun h => (hRegs _ h).2 rfl
  have hDigitN : regs.numerator ≠ regs.digit := by
    have h := (List.nodup_cons.1 hDistinct).1
    intro he
    exact h (List.mem_cons.2 (Or.inl he.symm))
  have hDigitD : regs.denominator ≠ regs.digit := by
    have h := (List.nodup_cons.1 hDistinct).1
    intro he
    exact h (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl he.symm)))
  have hDNeN : regs.denominator ≠ regs.numerator := by
    have h := (List.nodup_cons.1 (List.nodup_cons.1 hDistinct).2).1
    intro he
    exact h (List.mem_cons.2 (Or.inl he.symm))
  refine ⟨out, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 5 * (Q % B) + 9 = (5 * (Q % B) + 6) + 3 by omega]
    exact hRun.trans hRunSave
  · simpa only [out, if_neg hOrdinalOutside] using hQuot
  · simp [out, GeometricCoordinateWords.cells, source, hDigit]
  · simp [out, GeometricCoordinateWords.cells, source, hDigitN, hPowerNum]
  · simp [out, GeometricCoordinateWords.cells, source, hDigitD, hDNeN, hPowerDen]
  · intro j hO h22 h17 h18 h19 hOutside
    simpa only [out, if_neg hOutside] using hKeep j hO h22 h17 h18 h19

private def geometricDigitList (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, q => q % B :: geometricDigitList B n (q / B)

private theorem geometricDigitList_length (B n q : ℕ) : (geometricDigitList B n q).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [geometricDigitList, ih]

private theorem geometricDigitList_getD (B n q i : ℕ) (hi : i < n) :
    (geometricDigitList B n q).getD i 0 = q / B ^ i % B := by
  induction n generalizing i q with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [geometricDigitList]
    | succ i =>
      rw [geometricDigitList, List.getD_cons_succ, ih _ _ (by omega)]
      simp only [Nat.div_div_eq_div_mul, pow_succ']

private def saveGeometricDigitsCode (ordinal radix : ℤ) : ℕ → List GeometricCoordinateWords → List Instr
  | _, [] => []
  | entry, regs :: tail =>
    saveGeometricDigitCode entry ordinal radix regs ++ saveGeometricDigitsCode ordinal radix (entry + 13) tail

private theorem saveGeometricDigitCode_length (entry : ℕ) (ordinal radix : ℤ) (regs : GeometricCoordinateWords) :
    (saveGeometricDigitCode entry ordinal radix regs).length = 13 := rfl

private theorem saveGeometricDigitsCode_length (ord radix : ℤ) (entry : ℕ) (regs : List GeometricCoordinateWords) :
    (saveGeometricDigitsCode ord radix entry regs).length = 13 * regs.length := by
  induction regs generalizing entry with
  | nil => rfl
  | cons u tail ih =>
    simp only [saveGeometricDigitsCode, List.length_append, saveGeometricDigitCode_length, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

private theorem throughSaveGeometricDigits {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (ordinal radix : ℤ) (Q B R : ℕ) (regs : List GeometricCoordinateWords)
    (hOrdinal : ordinal < -31) (hRadix : radix < -31) (hOrdRadix : ordinal ≠ radix)
    (hRegs : ∀ j ∈ regs.flatMap GeometricCoordinateWords.cells, j < -31 ∧ j ≠ ordinal ∧ j ≠ radix)
    (hDistinct : (regs.flatMap GeometricCoordinateWords.cells).Nodup)
    (hBFits : B ≤ 2 ^ (w - 1)) (hBPos : 0 < B) (hQFits : Q < 2 ^ w)
    (hOrd : s.memory ordinal = BitVec.ofNat w Q) (hRad : s.memory radix = BitVec.ofNat w B)
    (hNum : s.memory (-20) = BitVec.ofNat w (1 + R)) (hDen : s.memory (-21) = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (saveGeometricDigitsCode ordinal radix s.pc regs)) :
    ∃ steps ≤ (5 * B + 9) * regs.length, ∃ out,
      RunsThrough P ω steps s out ∧ out.pc = s.pc + 13 * regs.length ∧ out.coin = s.coin ∧
      out.memory ordinal = BitVec.ofNat w (Q / B ^ regs.length) ∧
      List.Forall₂ (fun u i => out.memory u.digit = BitVec.ofNat w i ∧
        out.memory u.numerator = BitVec.ofNat w ((1 + R) ^ i) ∧ out.memory u.denominator = BitVec.ofNat w (R ^ i))
        regs (geometricDigitList B regs.length Q) ∧
      ∀ j : ℤ, j ≠ ordinal → j ≠ -22 → j ≠ -17 → j ≠ -18 → j ≠ -19 →
        j ∉ regs.flatMap GeometricCoordinateWords.cells → out.memory j = s.memory j := by
  induction regs generalizing s Q with
  | nil =>
    exact ⟨0, by simp, s, by simp [RunsThrough], by simp, rfl, by simpa using hOrd, .nil,
      fun _ _ _ _ _ _ _ => rfl⟩
  | cons u tail ih =>
    have hN : (u.cells ++ tail.flatMap GeometricCoordinateWords.cells).Nodup := hDistinct
    obtain ⟨hU, hTail, hDisjoint⟩ := List.nodup_append'.mp hN
    have hCell (j : ℤ) (hj : j ∈ u.cells) := hRegs j (List.mem_flatMap.2 ⟨u, List.mem_cons_self, hj⟩)
    have hTailCell (j : ℤ) (hj : j ∈ tail.flatMap GeometricCoordinateWords.cells) :=
      hRegs j (List.mem_append_right _ hj)
    have hNotRadix : radix ∉ u.cells := fun h => (hCell radix h).2.2 rfl
    obtain ⟨hFirst, hRest⟩ := (show CodeAt P s.pc
      (saveGeometricDigitCode s.pc ordinal radix u ++ saveGeometricDigitsCode ordinal radix (s.pc + 13) tail)
      from hCode).split
    obtain ⟨mid, hRun, hPc, hCoin, hQuot, hDig, hPower₀, hPower₁, hKeep⟩ := throughSaveGeometricDigit hw P ω s
      ordinal radix Q B R u hOrdinal hRadix (fun j hj => ⟨(hCell j hj).1, (hCell j hj).2.1⟩) hU
      hBFits hBPos hQFits hOrd hRad hNum hDen hOne hJump hZero hFirst
    have hRest' : CodeAt P mid.pc (saveGeometricDigitsCode ordinal radix mid.pc tail) := by
      rw [hPc, ← saveGeometricDigitCode_length s.pc ordinal radix u]
      exact hRest
    have hKeepTemp (j : ℤ) (hlo : -31 ≤ j)
        (h22 : j ≠ -22) (h17 : j ≠ -17) (h18 : j ≠ -18) (h19 : j ≠ -19) : mid.memory j = s.memory j :=
      hKeep j (by omega) h22 h17 h18 h19 (fun hj => by have h := (hCell j hj).1; omega)
    obtain ⟨steps, hs, out, hOut, hOutPc, hOutCoin, hEndOrd, hDigits, hOutKeep⟩ := ih mid (Q / B)
      hTailCell hTail ((Nat.div_le_self _ _).trans_lt hQFits) hQuot
      (by rwa [hKeep _ hOrdRadix.symm (by omega) (by omega) (by omega) (by omega) hNotRadix])
      (by rwa [hKeepTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rwa [hKeepTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rwa [hKeepTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rwa [hKeepTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rwa [hKeepTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)]) hRest'
    refine ⟨5 * (Q % B) + 9 + steps, ?_, out, hRun.trans hOut, ?_, hOutCoin.trans hCoin, ?_, ?_, ?_⟩
    · have hSmall := Nat.mod_lt Q hBPos
      simp only [List.length_cons, Nat.mul_succ]
      omega
    · simp only [hOutPc, hPc, List.length_cons, Nat.mul_succ]
      omega
    · rw [hEndOrd, List.length_cons, Nat.div_div_eq_div_mul, pow_succ']
    · have hOld (j : ℤ) (hj : j ∈ u.cells) : out.memory j = mid.memory j := by
        have h := hCell j hj
        exact hOutKeep j h.2.1 (by omega) (by omega) (by omega) (by omega) (List.disjoint_left.1 hDisjoint hj)
      refine .cons ⟨?_, ?_, ?_⟩ hDigits
      · rw [hOld _ List.mem_cons_self]; exact hDig
      · rw [hOld _ (by simp [GeometricCoordinateWords.cells])]; exact hPower₀
      · rw [hOld _ (by simp [GeometricCoordinateWords.cells])]; exact hPower₁
    · intro j hj h22 h17 h18 h19 hOutside
      rw [hOutKeep j hj h22 h17 h18 h19 (fun h => hOutside (List.mem_append_right _ h))]
      exact hKeep j hj h22 h17 h18 h19 (fun h => hOutside (List.mem_append_left _ h))

private def geometricKappaWords (ratioBase exponent : ℕ) : RationalWords :=
  ((1 + ratioBase) ^ exponent, ratioBase ^ exponent)

private theorem geometricKappaWords_value (ratioBase : ℕ) (hR : 0 < ratioBase) (exponent : ℕ) :
    rationalWordsValue (geometricKappaWords ratioBase exponent) =
      ((consecutiveRatio ratioBase hR ^ exponent : ℚ) : ℝ) := by
  rw [Rat.cast_pow, consecutiveRatioReal]
  unfold rationalWordsValue geometricKappaWords
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_pow]

private theorem geometricDigitsInRegisters {w B k : ℕ} (memory : ℤ → BitVec w)
    (coordinates : Fin k → GeometricCoordinateWords) (ordinal ratioBase : ℕ)
    (hRel : List.Forall₂ (fun u i => memory u.digit = BitVec.ofNat w i ∧
      memory u.numerator = BitVec.ofNat w ((1 + ratioBase) ^ i) ∧ memory u.denominator = BitVec.ofNat w (ratioBase ^ i))
      (List.ofFn coordinates) (geometricDigitList B k ordinal)) :
    ∀ i : Fin k,
      let digit := ordinal / B ^ i.val % B
      memory (coordinates i).digit = BitVec.ofNat w digit ∧
      fractionRegisterValues memory (coordinateFractionRegisters (coordinates i)) (geometricKappaWords ratioBase digit) := by
  intro i
  have hi : i.val < (List.ofFn coordinates).length := by simp
  have hj : i.val < (geometricDigitList B k ordinal).length := by
    simpa only [geometricDigitList_length] using i.isLt
  have h := hRel.get hi hj
  have hLoc : (List.ofFn coordinates).get ⟨i.val, hi⟩ = coordinates i := by simp
  have hDigit : (geometricDigitList B k ordinal).get ⟨i.val, hj⟩ = ordinal / B ^ i.val % B := by
    change (geometricDigitList B k ordinal)[i.val] = _
    rw [← List.getD_eq_getElem _ 0 hj]
    exact geometricDigitList_getD B k ordinal i.val i.isLt
  rw [hLoc, hDigit] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private def geometricGuestSuffixRegisters {d : ℕ} (coordinates : Fin (d + 1) → GeometricCoordinateWords)
    (one den : ℤ) : List ℤ :=
  (List.finRange d).flatMap (fun i => [(coordinates i.castSucc).numerator, (coordinates i.castSucc).denominator]) ++ [one, den]

private theorem geometricGuestSuffixValues {w d : ℕ} (memory : ℤ → BitVec w)
    (coordinates : Fin (d + 1) → GeometricCoordinateWords) (digit : Fin (d + 1) → ℕ)
    (ratioBase : ℕ) (hR : 0 < ratioBase) (p : ℕ) (one den : ℤ)
    (hParts : ∀ i, fractionRegisterValues memory (coordinateFractionRegisters (coordinates i))
      (geometricKappaWords ratioBase (digit i)))
    (hOne : memory one = BitVec.ofInt w 1) (hDen : memory den = BitVec.ofNat w (2 ^ p)) :
    let κ (i : Fin d) := consecutiveRatio ratioBase hR ^ digit i.castSucc
    (geometricGuestSuffixRegisters coordinates one den).map memory =
      (ratVecWords κ ++ ratWords (dyadicBudgetRational p)).map (BitVec.ofInt w) := by
  dsimp only
  unfold geometricGuestSuffixRegisters ratVecWords
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, dyadicBudgetRationalWords]
  congr 1
  · apply List.flatMap_congr
    intro i _
    rw [consecutiveRatioWordPowers]
    simpa only [List.map_cons, List.map_nil, ← Nat.cast_pow, BitVec.ofInt_natCast, geometricKappaWords] using (show
      [memory (coordinates i.castSucc).numerator, memory (coordinates i.castSucc).denominator] =
        [BitVec.ofNat w (geometricKappaWords ratioBase (digit i.castSucc)).1,
          BitVec.ofNat w (geometricKappaWords ratioBase (digit i.castSucc)).2] by
        have h := hParts i.castSucc
        simp only [fractionRegisterValues, coordinateFractionRegisters] at h
        rw [h.1, h.2])
  · have hPow : (2 : ℤ) ^ p = ((2 ^ p : ℕ) : ℤ) := (Nat.cast_pow 2 p).symm
    simp only [List.map_cons, List.map_nil, hOne, hDen, hPow, BitVec.ofInt_natCast]

private def compareNaturalWordsCode (reject : ℕ) (words : ℤ × ℤ) : List Instr :=
  [.sub (-26) words.2 words.1, .bltz (-26) reject]

private theorem throughCompareNaturalWords {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (words : ℤ × ℤ)
    (hLeft : (s.memory words.1).toNat < 2 ^ (w - 1)) (hRight : (s.memory words.2).toNat < 2 ^ (w - 1))
    (hCode : CodeAt P s.pc (compareNaturalWordsCode reject words)) :
    ∃ t, RunsThrough P ω 2 s t ∧ t.coin = s.coin ∧
      t.pc = (if (s.memory words.1).toNat ≤ (s.memory words.2).toNat then s.pc + 2 else reject) ∧
      ∀ j : ℤ, j ≠ -26 → t.memory j = s.memory j := by
  have hp₀ : P.getD s.pc Instr.halt = .sub (-26) words.2 words.1 := by
    simpa only [Nat.add_zero, List.getD_cons_zero, compareNaturalWordsCode] using hCode 0 (Nat.zero_lt_succ 1)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .bltz (-26) reject := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero, compareNaturalWordsCode] using hCode 1 (Nat.lt_succ_self 1)
  let left := (s.memory words.1).toNat
  let right := (s.memory words.2).toNat
  have hL : s.memory words.1 = BitVec.ofInt w (left : ℤ) := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hR : s.memory words.2 = BitVec.ofInt w (right : ℤ) := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let mem : ℤ → BitVec w := fun j => if j = -26 then BitVec.ofInt w ((right : ℤ) - left) else s.memory j
  let middle : ExecutionPoint w := ⟨s.pc + 1, s.coin, mem⟩
  have hStep : RunsThrough P ω 1 s middle :=
    throughMachineStep (by simp only [machineStep, hp₀, hL, hR, word_sub, middle, mem])
  have hTest : (middle.memory (-26)).toInt < 0 ↔ ¬ left ≤ right := by
    have hL' : (left : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hLeft
    have hR' : (right : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hRight
    simp only [middle, mem, if_true, int_word hw (z := (right : ℤ) - left) (by omega) (by omega)]
    omega
  let exit : ExecutionPoint w := ⟨if left ≤ right then s.pc + 2 else reject, s.coin, mem⟩
  have hBranch : RunsThrough P ω 1 middle exit := by
    apply throughMachineStep
    have hp : P.getD middle.pc Instr.halt = .bltz (-26) reject := hp₁
    simp only [machineStep, hp, hTest, middle, exit, ite_not]
  exact ⟨exit, hStep.trans hBranch, rfl, rfl, fun j hj => by simp only [exit, mem, if_neg hj]⟩

private def verifyNaturalWordOrderCode (reject : ℕ) (comparisons : List (ℤ × ℤ)) : List Instr :=
  comparisons.flatMap (compareNaturalWordsCode reject)

private theorem verifyNaturalWordOrderCode_length (reject : ℕ) (comparisons : List (ℤ × ℤ)) :
    (verifyNaturalWordOrderCode reject comparisons).length = 2 * comparisons.length := by
  induction comparisons with
  | nil => rfl
  | cons p tail ih =>
    change (compareNaturalWordsCode reject p ++ verifyNaturalWordOrderCode reject tail).length = 2 * (p :: tail).length
    have h : (compareNaturalWordsCode reject p).length = 2 := rfl
    simp only [List.length_append, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem throughVerifyNaturalWordOrder {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (comparisons : List (ℤ × ℤ))
    (hRegs : ∀ p ∈ comparisons, p.1 ≠ -26 ∧ p.2 ≠ -26)
    (hWords : ∀ p ∈ comparisons, (s.memory p.1).toNat < 2 ^ (w - 1) ∧ (s.memory p.2).toNat < 2 ^ (w - 1))
    (hCode : CodeAt P s.pc (verifyNaturalWordOrderCode reject comparisons)) :
    ∃ steps ≤ 2 * comparisons.length, ∃ out, RunsThrough P ω steps s out ∧ out.coin = s.coin ∧
      (out.pc = if ∀ p ∈ comparisons, (s.memory p.1).toNat ≤ (s.memory p.2).toNat then s.pc + 2 * comparisons.length else reject) ∧
      ∀ j : ℤ, j ≠ -26 → out.memory j = s.memory j := by
  classical
  induction comparisons generalizing s with
  | nil =>
    exact ⟨0, by simp, s, by simp [RunsThrough], rfl, by simp, fun _ _ => rfl⟩
  | cons comp tail ih =>
    obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc
      (compareNaturalWordsCode reject comp ++ verifyNaturalWordOrderCode reject tail) from hCode).split
    have hFits := hWords comp List.mem_cons_self
    obtain ⟨mid, hm, hMidCoin, hMidPc, hMidKeep⟩ := throughCompareNaturalWords hw P ω s reject comp hFits.1 hFits.2 hHead
    by_cases hTest : (s.memory comp.1).toNat ≤ (s.memory comp.2).toNat
    · rw [if_pos hTest] at hMidPc
      have hRem (p : ℤ × ℤ) (hp : p ∈ tail) := hRegs p (List.mem_cons_of_mem _ hp)
      have hPres (p : ℤ × ℤ) (hp : p ∈ tail) : mid.memory p.1 = s.memory p.1 ∧ mid.memory p.2 = s.memory p.2 :=
        ⟨hMidKeep _ (hRem p hp).1, hMidKeep _ (hRem p hp).2⟩
      have hWords' (p : ℤ × ℤ) (hp : p ∈ tail) :=
        (hPres p hp).1.symm ▸ (hPres p hp).2.symm ▸ hWords p (List.mem_cons_of_mem _ hp)
      have hTail' : CodeAt P mid.pc (verifyNaturalWordOrderCode reject tail) := by rw [hMidPc]; exact hTail
      obtain ⟨steps, hs, out, hRun, hCoin, hPc, hKeep⟩ := ih mid hRem hWords' hTail'
      have ht : (∀ p ∈ tail, (mid.memory p.1).toNat ≤ (mid.memory p.2).toNat) ↔
          ∀ p ∈ comp :: tail, (s.memory p.1).toNat ≤ (s.memory p.2).toNat := by
        simp only [List.forall_mem_cons, hTest, true_and]
        constructor <;> intro h p hp
        · rw [← (hPres p hp).1, ← (hPres p hp).2]; exact h p hp
        · rw [(hPres p hp).1, (hPres p hp).2]; exact h p hp
      refine ⟨2 + steps, by simp only [List.length_cons, Nat.mul_succ]; omega, out, hm.trans hRun, hCoin.trans hMidCoin,
        ?_, fun j hj => (hKeep j hj).trans (hMidKeep j hj)⟩
      rw [hPc, hMidPc]
      simp only [ht, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2]
    · have hFail : ¬ ∀ p ∈ comp :: tail, (s.memory p.1).toNat ≤ (s.memory p.2).toNat :=
        fun h => hTest (h comp List.mem_cons_self)
      refine ⟨2, by simp only [List.length_cons, Nat.mul_succ]; omega, mid, hm, hMidCoin, ?_, hMidKeep⟩
      rw [hMidPc, if_neg hTest, if_neg hFail]

private structure GeometricBoxChecks where
  order : List (ℤ × ℤ)
  targetBounds : List ((ℤ × ℤ) × (ℤ × ℤ))
  lowerEnds : List (ℤ × ℤ)
  sumRegister : ℤ × ℤ
  totalRegister : ℤ × ℤ
  scaleRegister : ℤ

private def verifyGeometricBoxCode (reject : ℕ) (layout : GeometricBoxChecks) : List Instr :=
  verifyNaturalWordOrderCode reject layout.order ++
    (verifyScaledFractionsCode reject layout.scaleRegister layout.targetBounds ++
    (sumPlacedFractionsCode layout.sumRegister layout.lowerEnds ++
    compareScaledFractionsCode reject layout.scaleRegister layout.totalRegister layout.sumRegister))

private def geometricBoxTestsPass {w : ℕ} (mem : ℤ → BitVec w) (order : List (ℤ × ℤ))
    (bounds : List (RationalWords × RationalWords)) (ends : List RationalWords) (total : RationalWords)
    (scale : ℕ) : Prop :=
  (∀ p ∈ order, (mem p.1).toNat ≤ (mem p.2).toNat) ∧
    (∀ p ∈ bounds, (scale : ℝ) * rationalWordsValue p.2 ≤ rationalWordsValue p.1) ∧
    (scale : ℝ) * rationalWordsValue (ends.foldl addRationalPair (0, 1)) ≤ rationalWordsValue total

private theorem throughVerifyGeometricBox {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reject : ℕ) (layout : GeometricBoxChecks)
    (bounds : List (RationalWords × RationalWords)) (ends : List RationalWords) (total : RationalWords) (scale : ℕ)
    (hOrderDeep : ∀ p ∈ layout.order, p.1 < -31 ∧ p.2 < -31)
    (hOrderFit : ∀ p ∈ layout.order, (s.memory p.1).toNat < 2 ^ (w - 1) ∧ (s.memory p.2).toNat < 2 ^ (w - 1))
    (hBoundsDeep : ∀ p ∈ layout.targetBounds, ∀ j ∈ [p.1.1, p.1.2, p.2.1, p.2.2], j < -31)
    (hBounds : List.Forall₂ (compareFractionRegisters s.memory) layout.targetBounds bounds)
    (hBoundsFit : ∀ p ∈ bounds, validFractionComparison w scale p)
    (hEndDeep : ∀ j ∈ flattenedRegisterPairs layout.lowerEnds,
      j < -31 ∧ j ≠ layout.sumRegister.1 ∧ j ≠ layout.sumRegister.2)
    (hEnds : List.Forall₂ (fractionRegisterValues s.memory) layout.lowerEnds ends)
    (hSumDeep₀ : layout.sumRegister.1 < -31) (hSumDeep₁ : layout.sumRegister.2 < -31)
    (hSumDistinct : layout.sumRegister.1 ≠ layout.sumRegister.2)
    (hSumStart : fractionRegisterValues s.memory layout.sumRegister (0, 1))
    (hTotalDeep : ∀ j ∈ [layout.scaleRegister, layout.totalRegister.1, layout.totalRegister.2],
      j < -31 ∧ j ≠ layout.sumRegister.1 ∧ j ≠ layout.sumRegister.2)
    (hTotal : fractionRegisterValues s.memory layout.totalRegister total)
    (hTotalFit : validFractionComparison w scale (total, ends.foldl addRationalPair (0, 1)))
    (hScale : s.memory layout.scaleRegister = BitVec.ofNat w scale) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (verifyGeometricBoxCode reject layout)) :
    ∃ steps ≤ (verifyGeometricBoxCode reject layout).length, ∃ t, RunsThrough P ω steps s t ∧ t.coin = s.coin ∧
      t.pc = (@ite ℕ (geometricBoxTestsPass s.memory layout.order bounds ends total scale)
        (Classical.propDecidable _) (s.pc + (verifyGeometricBoxCode reject layout).length) reject) ∧
      (geometricBoxTestsPass s.memory layout.order bounds ends total scale →
        fractionRegisterValues t.memory layout.sumRegister (ends.foldl addRationalPair (0, 1))) ∧
      ∀ j : ℤ, (j < -27 ∨ -20 < j) → j ≠ layout.sumRegister.1 → j ≠ layout.sumRegister.2 → t.memory j = s.memory j := by
  classical
  let goodOrder := ∀ p ∈ layout.order, (s.memory p.1).toNat ≤ (s.memory p.2).toNat
  let goodBounds := ∀ p ∈ bounds, (scale : ℝ) * rationalWordsValue p.2 ≤ rationalWordsValue p.1
  let sum := ends.foldl addRationalPair (0, 1)
  let goodTotal := (scale : ℝ) * rationalWordsValue sum ≤ rationalWordsValue total
  have hPass : geometricBoxTestsPass s.memory layout.order bounds ends total scale ↔ goodOrder ∧ goodBounds ∧ goodTotal := Iff.rfl
  let orderCode := verifyNaturalWordOrderCode reject layout.order
  let rangeCode := verifyScaledFractionsCode reject layout.scaleRegister layout.targetBounds
  let sumCode := sumPlacedFractionsCode layout.sumRegister layout.lowerEnds
  let totalCode := compareScaledFractionsCode reject layout.scaleRegister layout.totalRegister layout.sumRegister
  have hLen₁ : orderCode.length = 2 * layout.order.length := verifyNaturalWordOrderCode_length _ _
  have hLen₂ : rangeCode.length = 10 * layout.targetBounds.length := verifyScaledFractionsCode_length _ _ _
  have hLen₃ : sumCode.length = 10 * layout.lowerEnds.length := sumPlacedFractionsCode_length _ _
  have hLen₄ : totalCode.length = 10 := rfl
  have hLen : (verifyGeometricBoxCode reject layout).length =
      2 * layout.order.length + 10 * layout.targetBounds.length + 10 * layout.lowerEnds.length + 10 := by
    change (orderCode ++ (rangeCode ++ (sumCode ++ totalCode))).length = _
    simp only [List.length_append, hLen₁, hLen₂, hLen₃, hLen₄]
    omega
  obtain ⟨hOrder, hTail⟩ := (show CodeAt P s.pc (orderCode ++ (rangeCode ++ (sumCode ++ totalCode))) from hCode).split
  obtain ⟨hRange, hLast⟩ := hTail.split
  obtain ⟨hSum, hTotalCode⟩ := hLast.split
  obtain ⟨n, hn, a, hOrderRun, hACoin, hAPc, hAKeep⟩ := throughVerifyNaturalWordOrder hw P ω s reject layout.order
    (fun p hp => ⟨by have h := (hOrderDeep p hp).1; omega, by have h := (hOrderDeep p hp).2; omega⟩)
    hOrderFit hOrder
  have hAPc' : a.pc = (if goodOrder then s.pc + 2 * layout.order.length else reject) := hAPc
  by_cases hO : goodOrder
  · rw [if_pos hO] at hAPc'
    have hRange' : CodeAt P a.pc rangeCode := by rw [hAPc', ← hLen₁]; exact hRange
    have hScaleDeep := hTotalDeep layout.scaleRegister List.mem_cons_self
    have hAOperands : List.Forall₂ (compareFractionRegisters a.memory) layout.targetBounds bounds := by
      refine List.forall₂_iff_get.2 ⟨hBounds.length_eq, fun i hi hj => ?_⟩
      let r := layout.targetBounds.get ⟨i, hi⟩
      have hd := hBoundsDeep r (show r ∈ layout.targetBounds from List.getElem_mem hi)
      have hp := hBounds.get hi hj
      have hc (j : ℤ) (hj : j ∈ [r.1.1, r.1.2, r.2.1, r.2.2]) : a.memory j = s.memory j :=
        hAKeep j (by have h := hd j hj; omega)
      change compareFractionRegisters a.memory r (bounds.get ⟨i, hj⟩)
      exact ⟨⟨(hc r.1.1 (by simp)).trans hp.1.1, (hc r.1.2 (by simp)).trans hp.1.2⟩,
        ⟨(hc r.2.1 (by simp)).trans hp.2.1, (hc r.2.2 (by simp)).trans hp.2.2⟩⟩
    obtain ⟨o, ho, b, hBRun, hBCoin, hBPc, hBKeep⟩ := throughVerifyScaledFractions hw P ω a reject layout.scaleRegister scale
      layout.targetBounds bounds hScaleDeep.1 ((hAKeep _ (by omega)).trans hScale) hBoundsDeep hAOperands hBoundsFit
      ((hAKeep _ (by decide)).trans hZero) hRange'
    have hBPc' : b.pc = (if goodBounds then a.pc + 10 * layout.targetBounds.length else reject) := hBPc
    have hStable (j : ℤ) (hj : j < -27 ∨ -20 < j) : b.memory j = s.memory j :=
      (hBKeep j hj).trans (hAKeep j (by rcases hj with h | h <;> omega))
    by_cases hB : goodBounds
    · rw [if_pos hB] at hBPc'
      have hSum' : CodeAt P b.pc sumCode := by rw [hBPc', hAPc', ← hLen₁, ← hLen₂]; exact hSum
      have hInputs : List.Forall₂ (fractionRegisterValues b.memory) layout.lowerEnds ends := by
        refine List.forall₂_iff_get.2 ⟨hEnds.length_eq, fun i hi hj => ?_⟩
        let r := layout.lowerEnds.get ⟨i, hi⟩
        have hr : r ∈ layout.lowerEnds := List.getElem_mem hi
        have hD₀ := hEndDeep r.1 (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)
        have hD₁ := hEndDeep r.2 (List.mem_flatMap.2 ⟨r, hr, by simp⟩)
        have hx := hEnds.get hi hj
        change fractionRegisterValues b.memory r (ends.get ⟨i, hj⟩)
        exact ⟨(hStable r.1 (Or.inl (by omega))).trans hx.1, (hStable r.2 (Or.inl (by omega))).trans hx.2⟩
      have hSumInit : fractionRegisterValues b.memory layout.sumRegister (0, 1) :=
        ⟨(hStable _ (Or.inl (by omega))).trans hSumStart.1, (hStable _ (Or.inl (by omega))).trans hSumStart.2⟩
      obtain ⟨c, hSumRun, hCPc, hCCoin, hCSum, hCKeep⟩ := throughSumPlacedFractions P ω b layout.sumRegister
        layout.lowerEnds (0, 1) ends hSumDistinct hSumDeep₀ hSumDeep₁ hEndDeep hSumInit hInputs
        ((hStable _ (Or.inl (by decide))).trans hZero) hSum'
      have hCheck' : CodeAt P c.pc totalCode := by
        rw [hCPc, hBPc', hAPc', ← hLen₁, ← hLen₂, ← hLen₃]
        exact hTotalCode
      have hKeepLow (j : ℤ) (hj : j < -27 ∨ -20 < j) (h0 : j ≠ layout.sumRegister.1) (h1 : j ≠ layout.sumRegister.2) :
          c.memory j = s.memory j := (hCKeep j hj h0 h1).trans (hStable j hj)
      have hDeep (j : ℤ) (hj : j ∈ [layout.scaleRegister, layout.totalRegister.1, layout.totalRegister.2,
          layout.sumRegister.1, layout.sumRegister.2]) : j < -31 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · exact hScaleDeep.1
        · exact (hTotalDeep _ (by simp)).1
        · exact (hTotalDeep _ (by simp)).1
        · exact hSumDeep₀
        · exact hSumDeep₁
      have hTot₀ := hTotalDeep layout.totalRegister.1 (by simp)
      have hTot₁ := hTotalDeep layout.totalRegister.2 (by simp)
      obtain ⟨t, hTRun, hTCoin, hTPc, hTKeep⟩ := throughCompareScaledFractions hw P ω c reject layout.scaleRegister
        layout.totalRegister layout.sumRegister scale total sum hDeep hTotalFit.1 hTotalFit.2.1
        hTotalFit.2.2.1 hTotalFit.2.2.2
        ((hKeepLow _ (Or.inl (by omega)) hTot₀.2.1 hTot₀.2.2).trans hTotal.1)
        ((hKeepLow _ (Or.inl (by omega)) hTot₁.2.1 hTot₁.2.2).trans hTotal.2) hCSum.1 hCSum.2
        ((hKeepLow _ (Or.inl (by omega)) hScaleDeep.2.1 hScaleDeep.2.2).trans hScale)
        ((hKeepLow _ (Or.inl (by decide)) (by omega) (by omega)).trans hZero) hCheck'
      have hNext : c.pc + 10 = s.pc + (verifyGeometricBoxCode reject layout).length := by
        rw [hCPc, hBPc', hAPc', hLen]
        omega
      refine ⟨n + o + 10 * layout.lowerEnds.length + 10, by rw [hLen]; omega, t,
        (((hOrderRun.trans hBRun).trans hSumRun).trans hTRun),
        hTCoin.trans (hCCoin.trans (hBCoin.trans hACoin)), ?_, ?_, ?_⟩
      · rw [hTPc, hNext, hPass]
        simp only [hO, hB, true_and, goodTotal]
        by_cases h : rationalWordsValue total < (scale : ℝ) * rationalWordsValue sum
        · rw [if_pos h, if_neg h.not_ge]
        · rw [if_neg h, if_pos (le_of_not_gt h)]
      · intro _
        exact ⟨(hTKeep _ (Or.inl (by omega))).trans hCSum.1, (hTKeep _ (Or.inl (by omega))).trans hCSum.2⟩
      · intro j hj h0 h1
        exact (hTKeep j hj).trans (hKeepLow j hj h0 h1)
    · have hNo : ¬ geometricBoxTestsPass s.memory layout.order bounds ends total scale := fun h => hB (hPass.1 h).2.1
      refine ⟨n + o, by rw [hLen]; omega, b, hOrderRun.trans hBRun, hBCoin.trans hACoin, ?_, ?_, ?_⟩
      · rw [hBPc', if_neg hB, if_neg hNo]
      · exact fun h => (hNo h).elim
      · exact fun j hj _ _ => hStable j hj
  · have hNo : ¬ geometricBoxTestsPass s.memory layout.order bounds ends total scale := fun h => hO (hPass.1 h).1
    refine ⟨n, by rw [hLen]; omega, a, hOrderRun, hACoin, ?_, ?_, ?_⟩
    · rw [hAPc', if_neg hO, if_neg hNo]
    · exact fun h => (hNo h).elim
    · intro j hj _ _
      exact hAKeep j (by rcases hj with h | h <;> omega)

private def geometricOrderRegisters {k : ℕ} (coordinates : Fin k → GeometricCoordinateWords) : List (ℤ × ℤ) :=
  (List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
    if i ≤ j then [((coordinates i).digit, (coordinates j).digit)] else []

private def geometricCoordinateChecks {k m : ℕ} (e : Fin k → Fin m) (coordinates : Fin k → GeometricCoordinateWords)
    (targets : Fin m → ℤ × ℤ) (total sum : ℤ × ℤ) (scale : ℤ) : GeometricBoxChecks :=
  ⟨geometricOrderRegisters coordinates, List.ofFn (fun i => (targets (e i), coordinateFractionRegisters (coordinates i))),
    List.ofFn (fun i => coordinateFractionRegisters (coordinates i)), sum, total, scale⟩

private theorem geometricOrderRegisters_test {w k : ℕ} (memory : ℤ → BitVec w)
    (coordinates : Fin k → GeometricCoordinateWords) (digits : Fin k → ℕ)
    (hDigits : ∀ i, (memory (coordinates i).digit).toNat = digits i) :
    (∀ p ∈ geometricOrderRegisters coordinates, (memory p.1).toNat ≤ (memory p.2).toNat) ↔ Monotone digits := by
  constructor
  · intro h i j hij
    have hpair : ((coordinates i).digit, (coordinates j).digit) ∈ geometricOrderRegisters coordinates := by
      refine List.mem_flatMap.2 ⟨i, by simp, List.mem_flatMap.2 ⟨j, by simp, ?_⟩⟩
      simp [hij]
    simpa only [hDigits] using h _ hpair
  · intro h p hp
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
    by_cases hij : i ≤ j
    · simp [hij] at hj
      subst p
      simpa only [hDigits] using h hij
    · simp [hij] at hj

private theorem geometricCoordinateTestsCorrect {w m B ℓ a : ℕ} (memory : ℤ → BitVec w) (r : ℚ) (hr : 1 < r)
    (c : RawGeometricBoxChoice m B) (hd : 0 < c.1.val) (hEmbedding : Function.Injective c.2.1)
    (J : List ℕ) (targets : Fin m → ℚ) (hTarget : ∀ j, targets j ≤ a * 4 ^ ℓ)
    (coordinates : Fin (c.1.val + 1) → GeometricCoordinateWords) (targetValues : Fin m → RationalWords)
    (ends : Fin (c.1.val + 1) → RationalWords)
    (hDigits : ∀ i, (memory (coordinates i).digit).toNat = (c.2.2 i).val)
    (hTargets : ∀ j, rationalWordsValue (targetValues j) = (targets j : ℝ))
    (hEnds : ∀ i, rationalWordsValue (ends i) = (rawBoxKappa r c i : ℝ))
    (hEndPositive : ∀ i, 0 < (ends i).2) :
    geometricBoxTestsPass memory (geometricOrderRegisters coordinates)
      (List.ofFn (fun i => (targetValues (c.2.1 i), ends i))) (List.ofFn ends) (J.sum, 1) (2 ^ ℓ)
      ↔ geometricBoxPasses r ℓ a J targets c := by
  have hOrder := geometricOrderRegisters_test memory coordinates (fun i => (c.2.2 i).val) hDigits
  have hOrder' : Monotone (fun i => (c.2.2 i).val) ↔ Monotone c.2.2 := Iff.rfl
  have hPointwise (i : Fin (c.1.val + 1)) :
      ((2 ^ ℓ : ℕ) : ℝ) * rationalWordsValue (ends i) ≤ rationalWordsValue (targetValues (c.2.1 i)) ↔
        rawBoxKappa r c i * (2 ^ ℓ : ℚ) ≤ targets (c.2.1 i) := by
    rw [hTargets, hEnds, ← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hBounds :
      (∀ x ∈ List.ofFn (fun i => (targetValues (c.2.1 i), ends i)),
        ((2 ^ ℓ : ℕ) : ℝ) * rationalWordsValue x.2 ≤ rationalWordsValue x.1) ↔
        ∀ i, rawBoxKappa r c i * (2 ^ ℓ : ℚ) ≤ targets (c.2.1 i) := by
    constructor
    · intro h i
      exact (hPointwise i).1 (h _ (List.mem_ofFn.2 ⟨i, rfl⟩))
    · intro h x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact (hPointwise i).2 (h i)
  have hSumVal := (addPlacedFractionsValue (0, 1) (List.ofFn ends) (by decide) (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hEndPositive i)).1
  have hSumVal' : rationalWordsValue ((List.ofFn ends).foldl addRationalPair (0, 1)) =
      ∑ i, (rawBoxKappa r c i : ℝ) := by
    rw [hSumVal, List.map_ofFn, Fin.sum_ofFn]
    have hZero : rationalWordsValue (0, 1) = 0 := by simp [rationalWordsValue]
    rw [hZero, zero_add]
    exact Finset.sum_congr rfl (fun i _ => hEnds i)
  have hTotal :
      (((2 ^ ℓ : ℕ) : ℝ) * rationalWordsValue ((List.ofFn ends).foldl addRationalPair (0, 1)) ≤
        rationalWordsValue (J.sum, 1)) ↔ (∑ i, rawBoxKappa r c i * (2 ^ ℓ : ℚ)) ≤ (J.sum : ℚ) := by
    rw [hSumVal', ← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      rationalWordsValue, Nat.cast_one, div_one, Finset.mul_sum]
    simp_rw [mul_comm (2 ^ ℓ : ℝ)]
  unfold geometricBoxTestsPass
  rw [hOrder, hOrder', hBounds, hTotal, geometricBoxPassesIntegerTests hr ℓ a J targets hTarget c]
  simp only [hd, hEmbedding, true_and]

private def profileShiftPair (total error : ℕ) (sum : RationalWords) : RationalWords :=
  (total * sum.2 + error * sum.1, sum.2)

private theorem profileShiftPair_value (total error : ℕ) (sum : RationalWords) (hDen : 0 < sum.2) :
    rationalWordsValue (profileShiftPair total error sum) =
      (total : ℝ) + (error : ℝ) * rationalWordsValue sum := by
  have hDen' : (sum.2 : ℝ) ≠ 0 := by exact_mod_cast hDen.ne'
  unfold rationalWordsValue profileShiftPair
  simp only [Nat.cast_add, Nat.cast_mul]
  field_simp

private def prepareProfileShiftCode (total error : ℤ) (sum shift : ℤ × ℤ) : List Instr :=
  [.mul (-24) total sum.2, .mul (-25) error sum.1, .add (-26) (-24) (-25)] ++
    copyRegisterPairCode shift.1 shift.2 (-26) sum.2

private theorem throughPrepareProfileShift {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (total error : ℤ) (sum shift : ℤ × ℤ) (T A : ℕ) (parts : RationalWords)
    (hDeep : ∀ j ∈ [total, error, sum.1, sum.2, shift.1, shift.2], j < -31)
    (hDistinct : shift.1 ≠ shift.2) (hSeparate : sum.2 ≠ shift.1 ∧ sum.2 ≠ shift.2)
    (hTotal : s.memory total = BitVec.ofNat w T) (hError : s.memory error = BitVec.ofNat w A)
    (hSum : fractionRegisterValues s.memory sum parts) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (prepareProfileShiftCode total error sum shift)) :
    ∃ t, RunsThrough P ω 5 s t ∧ t.pc = s.pc + 5 ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory shift (profileShiftPair T A parts) ∧
      ∀ j : ℤ, j ≠ shift.1 → j ≠ shift.2 → j ≠ -24 → j ≠ -25 → j ≠ -26 → t.memory j = s.memory j := by
  have hTD := hDeep total List.mem_cons_self
  have hED := hDeep error (by simp)
  have hPD₀ := hDeep sum.1 (by simp)
  have hPD₁ := hDeep sum.2 (by simp)
  have hSD₀ := hDeep shift.1 (by simp)
  have hSD₁ := hDeep shift.2 (by simp)
  obtain ⟨hCore, hTail⟩ := (show CodeAt P s.pc
    ([.mul (-24) total sum.2, .mul (-25) error sum.1, .add (-26) (-24) (-25)] ++
      copyRegisterPairCode shift.1 shift.2 (-26) sum.2) from hCode).split
  have hp₀ : P.getD s.pc Instr.halt = .mul (-24) total sum.2 := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hCore 0 (Nat.zero_lt_succ 2)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .mul (-25) error sum.1 := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hCore 1 (by change 1 < 3; decide)
  have hp₂ : P.getD (s.pc + 2) Instr.halt = .add (-26) (-24) (-25) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hCore 2 (by change 2 < 3; decide)
  let mid : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    if j = -26 then BitVec.ofNat w (T * parts.2 + A * parts.1)
    else if j = -25 then BitVec.ofNat w (A * parts.1)
    else if j = -24 then BitVec.ofNat w (T * parts.2) else s.memory j⟩
  have hInit : RunsThrough P ω 3 s mid := by
    intro fuel
    rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hTotal, hSum.2, BitVec.ofNat_mul_ofNat]
      rw [exec]
      simp only [hp₁, if_neg (show error ≠ -24 by omega), if_neg (show sum.1 ≠ -24 by omega),
        hError, hSum.1, BitVec.ofNat_mul_ofNat]
      rw [exec]
      simp (config := { decide := true }) only [show s.pc + 1 + 1 = s.pc + 2 by omega, hp₂, if_true, if_false,
        BitVec.ofNat_add_ofNat]
  have hZero' : mid.memory (-28) = 0 := by simpa [mid] using hZero
  obtain ⟨t, hMake, hPc, hCoin, hNum, hDen, hKeep⟩ := throughCopyRegisterPair P ω mid shift.1 shift.2 (-26) sum.2
    hDistinct (by omega) (by omega) (by omega) hSeparate hZero' hTail
  refine ⟨t, hInit.trans hMake, hPc, hCoin, ⟨?_, ?_⟩, ?_⟩
  · simpa only [mid, if_true, profileShiftPair] using hNum
  · rw [hDen]
    simpa only [mid, if_neg (show sum.2 ≠ -26 by omega), if_neg (show sum.2 ≠ -25 by omega),
      if_neg (show sum.2 ≠ -24 by omega), profileShiftPair] using hSum.2
  · intro j hj0 hj1 h24 h25 h26
    rw [hKeep j hj0 hj1]
    simp only [mid, if_neg h26, if_neg h25, if_neg h24]

private def subtractProfileCoordinateCode (entry exit : ℕ) (accNum accDen : ℤ) : List Instr :=
  readIndirectWordsCode (-18) (-15) [-20, -21] ++
    normalizeRationalWordsCode (entry + 4) (entry + 10) ++
    copyRegisterPairCode (-22) (-23) (-20) (-21) ++
    copyRegisterPairCode (-20) (-21) accNum accDen ++
    clippedRationalDifferenceCode (entry + 14) exit

private theorem throughSubtractProfileCoordinate {w : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (exit src a b rawNum rawDen : ℕ)
    (accNum accDen : ℤ) (hAccNum : accNum < -31) (hAccDen : accDen < -31)
    (hCode : CodeAt P s.pc (subtractProfileCoordinateCode s.pc exit accNum accDen))
    (hAddress : src + 2 ≤ 2 ^ (w - 1)) (hRawDen : rawDen ≤ 2 ^ (w - 1))
    (hA : a * max rawDen 1 < 2 ^ (w - 1))
    (hB : (if rawDen = 0 then 0 else rawNum) * b < 2 ^ (w - 1))
    (hS : s.memory (-18) = BitVec.ofInt w (src : ℤ))
    (hIn₀ : s.memory (src : ℤ) = BitVec.ofNat w rawNum)
    (hIn₁ : s.memory ((src : ℤ) + 1) = BitVec.ofNat w rawDen)
    (ha : s.memory accNum = BitVec.ofNat w a) (hb : s.memory accDen = BitVec.ofNat w b)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 20, ∃ out, RunsThrough P ω steps s ⟨exit, s.coin, out⟩ ∧
      out (-18) = BitVec.ofInt w ((src + 2 : ℕ) : ℤ) ∧
      out (-22) = BitVec.ofNat w (if rawDen = 0 then 0 else rawNum) ∧ out (-23) = BitVec.ofNat w (max rawDen 1) ∧
      out (-26) = BitVec.ofNat w (a * max rawDen 1 - (if rawDen = 0 then 0 else rawNum) * b) ∧
      out (-27) = BitVec.ofNat w (b * max rawDen 1) ∧
      ∀ j : ℤ, j ≠ -18 → j ≠ -20 → j ≠ -21 → j ≠ -22 → j ≠ -23 →
        j ≠ -24 → j ≠ -25 → j ≠ -26 → j ≠ -27 → out j = s.memory j := by
  let readCode := readIndirectWordsCode (-18) (-15) [-20, -21]
  let normalizeCode := normalizeRationalWordsCode (s.pc + 4) (s.pc + 10)
  let saveCode := copyRegisterPairCode (-22) (-23) (-20) (-21)
  let restoreCode := copyRegisterPairCode (-20) (-21) accNum accDen
  let clipCode := clippedRationalDifferenceCode (s.pc + 14) exit
  obtain ⟨hReadCode, hTail₁⟩ := (show CodeAt P s.pc (readCode ++ (normalizeCode ++ (saveCode ++
    (restoreCode ++ clipCode)))) from hCode).split
  obtain ⟨hNormalizeCode, hTail₂⟩ := hTail₁.split
  obtain ⟨hSaveCode, hTail₃⟩ := hTail₂.split
  obtain ⟨hRestoreCode, hClipCode⟩ := hTail₃.split
  have hDest (j : ℤ) (hj : j ∈ [-20, -21]) : j < 0 ∧ j ≠ -18 ∧ j ≠ -15 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> decide
  obtain ⟨r, hReadRun, hReadPc, hReadCoin, hPtr, hRead, hReadKeep⟩ :=
    throughReadIndirectWords hw P ω s (-18) (-15) (by decide) (by decide) [-20, -21] hDest (by decide)
      src hAddress hS hOne hReadCode
  have hReadPc' : r.pc = s.pc + 4 := hReadPc
  have hRaw₀ : r.memory (-20) = BitVec.ofNat w rawNum := by
    simpa only [List.getD_cons_zero, Nat.cast_zero, add_zero, hIn₀] using hRead 0 (by decide)
  have hRaw₁ : r.memory (-21) = BitVec.ofNat w rawDen := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one, hIn₁] using hRead 1 (by decide)
  have hNCode : CodeAt P r.pc (normalizeRationalWordsCode r.pc (s.pc + 10)) := by
    rw [hReadPc']
    exact hNormalizeCode
  have hOne' : r.memory (-15) = BitVec.ofInt w 1 :=
    (hReadKeep (-15) (by decide) (by decide)).trans hOne
  have hJ' : (r.memory (-16)).toInt < 0 := by
    rwa [hReadKeep (-16) (by decide) (by decide)]
  obtain ⟨nSteps, hnSteps, normalized, hNormalizedRun, hNum, hDen, hNormKeep⟩ :=
    throughNormalizeRationalWords hw P ω r (s.pc + 10) rawNum rawDen hNCode hRawDen hRaw₀ hRaw₁ hOne' hJ'
  let ns : ExecutionPoint w := ⟨s.pc + 10, r.coin, normalized⟩
  have hOld (j : ℤ) (h18 : j ≠ -18) (h20 : j ≠ -20) (h21 : j ≠ -21) (h24 : j ≠ -24) :
      normalized j = s.memory j := by
    rw [hNormKeep j h20 h21 h24, hReadKeep j h18 (by simp [h20, h21])]
  have hNormZero : normalized (-28) = 0 :=
    (hOld (-28) (by decide) (by decide) (by decide) (by decide)).trans hZero
  obtain ⟨saved, hSaveRun, hSavePc, hSaveCoin, hSavedNum, hSavedDen, hSaveKeep⟩ :=
    throughCopyRegisterPair P ω ns (-22) (-23) (-20) (-21) (by decide) (by decide) (by decide)
      (by decide) (by decide) hNormZero hSaveCode
  have hCodeRestore : CodeAt P saved.pc restoreCode := by rw [hSavePc]; exact hRestoreCode
  have hSaveZero : saved.memory (-28) = 0 := (hSaveKeep (-28) (by decide) (by decide)).trans hNormZero
  obtain ⟨ready, hRestoreRun, hRestorePc, hRestoreCoin, hReadyNum, hReadyDen, hRestoreKeep⟩ :=
    throughCopyRegisterPair P ω saved (-20) (-21) accNum accDen (by decide) (by decide) (by decide)
      (by omega) (by omega) hSaveZero hCodeRestore
  have hCodeClip : CodeAt P ready.pc (clippedRationalDifferenceCode ready.pc exit) := by
    rw [hRestorePc, hSavePc]
    exact hClipCode
  have hReadyA : ready.memory (-20) = BitVec.ofNat w a := by
    rw [hReadyNum, hSaveKeep accNum (by omega) (by omega)]
    exact (hOld accNum (by omega) (by omega) (by omega) (by omega)).trans ha
  have hReadyB : ready.memory (-21) = BitVec.ofNat w b := by
    rw [hReadyDen, hSaveKeep accDen (by omega) (by omega)]
    exact (hOld accDen (by omega) (by omega) (by omega) (by omega)).trans hb
  have hReadyC : ready.memory (-22) = BitVec.ofNat w (if rawDen = 0 then 0 else rawNum) := by
    rw [hRestoreKeep (-22) (by decide) (by decide), hSavedNum]
    exact hNum
  have hReadyD : ready.memory (-23) = BitVec.ofNat w (max rawDen 1) := by
    rw [hRestoreKeep (-23) (by decide) (by decide), hSavedDen]
    exact hDen
  have hReadyJump : (ready.memory (-16)).toInt < 0 := by
    rw [hRestoreKeep (-16) (by decide) (by decide), hSaveKeep (-16) (by decide) (by decide)]
    change (normalized (-16)).toInt < 0
    rw [hOld (-16) (by decide) (by decide) (by decide) (by decide)]
    exact hJump
  obtain ⟨cSteps, hcSteps, out, hDoClip, hOutNum, hOutDen, hOutKeep⟩ := throughClippedRationalDifference hw P ω ready
    exit a b (if rawDen = 0 then 0 else rawNum) (max rawDen 1)
    hCodeClip hA hB hReadyA hReadyB hReadyC hReadyD hReadyJump
  have hCoin : ready.coin = s.coin := hRestoreCoin.trans (hSaveCoin.trans hReadCoin)
  rw [hCoin] at hDoClip
  refine ⟨4 + nSteps + 2 + 2 + cSteps, by omega, out, ?_, ?_, ?_, ?_, hOutNum, hOutDen, ?_⟩
  · exact ((((hReadRun.trans hNormalizedRun).trans hSaveRun).trans hRestoreRun).trans hDoClip)
  · rw [hOutKeep (-18) (by decide) (by decide) (by decide) (by decide), hRestoreKeep (-18) (by decide) (by decide),
      hSaveKeep (-18) (by decide) (by decide)]
    change normalized (-18) = _
    rw [hNormKeep (-18) (by decide) (by decide) (by decide)]
    exact hPtr
  · rw [hOutKeep (-22) (by decide) (by decide) (by decide) (by decide)]
    exact hReadyC
  · rw [hOutKeep (-23) (by decide) (by decide) (by decide) (by decide)]
    exact hReadyD
  · intro j hj18 hj20 hj21 hj22 hj23 hj24 hj25 hj26 hj27
    rw [hOutKeep j hj24 hj25 hj26 hj27, hRestoreKeep j hj20 hj21, hSaveKeep j hj22 hj23]
    exact hOld j hj18 hj20 hj21 hj24

private def saveProfileCoordinateCode (entry : ℕ) (accumulator coordinate : ℤ × ℤ) : List Instr :=
  subtractProfileCoordinateCode entry (entry + 22) accumulator.1 accumulator.2 ++
    copyRegisterPairCode coordinate.1 coordinate.2 (-22) (-23) ++
    copyRegisterPairCode accumulator.1 accumulator.2 (-26) (-27)

private theorem saveProfileCoordinateCode_length (entry : ℕ) (accumulator coordinate : ℤ × ℤ) :
    (saveProfileCoordinateCode entry accumulator coordinate).length = 26 := rfl

private theorem throughSaveProfileCoordinate {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (src : ℕ) (accumulator coordinate : ℤ × ℤ) (value raw : RationalWords)
    (hAcc₀ : accumulator.1 < -31) (hAcc₁ : accumulator.2 < -31) (hAcc : accumulator.1 ≠ accumulator.2)
    (hCoord₀ : coordinate.1 < -31) (hCoord₁ : coordinate.2 < -31) (hCoord : coordinate.1 ≠ coordinate.2)
    (hSeparate₀ : coordinate.1 ≠ accumulator.1 ∧ coordinate.1 ≠ accumulator.2)
    (hSeparate₁ : coordinate.2 ≠ accumulator.1 ∧ coordinate.2 ≠ accumulator.2)
    (hCode : CodeAt P s.pc (saveProfileCoordinateCode s.pc accumulator coordinate))
    (hAddress : src + 2 ≤ 2 ^ (w - 1)) (hDen : raw.2 ≤ 2 ^ (w - 1))
    (hMul₀ : value.1 * (normalizeRationalPair raw).2 < 2 ^ (w - 1))
    (hMul₁ : (normalizeRationalPair raw).1 * value.2 < 2 ^ (w - 1))
    (hSrc : s.memory (-18) = BitVec.ofInt w (src : ℤ))
    (hRaw₀ : s.memory (src : ℤ) = BitVec.ofNat w raw.1) (hRaw₁ : s.memory ((src : ℤ) + 1) = BitVec.ofNat w raw.2)
    (hVal₀ : s.memory accumulator.1 = BitVec.ofNat w value.1)
    (hVal₁ : s.memory accumulator.2 = BitVec.ofNat w value.2)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 24, ∃ out, RunsThrough P ω steps s out ∧ out.pc = s.pc + 26 ∧ out.coin = s.coin ∧
      out.memory (-18) = BitVec.ofInt w ((src + 2 : ℕ) : ℤ) ∧
      out.memory coordinate.1 = BitVec.ofNat w (normalizeRationalPair raw).1 ∧
      out.memory coordinate.2 = BitVec.ofNat w (normalizeRationalPair raw).2 ∧
      out.memory accumulator.1 = BitVec.ofNat w (clippedRationalPair value raw).1 ∧
      out.memory accumulator.2 = BitVec.ofNat w (clippedRationalPair value raw).2 ∧
      (∀ j : ℤ, 0 ≤ j → out.memory j = s.memory j) ∧
      out.memory (-15) = BitVec.ofInt w 1 ∧ out.memory (-28) = 0 ∧ (out.memory (-16)).toInt < 0 ∧
      ∀ j : ℤ, j < -31 → j ≠ accumulator.1 → j ≠ accumulator.2 → j ≠ coordinate.1 → j ≠ coordinate.2 →
        out.memory j = s.memory j := by
  let first := subtractProfileCoordinateCode s.pc (s.pc + 22) accumulator.1 accumulator.2
  let second := copyRegisterPairCode coordinate.1 coordinate.2 (-22) (-23)
  let third := copyRegisterPairCode accumulator.1 accumulator.2 (-26) (-27)
  obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc (first ++ (second ++ third)) from hCode).split
  obtain ⟨hSecond, hThird⟩ := hTail.split
  obtain ⟨n, hn, mem, hRead, hPtr, hC₀, hC₁, hA₀, hA₁, hKeep⟩ :=
    throughSubtractProfileCoordinate hw P ω s (s.pc + 22) src value.1 value.2 raw.1 raw.2 accumulator.1 accumulator.2
      hAcc₀ hAcc₁ hFirst hAddress hDen hMul₀ hMul₁ hSrc hRaw₀ hRaw₁ hVal₀ hVal₁ hOne hZero hJump
  let mid : ExecutionPoint w := ⟨s.pc + 22, s.coin, mem⟩
  have hZero' : mem (-28) = 0 := (hKeep (-28) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hZero
  obtain ⟨t, hSave, hPc, hCoin, hSaved₀, hSaved₁, hSaveKeep⟩ :=
    throughCopyRegisterPair P ω mid coordinate.1 coordinate.2 (-22) (-23) hCoord (by omega) (by omega)
      (by omega) (by omega) hZero' hSecond
  have hThird' : CodeAt P t.pc third := by rw [hPc]; exact hThird
  have hZero'' : t.memory (-28) = 0 := (hSaveKeep (-28) (by omega) (by omega)).trans hZero'
  obtain ⟨out, hUpdate, hOutPc, hOutCoin, hUp₀, hUp₁, hUpdateKeep⟩ :=
    throughCopyRegisterPair P ω t accumulator.1 accumulator.2 (-26) (-27) hAcc
      (by omega) (by omega) (by omega) (by omega) hZero'' hThird'
  have hRest (j : ℤ) (hAccReg₀ : j ≠ accumulator.1) (hAccReg₁ : j ≠ accumulator.2)
      (hCoordReg₀ : j ≠ coordinate.1) (hCoordReg₁ : j ≠ coordinate.2) :
      out.memory j = mem j := (hUpdateKeep j hAccReg₀ hAccReg₁).trans (hSaveKeep j hCoordReg₀ hCoordReg₁)
  refine ⟨n + 2 + 2, by omega, out, (hRead.trans hSave).trans hUpdate,
    hOutPc.trans (congrArg (· + 2) hPc), hOutCoin.trans hCoin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRest (-18) (by omega) (by omega) (by omega) (by omega)]
    exact hPtr
  · rw [hUpdateKeep _ hSeparate₀.1 hSeparate₀.2, hSaved₀]
    exact hC₀
  · rw [hUpdateKeep _ hSeparate₁.1 hSeparate₁.2, hSaved₁]
    exact hC₁
  · rw [hUp₀, hSaveKeep (-26) (by omega) (by omega)]
    exact hA₀
  · rw [hUp₁, hSaveKeep (-27) (by omega) (by omega)]
    exact hA₁
  · intro j hj
    rw [hRest j (by omega) (by omega) (by omega) (by omega)]
    exact hKeep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hRest (-15) (by omega) (by omega) (by omega) (by omega)]
    rw [hKeep (-15) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hOne
  · exact (hUpdateKeep (-28) (by omega) (by omega)).trans hZero''
  · rw [hRest (-16) (by omega) (by omega) (by omega) (by omega)]
    rw [hKeep (-16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hJump
  · intro j hj ha₀ ha₁ hc₀ hc₁
    rw [hRest j ha₀ ha₁ hc₀ hc₁]
    exact hKeep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private def saveProfileRowCode (accumulator : ℤ × ℤ) : ℕ → List (ℤ × ℤ) → List Instr
  | _, [] => []
  | entry, coord :: tail =>
    saveProfileCoordinateCode entry accumulator coord ++ saveProfileRowCode accumulator (entry + 26) tail

private theorem saveProfileRowCode_length (accumulator : ℤ × ℤ) (entry : ℕ) (coords : List (ℤ × ℤ)) :
    (saveProfileRowCode accumulator entry coords).length = 26 * coords.length := by
  induction coords generalizing entry with
  | nil => rfl
  | cons coord tail ih =>
    simp only [saveProfileRowCode, List.length_append, saveProfileCoordinateCode_length, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem throughSaveProfileRow {w v : ℕ} (hv : 0 < v) (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (src exponent : ℕ) (accumulator : ℤ × ℤ) (coordinates : List (ℤ × ℤ))
    (value : RationalWords) (raw : List RationalWords)
    (hAcc₀ : accumulator.1 < -31) (hAcc₁ : accumulator.2 < -31) (hAcc : accumulator.1 ≠ accumulator.2)
    (hCoords : ∀ j ∈ flattenedRegisterPairs coordinates, j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2)
    (hDistinct : (flattenedRegisterPairs coordinates).Nodup) (hLength : coordinates.length = raw.length)
    (hCode : CodeAt P s.pc (saveProfileRowCode accumulator s.pc coordinates))
    (hAddress : src + 2 * raw.length ≤ 2 ^ (w - 1))
    (hArith : exponent + v * raw.length ≤ w - 1)
    (hValueFits : value.1 < 2 ^ exponent ∧ value.2 < 2 ^ exponent)
    (hRawFits : ∀ q ∈ raw, q.1 < 2 ^ v ∧ q.2 < 2 ^ v)
    (hSrc : s.memory (-18) = BitVec.ofInt w (src : ℤ))
    (hRaw : ∀ i < raw.length,
      s.memory ((src : ℤ) + 2 * (i : ℤ)) = BitVec.ofNat w (raw.getD i (0, 1)).1 ∧
      s.memory ((src : ℤ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (raw.getD i (0, 1)).2)
    (hVal₀ : s.memory accumulator.1 = BitVec.ofNat w value.1)
    (hVal₁ : s.memory accumulator.2 = BitVec.ofNat w value.2)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 24 * raw.length, ∃ out, RunsThrough P ω steps s out ∧ out.pc = s.pc + 26 * raw.length ∧
      out.coin = s.coin ∧ out.memory (-18) = BitVec.ofInt w ((src + 2 * raw.length : ℕ) : ℤ) ∧
      List.Forall₂ (fun coord q => out.memory coord.1 = BitVec.ofNat w (normalizeRationalPair q).1 ∧
        out.memory coord.2 = BitVec.ofNat w (normalizeRationalPair q).2) coordinates raw ∧
      out.memory accumulator.1 = BitVec.ofNat w (raw.foldl clippedRationalPair value).1 ∧
      out.memory accumulator.2 = BitVec.ofNat w (raw.foldl clippedRationalPair value).2 ∧
      (∀ j : ℤ, 0 ≤ j → out.memory j = s.memory j) ∧
      out.memory (-15) = BitVec.ofInt w 1 ∧ out.memory (-28) = 0 ∧ (out.memory (-16)).toInt < 0 ∧
      ∀ j : ℤ, j < -31 → j ≠ accumulator.1 → j ≠ accumulator.2 → j ∉ flattenedRegisterPairs coordinates →
        out.memory j = s.memory j := by
  induction coordinates generalizing s src exponent value raw with
  | nil =>
    cases raw with
    | nil =>
      refine ⟨0, by simp, s, by simp [RunsThrough], by simp, rfl, ?_, .nil, hVal₀, hVal₁,
        fun _ _ => rfl, hOne, hZero, hJump, fun _ _ _ _ _ => rfl⟩
      simpa using hSrc
    | cons q qs => simp at hLength
  | cons coord tail ih =>
    cases raw with
    | nil => simp at hLength
    | cons q qs =>
      change List.Nodup (coord.1 :: coord.2 :: flattenedRegisterPairs tail) at hDistinct
      obtain ⟨hFirst, hRest⟩ := List.nodup_cons.1 hDistinct
      obtain ⟨hSecond, hTailDistinct⟩ := List.nodup_cons.1 hRest
      have hCoordDistinct : coord.1 ≠ coord.2 := fun h => hFirst (List.mem_cons.2 (Or.inl h))
      have hFirstTail : coord.1 ∉ flattenedRegisterPairs tail := fun h => hFirst (List.mem_cons_of_mem _ h)
      have hCoordA := hCoords coord.1 (show coord.1 ∈ coord.1 :: coord.2 :: flattenedRegisterPairs tail from List.mem_cons_self)
      have hCoordB := hCoords coord.2 (show coord.2 ∈ coord.1 :: coord.2 :: flattenedRegisterPairs tail from
        List.mem_cons_of_mem _ List.mem_cons_self)
      have hCoords' (j : ℤ) (hj : j ∈ flattenedRegisterPairs tail) :
          j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2 :=
        hCoords j (show j ∈ coord.1 :: coord.2 :: flattenedRegisterPairs tail from
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
      have hLen' : tail.length = qs.length := by simp only [List.length_cons] at hLength; omega
      have hA' : src + 2 + 2 * qs.length ≤ 2 ^ (w - 1) := by
        simp only [List.length_cons, Nat.mul_succ] at hAddress
        omega
      have hArith' : (exponent + v) + v * qs.length ≤ w - 1 := by
        simp only [List.length_cons, Nat.mul_succ] at hArith
        omega
      have hExp : exponent + v ≤ w - 1 := by omega
      have hCross := clippedRationalPairBounds hv hValueFits (hRawFits q List.mem_cons_self)
      have hCrossCap : (2 : ℕ) ^ (exponent + v) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) hExp
      have hDenCap := (hRawFits q List.mem_cons_self).2.le.trans
        (Nat.pow_le_pow_right (by decide) (show v ≤ w - 1 by omega))
      have hHeadInput := hRaw 0 (by simp)
      simp only [Nat.cast_zero, mul_zero, add_zero, List.getD_cons_zero] at hHeadInput
      obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc
        (saveProfileCoordinateCode s.pc accumulator coord ++ saveProfileRowCode accumulator (s.pc + 26) tail)
        from hCode).split
      obtain ⟨steps, hSteps, mid, hRun, hMidPc, hMidCoin, hMidPtr, hQ₀, hQ₁, hV₀, hV₁, hMidKeep,
        hMidOne, hMidZero, hMidJump, hMidScratch⟩ :=
        throughSaveProfileCoordinate hw P ω s src accumulator coord value q hAcc₀ hAcc₁ hAcc
          hCoordA.1 hCoordB.1 hCoordDistinct hCoordA.2 hCoordB.2 hHead (by omega) hDenCap
          (hCross.1.trans_le hCrossCap) (hCross.2.1.trans_le hCrossCap) hSrc hHeadInput.1 hHeadInput.2
          hVal₀ hVal₁ hOne hZero hJump
      have hTail' : CodeAt P mid.pc (saveProfileRowCode accumulator mid.pc tail) := by
        rw [hMidPc, ← saveProfileCoordinateCode_length s.pc accumulator coord]
        exact hTail
      have hRaw' (i : ℕ) (hi : i < qs.length) :
          mid.memory ((↑(src + 2) : ℤ) + 2 * (i : ℤ)) = BitVec.ofNat w (qs.getD i (0, 1)).1 ∧
          mid.memory ((↑(src + 2) : ℤ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (qs.getD i (0, 1)).2 := by
        have hs := hRaw (i + 1) (by simp only [List.length_cons]; omega)
        rw [List.getD_cons_succ, show (src : ℤ) + 2 * (↑(i + 1) : ℤ) =
          (↑(src + 2) : ℤ) + 2 * (i : ℤ) by push_cast; omega] at hs
        rw [hMidKeep _ (by positivity), hMidKeep _ (by positivity)]
        exact hs
      obtain ⟨rest, hRestSteps, out, hOutRun, hOutPc, hOutCoin, hOutPtr, hOutCoords, hOut₀, hOut₁,
        hOutKeep, hOutOne, hOutZero, hOutJump, hScratch⟩ := ih mid (src + 2) (exponent + v)
        (clippedRationalPair value q) qs hCoords' hTailDistinct hLen' hTail' hA' hArith'
        hCross.2.2 (fun x hx => hRawFits x (List.mem_cons_of_mem _ hx)) hMidPtr hRaw'
        hV₀ hV₁ hMidOne hMidZero hMidJump
      refine ⟨steps + rest, ?_, out, hRun.trans hOutRun, ?_, hOutCoin.trans hMidCoin, ?_, ?_,
        hOut₀, hOut₁, ?_, hOutOne, hOutZero, hOutJump, ?_⟩
      · simp only [List.length_cons, Nat.mul_succ]
        omega
      · simp only [hOutPc, hMidPc, List.length_cons, Nat.mul_succ]
        omega
      · rw [hOutPtr]
        congr 2
        simp only [List.length_cons, Nat.mul_succ]
        omega
      · refine .cons ⟨?_, ?_⟩ hOutCoords
        · rw [hScratch coord.1 hCoordA.1 hCoordA.2.1 hCoordA.2.2 hFirstTail]
          exact hQ₀
        · rw [hScratch coord.2 hCoordB.1 hCoordB.2.1 hCoordB.2.2 hSecond]
          exact hQ₁
      · intro j hj
        exact (hOutKeep j hj).trans (hMidKeep j hj)
      · intro j hj ha₀ ha₁ hNone
        change j ∉ coord.1 :: coord.2 :: flattenedRegisterPairs tail at hNone
        rw [hScratch j hj ha₀ ha₁ (fun ht => hNone (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))]
        exact hMidScratch j hj ha₀ ha₁ (fun h => hNone (List.mem_cons.2 (Or.inl h)))
          (fun h => hNone (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl h))))

private def outputRowSourceWords {m : ℕ} (registers : Fin m → ℤ × ℤ) : List ℤ :=
  List.ofFn fun idx : Fin (2 * m) =>
    let i : Fin m := ⟨idx.val / 2, by have h := idx.isLt; omega⟩
    if idx.val % 2 = 0 then (registers i).1 else (registers i).2

private theorem outputRowSourceWords_length {m : ℕ} (registers : Fin m → ℤ × ℤ) :
    (outputRowSourceWords registers).length = 2 * m := List.length_ofFn

private theorem outputRowWordAddresses {m : ℕ} (registers : Fin m → ℤ × ℤ) (i : Fin m) :
    (outputRowSourceWords registers).getD (2 * i.val) 0 = (registers i).1 ∧
      (outputRowSourceWords registers).getD (2 * i.val + 1) 0 = (registers i).2 := by
  have h₀ : 2 * i.val < (outputRowSourceWords registers).length := by
    rw [outputRowSourceWords_length]
    have hI := i.isLt
    omega
  have h₁ : 2 * i.val + 1 < (outputRowSourceWords registers).length := by
    rw [outputRowSourceWords_length]
    have hI := i.isLt
    omega
  have hd₀ : (2 * i.val) / 2 = i.val := by omega
  have hd₁ : (2 * i.val + 1) / 2 = i.val := by omega
  have hpar₀ : (2 * i.val) % 2 = 0 := by omega
  have hpar₁ : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have he₀ : (⟨(2 * i.val) / 2, by rw [hd₀]; exact i.isLt⟩ : Fin m) = i := Fin.ext hd₀
  have he₁ : (⟨(2 * i.val + 1) / 2, by rw [hd₁]; exact i.isLt⟩ : Fin m) = i := Fin.ext hd₁
  constructor
  · rw [List.getD_eq_getElem _ _ h₀]
    simp only [outputRowSourceWords, List.getElem_ofFn, hpar₀, if_true, he₀]
  · rw [List.getD_eq_getElem _ _ h₁]
    simp only [outputRowSourceWords, List.getElem_ofFn, if_neg hpar₁, he₁]

private theorem throughWriteRationalOutputRow {w m : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (row : ℕ) (ptr : ℤ)
    (registers : Fin m → ℤ × ℤ) (values : Fin m → RationalWords)
    (hPtr : ptr < 0) (hPtrOne : ptr ≠ -15)
    (hSource : ∀ j ∈ outputRowSourceWords registers, j < 0 ∧ j ≠ ptr)
    (hSize : 1 + 2 * ((row + 1) * m) ≤ 2 ^ (w - 1))
    (hPointer : s.memory ptr = BitVec.ofInt w ((1 + 2 * (row * m) : ℕ) : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hValues : ∀ i, s.memory (registers i).1 = BitVec.ofNat w (values i).1 ∧
      s.memory (registers i).2 = BitVec.ofNat w (values i).2)
    (hValueFit : ∀ i, (values i).1 < 2 ^ w ∧ (values i).2 < 2 ^ w)
    (hCode : CodeAt P s.pc (writeIndirectWordsCode ptr (-15) (outputRowSourceWords registers))) :
    ∃ t, RunsThrough P ω (4 * m) s t ∧ t.pc = s.pc + 4 * m ∧ t.coin = s.coin ∧
      t.memory ptr = BitVec.ofInt w ((1 + 2 * ((row + 1) * m) : ℕ) : ℤ) ∧
      outRatVec m t.memory row = (fun i => rationalWordsValue (values i)) ∧
      ∀ j : ℤ, j ≠ ptr → (j < (1 + 2 * (row * m) : ℕ) ∨ (1 + 2 * ((row + 1) * m) : ℕ) ≤ j) →
        t.memory j = s.memory j := by
  let start := 1 + 2 * (row * m)
  let src := outputRowSourceWords registers
  have hSrcLen : src.length = 2 * m := outputRowSourceWords_length registers
  have hEnd : start + src.length = 1 + 2 * ((row + 1) * m) := by
    rw [hSrcLen]
    unfold start
    ring
  obtain ⟨t, hRun, hPc, hCoin, hPtrValue, hKeep⟩ := throughWriteIndirectWords hw P ω s ptr (-15) hPtr
    (by decide) hPtrOne src hSource start (by simpa only [hEnd] using hSize) hPointer hOne hCode
  have hFour : 2 * src.length = 4 * m := by rw [hSrcLen]; omega
  refine ⟨t, hFour ▸ hRun, hFour ▸ hPc, hCoin, hEnd ▸ hPtrValue, ?_, ?_⟩
  · funext i
    let a : ℤ := (start : ℤ) + 2 * (i.val : ℤ)
    let b : ℤ := (start : ℤ) + 2 * (i.val : ℤ) + 1
    have hI : i.val < m := i.isLt
    have ha : (start : ℤ) ≤ a ∧ a < (start : ℤ) + src.length := by rw [hSrcLen]; push_cast; dsimp [a]; omega
    have hb : (start : ℤ) ≤ b ∧ b < (start : ℤ) + src.length := by rw [hSrcLen]; push_cast; dsimp [b]; omega
    have haIdx : (a - (start : ℤ)).toNat = 2 * i.val := by dsimp [a]; omega
    have hbIdx : (b - (start : ℤ)).toNat = 2 * i.val + 1 := by dsimp [b]; omega
    have hNum : t.memory a = BitVec.ofNat w (values i).1 := by
      rw [hKeep a (by dsimp [a]; omega), if_pos ha, haIdx, (outputRowWordAddresses registers i).1]
      exact (hValues i).1
    have hDen : t.memory b = BitVec.ofNat w (values i).2 := by
      rw [hKeep b (by dsimp [b]; omega), if_pos hb, hbIdx, (outputRowWordAddresses registers i).2]
      exact (hValues i).2
    have hNAddr : 1 + 2 * ((row * m + i : ℕ) : ℤ) = a := by dsimp [a, start]; ring
    have hDAddr : 2 + 2 * ((row * m + i : ℕ) : ℤ) = b := by dsimp [b, start]; ring
    simp only [outRatVec, hNAddr, hDAddr, hNum, hDen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hValueFit i).1,
      Nat.mod_eq_of_lt (hValueFit i).2, rationalWordsValue]
  · intro j hj hOut
    rw [hKeep j hj, if_neg ?_]
    have hBoundary : (start : ℤ) + src.length = ((1 + 2 * ((row + 1) * m) : ℕ) : ℤ) := by exact_mod_cast hEnd
    change j < (start : ℤ) ∨ ((1 + 2 * ((row + 1) * m) : ℕ) : ℤ) ≤ j at hOut
    rw [hBoundary]
    omega

private noncomputable def placeProfileCoordinates {α : Type*} {k m : ℕ}
    (e : Fin k ↪ Fin m) (absent : α) (values : Fin k → α) (j : Fin m) : α :=
  if h : j ∈ Set.range e then values (Classical.choose h) else absent

private theorem placeProfileCoordinates_value {k m : ℕ} (e : Fin k ↪ Fin m) (words : Fin k → RationalWords) :
    (fun j => rationalWordsValue (placeProfileCoordinates e (0, 1) words j)) =
      insertZeroCoordinates e (fun i => rationalWordsValue (words i)) := by
  classical
  funext j
  by_cases hj : j ∈ Set.range e
  · simp only [placeProfileCoordinates, insertZeroCoordinates, dif_pos hj]
  · simp [placeProfileCoordinates, insertZeroCoordinates, hj, rationalWordsValue]

private theorem outputRowSourceWords_respects {m : ℕ} (registers : Fin m → ℤ × ℤ) (Q : ℤ → Prop)
    (h : ∀ i, Q (registers i).1 ∧ Q (registers i).2) :
    ∀ j ∈ outputRowSourceWords registers, Q j := by
  intro j hj
  obtain ⟨idx, rfl⟩ := List.mem_ofFn.1 hj
  dsimp only
  split_ifs
  · exact (h _).1
  · exact (h _).2

private theorem throughEmitPlacedProfileRow {w k m : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (row : ℕ) (ptr : ℤ) (e : Fin k ↪ Fin m)
    (registers : Fin k → ℤ × ℤ) (values : Fin k → RationalWords)
    (hPtr : ptr < 0) (hPtrOne : ptr ≠ -15) (hPtrZero : ptr ≠ -28)
    (hRegisters : ∀ i, (registers i).1 < 0 ∧ (registers i).2 < 0 ∧
      (registers i).1 ≠ ptr ∧ (registers i).2 ≠ ptr)
    (hSize : 1 + 2 * ((row + 1) * m) ≤ 2 ^ (w - 1))
    (hPointer : s.memory ptr = BitVec.ofInt w ((1 + 2 * (row * m) : ℕ) : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hValues : ∀ i, s.memory (registers i).1 = BitVec.ofNat w (values i).1 ∧ s.memory (registers i).2 = BitVec.ofNat w (values i).2)
    (hValueFit : ∀ i, (values i).1 < 2 ^ w ∧ (values i).2 < 2 ^ w)
    (hCode : CodeAt P s.pc (writeIndirectWordsCode ptr (-15)
      (outputRowSourceWords (placeProfileCoordinates e (-28, -15) registers)))) :
    ∃ t, RunsThrough P ω (4 * m) s t ∧ t.pc = s.pc + 4 * m ∧ t.coin = s.coin ∧
      t.memory ptr = BitVec.ofInt w ((1 + 2 * ((row + 1) * m) : ℕ) : ℤ) ∧
      outRatVec m t.memory row = insertZeroCoordinates e (fun i => rationalWordsValue (values i)) ∧
      ∀ j : ℤ, j ≠ ptr → (j < (1 + 2 * (row * m) : ℕ) ∨ (1 + 2 * ((row + 1) * m) : ℕ) ≤ j) →
        t.memory j = s.memory j := by
  classical
  let R := placeProfileCoordinates e (-28, -15) registers
  let V := placeProfileCoordinates e (0, 1) values
  have hSources : ∀ j ∈ outputRowSourceWords R, j < 0 ∧ j ≠ ptr := by
    apply outputRowSourceWords_respects
    intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hRegisters (Classical.choose h)
      simpa only [R, placeProfileCoordinates, dif_pos h] using And.intro (And.intro h₁ h₃) (And.intro h₂ h₄)
    · simpa only [R, placeProfileCoordinates, dif_neg h] using
        And.intro (And.intro (by decide : (-28 : ℤ) < 0) hPtrZero.symm)
          (And.intro (by decide : (-15 : ℤ) < 0) hPtrOne.symm)
  have hData (i : Fin m) : s.memory (R i).1 = BitVec.ofNat w (V i).1 ∧
      s.memory (R i).2 = BitVec.ofNat w (V i).2 := by
    by_cases h : i ∈ Set.range e
    · simpa only [R, V, placeProfileCoordinates, dif_pos h] using hValues (Classical.choose h)
    · have hOne' : s.memory (-15) = BitVec.ofNat w 1 := by
        rw [← BitVec.ofInt_natCast w 1]
        exact hOne
      have hZero' : s.memory (-28) = BitVec.ofNat w 0 := hZero
      simpa only [R, V, placeProfileCoordinates, dif_neg h] using And.intro hZero' hOne'
  have hFits (i : Fin m) : (V i).1 < 2 ^ w ∧ (V i).2 < 2 ^ w := by
    by_cases h : i ∈ Set.range e
    · simpa only [V, placeProfileCoordinates, dif_pos h] using hValueFit (Classical.choose h)
    · simp only [V, placeProfileCoordinates, dif_neg h]
      exact ⟨by positivity, one_lt_pow₀ (by decide) hw.ne'⟩
  have h := throughWriteRationalOutputRow hw P ω s row ptr R V hPtr hPtrOne hSources hSize hPointer hOne hData hFits hCode
  simpa only [V, placeProfileCoordinates_value] using h

private noncomputable def appendRestoredProfileRowCode {d m : ℕ} (entry : ℕ) (ptr : ℤ)
    (accumulator seed : ℤ × ℤ) (e : Fin (d + 1) ↪ Fin m) (coordinates : Fin d → ℤ × ℤ) : List Instr :=
  copyRegisterPairCode accumulator.1 accumulator.2 seed.1 seed.2 ++
    saveProfileRowCode accumulator (entry + 2) (List.ofFn coordinates) ++
    writeIndirectWordsCode ptr (-15) (outputRowSourceWords
      (placeProfileCoordinates e (-28, -15) (Fin.snoc coordinates accumulator)))

private theorem throughAppendRestoredProfileRow {w v d m : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (src row exponent : ℕ) (ptr : ℤ)
    (accumulator seed : ℤ × ℤ) (e : Fin (d + 1) ↪ Fin m) (coordinates : Fin d → ℤ × ℤ)
    (initial : RationalWords) (raw : Fin d → RationalWords)
    (hAcc₀ : accumulator.1 < -31) (hAcc₁ : accumulator.2 < -31) (hAcc : accumulator.1 ≠ accumulator.2)
    (hSeed₀ : seed.1 ≠ accumulator.1 ∧ seed.1 ≠ accumulator.2)
    (hSeed₁ : seed.2 ≠ accumulator.1 ∧ seed.2 ≠ accumulator.2)
    (hPtr : ptr < -31) (hPtrAcc₀ : ptr ≠ accumulator.1) (hPtrAcc₁ : ptr ≠ accumulator.2)
    (hCoordinates : ∀ j ∈ flattenedRegisterPairs (List.ofFn coordinates),
      j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2 ∧ j ≠ ptr)
    (hDistinct : (flattenedRegisterPairs (List.ofFn coordinates)).Nodup)
    (hCode : CodeAt P s.pc (appendRestoredProfileRowCode s.pc ptr accumulator seed e coordinates))
    (hAddress : src + 2 * d ≤ 2 ^ (w - 1)) (hArith : exponent + v * d ≤ w - 1)
    (hInitial : initial.1 < 2 ^ exponent ∧ initial.2 < 2 ^ exponent) (hInitialDen : 0 < initial.2)
    (hRawFits : ∀ i, (raw i).1 < 2 ^ v ∧ (raw i).2 < 2 ^ v)
    (hSrc : s.memory (-18) = BitVec.ofInt w (src : ℤ))
    (hRaw : ∀ i : Fin d, s.memory ((src : ℤ) + 2 * (i.val : ℤ)) = BitVec.ofNat w (raw i).1 ∧
      s.memory ((src : ℤ) + 2 * (i.val : ℤ) + 1) = BitVec.ofNat w (raw i).2)
    (hValue₀ : s.memory seed.1 = BitVec.ofNat w initial.1) (hValue₁ : s.memory seed.2 = BitVec.ofNat w initial.2)
    (hDst : 1 + 2 * ((row + 1) * m) ≤ 2 ^ (w - 1))
    (hPointer : s.memory ptr = BitVec.ofInt w ((1 + 2 * (row * m) : ℕ) : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ 2 + 24 * d + 4 * m, ∃ t, RunsThrough P ω steps s t ∧
      t.pc = s.pc + 2 + 26 * d + 4 * m ∧ t.coin = s.coin ∧
      t.memory (-18) = BitVec.ofInt w ((src + 2 * d : ℕ) : ℤ) ∧
      t.memory ptr = BitVec.ofInt w ((1 + 2 * ((row + 1) * m) : ℕ) : ℤ) ∧
      outRatVec m t.memory row = insertZeroCoordinates e (Fin.snoc (fun i => rationalWordsValue (raw i))
        (max 0 (rationalWordsValue initial - ∑ i, rationalWordsValue (raw i)))) ∧
      (∀ j : ℤ, 0 ≤ j → (j < (1 + 2 * (row * m) : ℕ) ∨ (1 + 2 * ((row + 1) * m) : ℕ) ≤ j) →
        t.memory j = s.memory j) ∧
      t.memory (-15) = BitVec.ofInt w 1 ∧ t.memory (-28) = 0 ∧ (t.memory (-16)).toInt < 0 ∧
      ∀ j : ℤ, j < -31 → j ≠ ptr → j ≠ accumulator.1 → j ≠ accumulator.2 →
        j ∉ flattenedRegisterPairs (List.ofFn coordinates) → t.memory j = s.memory j := by
  have hw : 0 < w := hv.trans_le hvw
  let regs := List.ofFn coordinates
  let parts := List.ofFn raw
  let placed : Fin (d + 1) → ℤ × ℤ := Fin.snoc coordinates accumulator
  let seedCode := copyRegisterPairCode accumulator.1 accumulator.2 seed.1 seed.2
  let prepareCode := saveProfileRowCode accumulator (s.pc + 2) regs
  let emitCode := writeIndirectWordsCode ptr (-15) (outputRowSourceWords (placeProfileCoordinates e (-28, -15) placed))
  obtain ⟨hSeed, hTail⟩ := (show CodeAt P s.pc (seedCode ++ (prepareCode ++ emitCode)) from hCode).split
  obtain ⟨hPrepare, hEmit⟩ := hTail.split
  obtain ⟨a, hSeedRun, hSeedPc, hSeedCoin, hA₀, hA₁, hSeedKeep⟩ := throughCopyRegisterPair P ω s
    accumulator.1 accumulator.2 seed.1 seed.2 hAcc (by omega) (by omega) hSeed₀ hSeed₁ hZero hSeed
  have hPrepare' : CodeAt P a.pc (saveProfileRowCode accumulator a.pc regs) := by rw [hSeedPc]; exact hPrepare
  have hParts : parts.length = d := List.length_ofFn
  have hRegs : regs.length = d := List.length_ofFn
  have hWordBound : ∀ q ∈ parts, q.1 < 2 ^ v ∧ q.2 < 2 ^ v := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact hRawFits i
  have hRead (i : ℕ) (hi : i < parts.length) :
      a.memory ((src : ℤ) + 2 * (i : ℤ)) = BitVec.ofNat w (parts.getD i (0, 1)).1 ∧
      a.memory ((src : ℤ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (parts.getD i (0, 1)).2 := by
    rw [hSeedKeep _ (by omega) (by omega), hSeedKeep _ (by omega) (by omega), List.getD_eq_getElem _ _ hi]
    simpa only [parts, List.getElem_ofFn] using hRaw ⟨i, hParts ▸ hi⟩
  have hRegsSafe (j : ℤ) (hj : j ∈ flattenedRegisterPairs regs) :
      j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2 := by
    obtain ⟨h₀, h₁, h₂, _⟩ := hCoordinates j hj
    exact ⟨h₀, h₁, h₂⟩
  obtain ⟨steps, hSteps, mid, hRun, hMidPc, hMidCoin, hMidSrc, hMidRow, hMid₀, hMid₁, hMidKeep, hMidOne,
    hMidZero, hMidJump, hScratch⟩ := throughSaveProfileRow hv hw P ω a src exponent accumulator regs initial parts
      hAcc₀ hAcc₁ hAcc hRegsSafe hDistinct (hRegs.trans hParts.symm) hPrepare'
      (by simpa only [hParts] using hAddress) (by simpa only [hParts] using hArith) hInitial hWordBound
      (by rwa [hSeedKeep (-18) (by omega) (by omega)]) hRead (hA₀.trans hValue₀) (hA₁.trans hValue₁)
      (by rwa [hSeedKeep (-15) (by omega) (by omega)]) (by rwa [hSeedKeep (-28) (by omega) (by omega)])
      (by rwa [hSeedKeep (-16) (by omega) (by omega)])
  let values : Fin (d + 1) → RationalWords :=
    Fin.snoc (fun i => normalizeRationalPair (raw i)) (parts.foldl clippedRationalPair initial)
  have hEmit' : CodeAt P mid.pc emitCode := by
    rw [hMidPc, hSeedPc]
    have hSeedLen : seedCode.length = 2 := rfl
    simpa only [hSeedLen, prepareCode, saveProfileRowCode_length, hRegs, hParts] using hEmit
  have hPlacedFits (i : Fin (d + 1)) : (placed i).1 < 0 ∧ (placed i).2 < 0 ∧
      (placed i).1 ≠ ptr ∧ (placed i).2 ≠ ptr := by
    induction i using Fin.lastCases with
    | last =>
      simp only [placed, Fin.snoc_last]
      exact ⟨by omega, by omega, hPtrAcc₀.symm, hPtrAcc₁.symm⟩
    | cast i =>
      simp only [placed, Fin.snoc_castSucc]
      have hi : coordinates i ∈ regs := List.mem_ofFn.2 ⟨i, rfl⟩
      have hCoord₀ := hCoordinates (coordinates i).1 (List.mem_flatMap.2 ⟨coordinates i, hi, List.mem_cons_self⟩)
      have hCoord₁ := hCoordinates (coordinates i).2 (List.mem_flatMap.2 ⟨coordinates i, hi, by simp⟩)
      exact ⟨by have h := hCoord₀.1; omega, by have h := hCoord₁.1; omega, hCoord₀.2.2.2, hCoord₁.2.2.2⟩
  have hPlacedValues (i : Fin (d + 1)) :
      mid.memory (placed i).1 = BitVec.ofNat w (values i).1 ∧ mid.memory (placed i).2 = BitVec.ofNat w (values i).2 := by
    induction i using Fin.lastCases with
    | last =>
      simp only [placed, values, Fin.snoc_last]
      exact ⟨hMid₀, hMid₁⟩
    | cast i =>
      have hiRegs : i.val < regs.length := hRegs.symm ▸ i.isLt
      have hiParts : i.val < parts.length := hParts.symm ▸ i.isLt
      have hPair := hMidRow.get hiRegs hiParts
      simpa only [placed, values, Fin.snoc_castSucc, regs, parts, List.get_eq_getElem, List.getElem_ofFn] using hPair
  have hPlacedBound (i : Fin (d + 1)) : (values i).1 < 2 ^ w ∧ (values i).2 < 2 ^ w := by
    induction i using Fin.lastCases with
    | last =>
      have hFold := clippedRationalFoldBounds hv initial parts hInitial hWordBound
      have hExp : exponent + v * parts.length ≤ w := by rw [hParts]; omega
      simp only [values, Fin.snoc_last]
      exact ⟨hFold.1.trans_le (Nat.pow_le_pow_right (by decide) hExp),
        hFold.2.trans_le (Nat.pow_le_pow_right (by decide) hExp)⟩
    | cast i =>
      simp only [values, Fin.snoc_castSucc, normalizeRationalPair]
      have hFit := hRawFits i
      have hB : (2 : ℕ) ^ v ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hvw
      refine ⟨?_, max_lt_iff.2 ⟨hFit.2.trans_le hB, one_lt_pow₀ (by decide) hw.ne'⟩⟩
      split_ifs
      · positivity
      · exact hFit.1.trans_le hB
  have hNoPtr : ptr ∉ flattenedRegisterPairs regs := fun h => (hCoordinates ptr h).2.2.2 rfl
  have hMidDst : mid.memory ptr = BitVec.ofInt w ((1 + 2 * (row * m) : ℕ) : ℤ) := by
    rw [hScratch ptr hPtr hPtrAcc₀ hPtrAcc₁ hNoPtr, hSeedKeep ptr hPtrAcc₀ hPtrAcc₁, hPointer]
  obtain ⟨t, hWrite, hPC, hCoin, hDstOut, hRow, hOutKeep⟩ := throughEmitPlacedProfileRow hw P ω mid row ptr e
    placed values (by omega) (by omega) (by omega) hPlacedFits hDst hMidDst hMidOne hMidZero hPlacedValues
    hPlacedBound hEmit'
  have hValues : (fun i => rationalWordsValue (values i)) =
      Fin.snoc (fun i => rationalWordsValue (raw i))
        (max 0 (rationalWordsValue initial - ∑ i, rationalWordsValue (raw i))) := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [values, Fin.snoc_last, rationalPairsFoldValue _ _ hInitialDen]
      simp [parts, List.map_ofFn, Fin.sum_ofFn]
    | cast i =>
      simp only [values, Fin.snoc_castSucc]
      exact (normalizedRationalValue (raw i).1 (raw i).2).1
  have hOutsideNegative (j : ℤ) (hj : j < 0) (hJ : j ≠ ptr) : t.memory j = mid.memory j := by
    refine hOutKeep j hJ (Or.inl ?_)
    have hPos : 0 < (1 + 2 * (row * m) : ℕ) := by omega
    exact hj.trans (by exact_mod_cast hPos)
  refine ⟨2 + steps + 4 * m, by rw [hParts] at hSteps; omega, t, (hSeedRun.trans hRun).trans hWrite,
    ?_, hCoin.trans (hMidCoin.trans hSeedCoin), ?_, hDstOut, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPC, hMidPc, hSeedPc, hParts]
  · rw [hOutsideNegative (-18) (by decide) (by omega), hMidSrc, hParts]
  · rw [hRow, hValues]
  · intro j hj hRange
    rw [hOutKeep j (by omega) hRange, hMidKeep j hj, hSeedKeep j (by omega) (by omega)]
  · rw [hOutsideNegative (-15) (by decide) (by omega), hMidOne]
  · rw [hOutsideNegative (-28) (by decide) (by omega), hMidZero]
  · rw [hOutsideNegative (-16) (by decide) (by omega)]
    exact hMidJump
  · intro j hj hJ hJ₀ hJ₁ hJ₂
    rw [hOutsideNegative j (by omega) hJ, hScratch j hj hJ₀ hJ₁ hJ₂, hSeedKeep j hJ₀ hJ₁]

private theorem appendRestoredProfileRowCode_length {d m : ℕ} (entry : ℕ) (ptr : ℤ)
    (accumulator seed : ℤ × ℤ) (e : Fin (d + 1) ↪ Fin m) (coordinates : Fin d → ℤ × ℤ) :
    (appendRestoredProfileRowCode entry ptr accumulator seed e coordinates).length = 2 + 26 * d + 4 * m := by
  have hp : (copyRegisterPairCode accumulator.1 accumulator.2 seed.1 seed.2).length = 2 := rfl
  simp only [appendRestoredProfileRowCode, List.length_append, hp, saveProfileRowCode_length, List.length_ofFn,
    writeIndirectWordsCode_length, outputRowSourceWords_length]
  omega

private structure ProfileOutputRegisters (d : ℕ) where
  pointer : ℤ
  remaining : ℤ
  accumulator : ℤ × ℤ
  shift : ℤ × ℤ
  coordinates : Fin d → ℤ × ℤ
  pointerDeep : pointer < -31
  pointerAccNum : pointer ≠ accumulator.1
  pointerAccDen : pointer ≠ accumulator.2
  accumulatorNumDeep : accumulator.1 < -31
  accumulatorDenDeep : accumulator.2 < -31
  accumulatorDistinct : accumulator.1 ≠ accumulator.2
  coordinateWords : ∀ j ∈ flattenedRegisterPairs (List.ofFn coordinates),
    j < -31 ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2 ∧ j ≠ pointer
  coordinateWordsDistinct : (flattenedRegisterPairs (List.ofFn coordinates)).Nodup
  stableRegisters : ∀ j ∈ [remaining, shift.1, shift.2],
    j < -31 ∧ j ≠ pointer ∧ j ≠ accumulator.1 ∧ j ≠ accumulator.2 ∧
      j ∉ flattenedRegisterPairs (List.ofFn coordinates)
  remainingShiftNum : remaining ≠ shift.1
  remainingShiftDen : remaining ≠ shift.2

private noncomputable def restoredWordProfile {d m : ℕ} (e : Fin (d + 1) ↪ Fin m)
    (shift : RationalWords) (coords : Fin d → RationalWords) : Fin m → ℝ :=
  insertZeroCoordinates e (Fin.snoc (fun i => rationalWordsValue (coords i))
    (max 0 (rationalWordsValue shift - ∑ i, rationalWordsValue (coords i))))

private noncomputable def appendRestoredProfilesCode {d m : ℕ} (entry exit : ℕ)
    (e : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d) : List Instr :=
  [.bltz reg.remaining exit] ++
    appendRestoredProfileRowCode (entry + 1) reg.pointer reg.accumulator reg.shift e reg.coordinates ++
    decrementAndRepeatCode reg.remaining entry

private def outputRowStart (m row : ℕ) : ℕ := 1 + 2 * (row * m)

private theorem outputRowStart_mono (m : ℕ) : Monotone (outputRowStart m) := by
  intro a b hab
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hab)) 1

private theorem outRatVec_of_unchanged_prefix {w m r count : ℕ} {before after : ℤ → BitVec w}
    (hr : r < count) (h : ∀ j : ℤ, 0 ≤ j → j < (outputRowStart m count : ℤ) → after j = before j) :
    outRatVec m after r = outRatVec m before r := by
  funext i
  have hMul : (r + 1) * m ≤ count * m := Nat.mul_le_mul_right _ (by omega)
  have hi : r * m + i.val < count * m := by rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hi' : ((r * m + i.val : ℕ) : ℤ) < ((count * m : ℕ) : ℤ) := by exact_mod_cast hi
  unfold outputRowStart at h
  unfold outRatVec
  rw [h _ (by positivity) (by push_cast at *; omega), h _ (by positivity) (by push_cast at *; omega)]

private theorem throughAppendRestoredProfiles {w v d m : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    (P : List Instr) (ω : Coins) (entry exit src first exponent : ℕ) (initial : ExecutionPoint w)
    (e : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d)
    (shift : RationalWords) (rows : List (Fin d → RationalWords))
    (hCode : CodeAt P entry (appendRestoredProfilesCode entry exit e reg))
    (hEntry : initial.pc = entry) (hClock : rows.length ≤ 2 ^ (w - 1))
    (hSrcFit : src + 2 * d * rows.length ≤ 2 ^ (w - 1))
    (hSeparate : outputRowStart m (first + rows.length) ≤ src)
    (hArith : exponent + v * d ≤ w - 1)
    (hShiftSize : shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent) (hShiftDen : 0 < shift.2)
    (hRawFits : ∀ q ∈ rows, ∀ i, (q i).1 < 2 ^ v ∧ (q i).2 < 2 ^ v)
    (hRaw : ∀ r < rows.length, ∀ i : Fin d,
      initial.memory ((src : ℤ) + 2 * ((r * d + i.val : ℕ) : ℤ)) =
        BitVec.ofNat w (rows.getD r (fun _ => (0, 1)) i).1 ∧
      initial.memory ((src : ℤ) + 2 * ((r * d + i.val : ℕ) : ℤ) + 1) =
        BitVec.ofNat w (rows.getD r (fun _ => (0, 1)) i).2)
    (hCounter : initial.memory reg.remaining = BitVec.ofInt w ((rows.length : ℤ) - 1))
    (hSrc : initial.memory (-18) = BitVec.ofInt w (src : ℤ))
    (hDst : initial.memory reg.pointer = BitVec.ofInt w (outputRowStart m first : ℤ))
    (hShift₀ : initial.memory reg.shift.1 = BitVec.ofNat w shift.1)
    (hShift₁ : initial.memory reg.shift.2 = BitVec.ofNat w shift.2)
    (hOne : initial.memory (-15) = BitVec.ofInt w 1) (hZero : initial.memory (-28) = 0)
    (hJump : (initial.memory (-16)).toInt < 0) :
    ∃ steps ≤ (5 + 24 * d + 4 * m) * rows.length + 1, ∃ out,
      RunsThrough P ω steps initial ⟨exit, initial.coin, out⟩ ∧
      out reg.pointer = BitVec.ofInt w (outputRowStart m (first + rows.length) : ℤ) ∧
      (∀ r < rows.length, outRatVec m out (first + r) = restoredWordProfile e shift (rows.getD r (fun _ => (0, 1)))) ∧
      (∀ j : ℤ, 0 ≤ j → (j < (outputRowStart m first : ℤ) ∨
        (outputRowStart m (first + rows.length) : ℤ) ≤ j) → out j = initial.memory j) ∧
      out (-15) = BitVec.ofInt w 1 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      (∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
        j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) → out j = initial.memory j) := by
  classical
  have hw := hv.trans_le hvw
  let dataRow (r : ℕ) := rows.getD r (fun _ => (0, 1))
  let writeCode := appendRestoredProfileRowCode (entry + 1) reg.pointer reg.accumulator reg.shift e reg.coordinates
  obtain ⟨hHead, hTail⟩ := (show CodeAt P entry ([.bltz reg.remaining exit] ++ (writeCode ++
    decrementAndRepeatCode reg.remaining entry)) from hCode).split
  obtain ⟨hWrite, hFooter⟩ := hTail.split
  have hTest : P.getD entry Instr.halt = .bltz reg.remaining exit := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hHead 0 Nat.zero_lt_one
  have hRemaining := reg.stableRegisters reg.remaining List.mem_cons_self
  have hSeedA := reg.stableRegisters reg.shift.1 (by simp)
  have hSeedB := reg.stableRegisters reg.shift.2 (by simp)
  let Inv (remaining : ℕ) (s : ExecutionPoint w) : Prop :=
    let produced := rows.length - remaining
    remaining ≤ rows.length ∧ s.pc = entry ∧ s.coin = initial.coin ∧
    s.memory reg.remaining = BitVec.ofInt w ((remaining : ℤ) - 1) ∧
    s.memory (-18) = BitVec.ofInt w ((src + 2 * d * produced : ℕ) : ℤ) ∧
    s.memory reg.pointer = BitVec.ofInt w (outputRowStart m (first + produced) : ℤ) ∧
    s.memory reg.shift.1 = BitVec.ofNat w shift.1 ∧ s.memory reg.shift.2 = BitVec.ofNat w shift.2 ∧
    s.memory (-15) = BitVec.ofInt w 1 ∧ s.memory (-28) = 0 ∧ (s.memory (-16)).toInt < 0 ∧
    (∀ r < produced, outRatVec m s.memory (first + r) = restoredWordProfile e shift (dataRow r)) ∧
    (∀ j : ℤ, 0 ≤ j → (j < (outputRowStart m first : ℤ) ∨
      (outputRowStart m (first + produced) : ℤ) ≤ j) → s.memory j = initial.memory j) ∧
    (∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
      j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) → s.memory j = initial.memory j)
  have hStart : Inv rows.length initial := by
    dsimp only [Inv]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact ⟨le_rfl, hEntry, True.intro, hCounter, hSrc, hDst, hShift₀, hShift₁, hOne, hZero, hJump,
      fun _ hr => (Nat.not_lt_zero _ hr).elim, fun _ _ _ => True.intro, fun _ _ _ _ _ _ _ => True.intro⟩
  have hAdvance (n : ℕ) (s : ExecutionPoint w) (hInv : Inv (n + 1) s) :
      ∃ steps ≤ 2 + 24 * d + 4 * m + 2, ∃ t, RunsThrough P ω steps ⟨entry + 1, s.coin, s.memory⟩ t ∧ Inv n t := by
    let k := rows.length - (n + 1)
    let location := src + 2 * d * k
    let row := first + k
    obtain ⟨hn, hPC, hCoin, hRem, hLoc, hPtr, hShiftNum, hShiftDen', hOne', hZero', hJump', hRows, hKeep, hOldDeep⟩ := hInv
    change ∀ j : ℤ, 0 ≤ j → (j < (outputRowStart m first : ℤ) ∨ (outputRowStart m row : ℤ) ≤ j) →
      s.memory j = initial.memory j at hKeep
    have hk : k < rows.length := by dsimp [k]; omega
    have hkNext : rows.length - n = k + 1 := by dsimp [k]; omega
    have hRowNext : row + 1 = first + (k + 1) := by dsimp [row]; omega
    have hKLe : k + 1 ≤ rows.length := Nat.succ_le_of_lt hk
    have hLocFit : location + 2 * d ≤ 2 ^ (w - 1) := by
      have hMul := Nat.mul_le_mul_left (2 * d) hKLe
      dsimp only [location]
      rw [Nat.mul_succ] at hMul
      omega
    have hRowEnd : outputRowStart m (row + 1) ≤ src := by
      exact ((outputRowStart_mono m) (show row + 1 ≤ first + rows.length by rw [hRowNext]; omega)).trans hSeparate
    have hRowLo : outputRowStart m row ≤ src :=
      ((outputRowStart_mono m) (Nat.le_succ row)).trans hRowEnd
    have hRowFit : outputRowStart m (row + 1) ≤ 2 ^ (w - 1) := hRowEnd.trans (by omega)
    have hInput (i : Fin d) :
        s.memory ((location : ℤ) + 2 * (i.val : ℤ)) = BitVec.ofNat w (dataRow k i).1 ∧
        s.memory ((location : ℤ) + 2 * (i.val : ℤ) + 1) = BitVec.ofNat w (dataRow k i).2 := by
      have hAddr : (location : ℤ) + 2 * (i.val : ℤ) = (src : ℤ) + 2 * ((k * d + i.val : ℕ) : ℤ) := by
        dsimp [location]
        ring
      have hLower : (outputRowStart m row : ℤ) ≤ (src : ℤ) := by exact_mod_cast hRowLo
      rw [hAddr, hKeep ((src : ℤ) + 2 * ((k * d + i.val : ℕ) : ℤ)) (by positivity) (Or.inr (by omega)),
        hKeep ((src : ℤ) + 2 * ((k * d + i.val : ℕ) : ℤ) + 1) (by positivity) (Or.inr (by omega))]
      exact hRaw k hk i
    obtain ⟨taken, hTaken, written, hRun, hWritePc, hWriteCoin, hWriteSrc, hWriteDst, hWriteRow,
      hWriteKeep, hWriteOne, hWriteZero, hWriteJump, hWriteScratch⟩ :=
      throughAppendRestoredProfileRow hv hvw P ω ⟨entry + 1, s.coin, s.memory⟩ location row exponent reg.pointer
        reg.accumulator reg.shift e reg.coordinates shift (dataRow k)
        reg.accumulatorNumDeep reg.accumulatorDenDeep reg.accumulatorDistinct
        ⟨hSeedA.2.2.1, hSeedA.2.2.2.1⟩ ⟨hSeedB.2.2.1, hSeedB.2.2.2.1⟩ reg.pointerDeep
        reg.pointerAccNum reg.pointerAccDen reg.coordinateWords reg.coordinateWordsDistinct hWrite hLocFit
        hArith hShiftSize hShiftDen (hRawFits _ (by
          dsimp [dataRow]
          rw [List.getD_eq_getElem _ _ hk]
          exact List.getElem_mem hk)) hLoc hInput hShiftNum hShiftDen' hRowFit hPtr hOne' hZero' hJump'
    have hTailCode : CodeAt P written.pc (decrementAndRepeatCode reg.remaining entry) := by
      rw [hWritePc]
      simpa only [writeCode, appendRestoredProfileRowCode_length, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.add_assoc] using hFooter
    have hVal : written.memory reg.remaining = BitVec.ofInt w (n : ℤ) := by
      rw [hWriteScratch _ hRemaining.1 hRemaining.2.1 hRemaining.2.2.1 hRemaining.2.2.2.1 hRemaining.2.2.2.2,
        hRem, show (((n + 1 : ℕ) : ℤ) - 1) = n by omega]
    have hAgain := throughDecrementAndRepeat P ω written reg.remaining entry (n : ℤ) (by have h := hRemaining.1; omega)
      hVal hWriteOne hWriteJump hTailCode
    let t : ExecutionPoint w := ⟨entry, written.coin, fun j =>
      if j = reg.remaining then BitVec.ofInt w ((n : ℤ) - 1) else written.memory j⟩
    have hTKeep (j : ℤ) (hj : j ≠ reg.remaining) : t.memory j = written.memory j := by
      simp only [t, if_neg hj]
    have hTPos (j : ℤ) (hj : 0 ≤ j) : t.memory j = written.memory j := hTKeep j (by have h := hRemaining.1; omega)
    have hMEnd : (outputRowStart m row : ℤ) ≤ (outputRowStart m (row + 1) : ℤ) := by
      exact_mod_cast (outputRowStart_mono m) (Nat.le_succ row)
    refine ⟨taken + 2, by omega, t, hRun.trans hAgain, ?_⟩
    dsimp only [Inv]
    rw [hkNext]
    refine ⟨by omega, rfl, hWriteCoin.trans hCoin, by simp [t], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTKeep (-18) (by have h := hRemaining.1; omega), hWriteSrc]
      congr 2
      dsimp [location]
      rw [Nat.mul_succ]
      omega
    · rw [hTKeep _ hRemaining.2.1.symm]
      simpa only [outputRowStart, hRowNext] using hWriteDst
    · rw [hTKeep _ reg.remainingShiftNum.symm,
        hWriteScratch _ hSeedA.1 hSeedA.2.1 hSeedA.2.2.1 hSeedA.2.2.2.1 hSeedA.2.2.2.2]
      exact hShiftNum
    · rw [hTKeep _ reg.remainingShiftDen.symm,
        hWriteScratch _ hSeedB.1 hSeedB.2.1 hSeedB.2.2.1 hSeedB.2.2.2.1 hSeedB.2.2.2.2]
      exact hShiftDen'
    · exact (hTKeep (-15) (by have h := hRemaining.1; omega)).trans hWriteOne
    · exact (hTKeep (-28) (by have h := hRemaining.1; omega)).trans hWriteZero
    · rw [hTKeep (-16) (by have h := hRemaining.1; omega)]
      exact hWriteJump
    · intro r hr
      have hSame : outRatVec m t.memory (first + r) = outRatVec m written.memory (first + r) := by
        funext i
        unfold outRatVec
        rw [hTPos _ (by positivity), hTPos _ (by positivity)]
      rw [hSame]
      by_cases hOld : r < k
      · rw [outRatVec_of_unchanged_prefix (show first + r < row by dsimp [row]; omega)
          (fun j hj hBefore => hWriteKeep j hj (Or.inl hBefore)), hRows r hOld]
      · have hEq : r = k := by omega
        subst r
        exact hWriteRow
    · intro j hj hOutside
      rw [hTPos j hj]
      have hRange : j < (outputRowStart m row : ℤ) ∨ (outputRowStart m (row + 1) : ℤ) ≤ j := by
        rcases hOutside with h | h
        · left
          exact h.trans_le (by exact_mod_cast (outputRowStart_mono m) (show first ≤ row by dsimp [row]; omega))
        · right
          simpa only [hRowNext] using h
      rw [hWriteKeep j hj hRange]
      exact hKeep j hj (hOutside.imp id (fun h => hMEnd.trans (by simpa only [hRowNext] using h)))
    · intro j hj hctr hptr hacc₀ hacc₁ hn
      rw [hTKeep j hctr, hWriteScratch j hj hptr hacc₀ hacc₁ hn]
      exact hOldDeep j hj hctr hptr hacc₀ hacc₁ hn
  obtain ⟨steps, hs, t, ht, hRuns⟩ := throughInvariantCountedLoop hw P ω entry exit reg.remaining
    (2 + 24 * d + 4 * m + 2) Inv hTest rows.length hClock
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.2.1) hAdvance initial hStart
  obtain ⟨_, _, hCoin, _, _, hPointer, _, _, hOne', hZero', hJump', hRows, hKeep, hDeep⟩ := ht
  rw [hCoin] at hRuns
  refine ⟨steps, ?_, t.memory, hRuns, ?_, ?_, ?_, hOne', hZero', hJump', hDeep⟩
  · rw [show 2 + 24 * d + 4 * m + 2 + 1 = 5 + 24 * d + 4 * m by omega] at hs
    exact hs
  · simpa only [Nat.sub_zero] using hPointer
  · simpa only [Nat.sub_zero, dataRow] using hRows
  · simpa only [Nat.sub_zero] using hKeep

private def guestProfileWordPair {v d : ℕ} (memory : ℤ → BitVec v) (row : ℕ) (i : Fin d) : RationalWords :=
  ((memory (1 + 2 * ((row * d + i.val : ℕ) : ℤ))).toNat, (memory (2 + 2 * ((row * d + i.val : ℕ) : ℤ))).toNat)

private theorem guestProfileWordPair_value {v d : ℕ} (memory : ℤ → BitVec v) (row : ℕ) :
    (fun i : Fin d => rationalWordsValue (guestProfileWordPair memory row i)) = outRatVec d memory row := rfl

private def guestProfileRows {v : ℕ} (d : ℕ) (memory : ℤ → BitVec v) : List (Fin d → RationalWords) :=
  List.ofFn fun r : Fin (outCount memory) => guestProfileWordPair memory r.val

private theorem guestProfileRows_length {v : ℕ} (d : ℕ) (memory : ℤ → BitVec v) :
    (guestProfileRows d memory).length = outCount memory := List.length_ofFn

private theorem guestProfileRows_getD {v : ℕ} (d : ℕ) (memory : ℤ → BitVec v) (r : ℕ) (hr : r < outCount memory) :
    (guestProfileRows d memory).getD r (fun _ => (0, 1)) = guestProfileWordPair memory r := by
  have hr' : r < (guestProfileRows d memory).length := by rw [guestProfileRows_length]; exact hr
  rw [List.getD_eq_getElem _ _ hr']
  simp only [guestProfileRows, List.getElem_ofFn]

private theorem readEmbeddedProfileWords {v w d base : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    {guest : ℤ → BitVec v} {host : ℤ → BitVec w} (hmem : MemoryEmbeds base guest host)
    (hsize : 2 * (outCount guest * d) + 2 ≤ 2 ^ (v - 1)) (r : ℕ) (hr : r < outCount guest) (i : Fin d) :
    host ((base : ℤ) + 1 + 2 * ((r * d + i.val : ℕ) : ℤ)) =
        BitVec.ofNat w (guestProfileWordPair guest r i).1 ∧
      host ((base : ℤ) + 1 + 2 * ((r * d + i.val : ℕ) : ℤ) + 1) =
        BitVec.ofNat w (guestProfileWordPair guest r i).2 := by
  have hidx : r * d + i.val < outCount guest * d := calc
    _ < r * d + d := Nat.add_lt_add_left i.isLt _
    _ = (r + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
  have hFirst : 1 + 2 * (r * d + i.val) < 2 ^ (v - 1) := by omega
  have hSecond : 2 + 2 * (r * d + i.val) < 2 ^ (v - 1) := by omega
  have hRawNum := readEmbeddedNat hv hvw hmem (a := 1 + 2 * ((r * d + i.val : ℕ) : ℤ))
    (by positivity) (by exact_mod_cast hFirst)
  have hRawDen := readEmbeddedNat hv hvw hmem (a := 2 + 2 * ((r * d + i.val : ℕ) : ℤ))
    (by positivity) (by exact_mod_cast hSecond)
  have hBits (x : BitVec v) : x.toNat < 2 ^ w := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hvw)
  have hAddr₀ : (base : ℤ) + 1 + 2 * ((r * d + i.val : ℕ) : ℤ) =
      (base : ℤ) + (1 + 2 * ((r * d + i.val : ℕ) : ℤ)) := by ring
  have hAddr₁ : (base : ℤ) + 1 + 2 * ((r * d + i.val : ℕ) : ℤ) + 1 =
      (base : ℤ) + (2 + 2 * ((r * d + i.val : ℕ) : ℤ)) := by ring
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [hAddr₀, hRawNum]
    simp only [guestProfileWordPair, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (hBits (guest (1 + 2 * ((r * d + i.val : ℕ) : ℤ))))]
  · rw [hAddr₁, hRawDen]
    simp only [guestProfileWordPair, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (hBits (guest (2 + 2 * ((r * d + i.val : ℕ) : ℤ))))]

private def prepareGuestOutputAppendCode (remaining : ℤ) : List Instr :=
  [.load remaining (-1), .sub remaining remaining (-15), .add (-18) (-1) (-15)]

private theorem throughPrepareGuestOutputAppend {v w base : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (guest : ℤ → BitVec v) (remaining : ℤ)
    (hRemaining : remaining < -31) (hEmbedding : MemoryEmbeds base guest s.memory)
    (hBaseFit : base < 2 ^ (w - 1)) (hBase : s.memory (-1) = BitVec.ofInt w (base : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (prepareGuestOutputAppendCode remaining)) :
    ∃ t, RunsThrough P ω 3 s t ∧ t.pc = s.pc + 3 ∧ t.coin = s.coin ∧
      t.memory remaining = BitVec.ofInt w ((outCount guest : ℤ) - 1) ∧
      t.memory (-18) = BitVec.ofInt w ((base + 1 : ℕ) : ℤ) ∧
      ∀ j : ℤ, j ≠ remaining → j ≠ -18 → t.memory j = s.memory j := by
  have hw := hv.trans_le hvw
  have hp₀ : P.getD s.pc Instr.halt = .load remaining (-1) := by
    simpa [prepareGuestOutputAppendCode] using hCode 0 (by change 0 < 3; decide)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .sub remaining remaining (-15) := by
    simpa [prepareGuestOutputAppendCode] using hCode 1 (by change 1 < 3; decide)
  have hp₂ : P.getD (s.pc + 2) Instr.halt = .add (-18) (-1) (-15) := by
    simpa [prepareGuestOutputAppendCode] using hCode 2 (by change 2 < 3; decide)
  have hSigned : (s.memory (-1)).toInt = (base : ℤ) := by
    have hPow : 0 ≤ (2 : ℤ) ^ (w - 1) := by positivity
    rw [hBase, int_word hw (by omega) (by exact_mod_cast hBaseFit)]
  have hCountNat : (s.memory (base : ℤ)).toNat = outCount guest := by
    simpa only [add_zero, outCount] using readEmbeddedNat hv hvw hEmbedding (a := 0) (by decide) (by positivity)
  have hCountFit : outCount guest < 2 ^ w := (guest 0).isLt.trans_le (Nat.pow_le_pow_right (by decide) hvw)
  have hCount : s.memory (base : ℤ) = BitVec.ofInt w (outCount guest : ℤ) := by
    apply BitVec.eq_of_toNat_eq
    simp only [hCountNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCountFit]
  let mem : ℤ → BitVec w := fun j => if j = -18 then BitVec.ofInt w ((base + 1 : ℕ) : ℤ)
    else if j = remaining then BitVec.ofInt w ((outCount guest : ℤ) - 1) else s.memory j
  refine ⟨⟨s.pc + 3, s.coin, mem⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro fuel
    rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hSigned, hCount]
      rw [exec]
      simp only [hp₁, if_true, if_neg (show (-15 : ℤ) ≠ remaining by omega), hOne, word_sub]
      rw [exec]
      simp only [show s.pc + 1 + 1 = s.pc + 2 by omega, hp₂, if_neg (show (-1 : ℤ) ≠ remaining by omega),
        if_neg (show (-15 : ℤ) ≠ remaining by omega), hBase, hOne, ← BitVec.ofInt_add, Nat.cast_add, Nat.cast_one]
    congr 1
    funext j
    by_cases hj : j = remaining <;> simp [mem, hj]
  · simp only [mem, if_neg (show remaining ≠ -18 by omega), if_true]
  · simp only [mem, if_true]
  · intro j hm h18
    simp only [mem, if_neg hm, if_neg h18]

private noncomputable def appendGuestOutputCode {d m : ℕ} (entry exit : ℕ)
    (e : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d) : List Instr :=
  prepareGuestOutputAppendCode reg.remaining ++ appendRestoredProfilesCode (entry + 3) exit e reg

private theorem throughAppendGuestOutput {v w d m base : ℕ} (hv : 0 < v) (hvw : v ≤ w) (hd : 0 < d)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (guest : ℤ → BitVec v)
    (exit first exponent : ℕ) (e : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d) (shift : RationalWords)
    (hCode : CodeAt P s.pc (appendGuestOutputCode s.pc exit e reg))
    (hEmbedding : MemoryEmbeds base guest s.memory)
    (hBoundary : base + 2 ^ v ≤ 2 ^ (w - 1))
    (hGuestSize : 2 * (outCount guest * d) + 2 ≤ 2 ^ (v - 1))
    (hSeparate : outputRowStart m (first + outCount guest) ≤ base + 1) (hArith : exponent + v * d ≤ w - 1)
    (hShiftSize : shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent) (hShiftDen : 0 < shift.2)
    (hBase : s.memory (-1) = BitVec.ofInt w (base : ℤ))
    (hDest : s.memory reg.pointer = BitVec.ofInt w (outputRowStart m first : ℤ))
    (hShift₀ : s.memory reg.shift.1 = BitVec.ofNat w shift.1)
    (hShift₁ : s.memory reg.shift.2 = BitVec.ofNat w shift.2)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0) :
    ∃ steps ≤ (5 + 24 * d + 4 * m) * outCount guest + 4, ∃ out,
      RunsThrough P ω steps s ⟨exit, s.coin, out⟩ ∧
      out reg.pointer = BitVec.ofInt w (outputRowStart m (first + outCount guest) : ℤ) ∧
      (∀ r < outCount guest, outRatVec m out (first + r) = restoredWordProfile e shift (guestProfileWordPair guest r)) ∧
      (∀ j : ℤ, 0 ≤ j → (j < (outputRowStart m first : ℤ) ∨
        (outputRowStart m (first + outCount guest) : ℤ) ≤ j) → out j = s.memory j) ∧
      out (-15) = BitVec.ofInt w 1 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      (∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
        j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) → out j = s.memory j) := by
  obtain ⟨hInit, hAppend⟩ := (show CodeAt P s.pc (prepareGuestOutputAppendCode reg.remaining ++
    appendRestoredProfilesCode (s.pc + 3) exit e reg) from hCode).split
  have hCtr := reg.stableRegisters reg.remaining List.mem_cons_self
  have hSeedNum := reg.stableRegisters reg.shift.1 (by simp)
  have hSeedDen := reg.stableRegisters reg.shift.2 (by simp)
  have hPage : (2 : ℕ) ^ (v - 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have hBound : base < 2 ^ (w - 1) := by
    have h : (0 : ℕ) < 2 ^ v := by positivity
    omega
  obtain ⟨mid, hMidRun, hMidPC, hMidCoin, hMidN, hMidSrc, hMidKeep⟩ := throughPrepareGuestOutputAppend hv hvw P ω s
    guest reg.remaining hCtr.1 hEmbedding hBound hBase hOne hInit
  let rows := guestProfileRows d guest
  have hLen : rows.length = outCount guest := guestProfileRows_length d guest
  have hClock : rows.length ≤ 2 ^ (w - 1) := by
    have hN : outCount guest ≤ outCount guest * d := Nat.le_mul_of_pos_right _ hd
    omega
  have hSrcCap : base + 1 + 2 * d * rows.length ≤ 2 ^ (w - 1) := by
    have hEq : 2 * d * rows.length = 2 * (outCount guest * d) := by rw [hLen]; ring
    rw [hEq]
    omega
  have hRead (r : ℕ) (hr : r < rows.length) (i : Fin d) :
      mid.memory ((↑(base + 1 : ℕ) : ℤ) + 2 * ((r * d + i.val : ℕ) : ℤ)) =
        BitVec.ofNat w (rows.getD r (fun _ => (0, 1)) i).1 ∧
      mid.memory ((↑(base + 1 : ℕ) : ℤ) + 2 * ((r * d + i.val : ℕ) : ℤ) + 1) =
        BitVec.ofNat w (rows.getD r (fun _ => (0, 1)) i).2 := by
    have hPositive (j : ℤ) (hj : 0 ≤ j) : mid.memory j = s.memory j :=
      hMidKeep j (by have h := hCtr.1; omega) (by omega)
    have hRow : rows.getD r (fun _ => (0, 1)) = guestProfileWordPair guest r :=
      guestProfileRows_getD d guest r (hLen ▸ hr)
    rw [hPositive _ (by positivity), hPositive _ (by positivity), hRow]
    simpa only [Nat.cast_add, Nat.cast_one] using readEmbeddedProfileWords hv hvw hEmbedding hGuestSize r (hLen ▸ hr) i
  have hRawFit (x : Fin d → RationalWords) (hx : x ∈ rows) (i : Fin d) :
      (x i).1 < 2 ^ v ∧ (x i).2 < 2 ^ v := by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨(guest _).isLt, (guest _).isLt⟩
  obtain ⟨used, hTime, out, hRun, hPtr, hRows, hKeep, hMemOne, hMemZero, hMemJump, hDeep⟩ :=
    throughAppendRestoredProfiles hv hvw P ω (s.pc + 3) exit
    (base + 1) first exponent mid e reg shift rows hAppend hMidPC hClock hSrcCap (by simpa only [hLen] using hSeparate)
    hArith hShiftSize hShiftDen hRawFit hRead (by simpa only [hLen] using hMidN) hMidSrc
    ((hMidKeep _ hCtr.2.1.symm (by have h := reg.pointerDeep; omega)).trans hDest)
    ((hMidKeep _ reg.remainingShiftNum.symm (by have h := hSeedNum.1; omega)).trans hShift₀)
    ((hMidKeep _ reg.remainingShiftDen.symm (by have h := hSeedDen.1; omega)).trans hShift₁)
    ((hMidKeep _ (by have h := hCtr.1; omega) (by decide)).trans hOne)
    ((hMidKeep _ (by have h := hCtr.1; omega) (by decide)).trans hZero)
    (by rwa [hMidKeep _ (by have h := hCtr.1; omega) (by decide)])
  rw [hMidCoin] at hRun
  refine ⟨3 + used, ?_, out, hMidRun.trans hRun, ?_, ?_, ?_, hMemOne, hMemZero, hMemJump, ?_⟩
  · rw [hLen] at hTime
    omega
  · simpa only [hLen] using hPtr
  · intro r hr
    have h := hRows r (hLen.symm ▸ hr)
    have hRow : rows.getD r (fun _ => (0, 1)) = guestProfileWordPair guest r := guestProfileRows_getD d guest r hr
    rw [hRow] at h
    exact h
  · intro j hj hRange
    rw [hKeep j hj (by simpa only [hLen] using hRange), hMidKeep j (by have h := hCtr.1; omega) (by omega)]
  · intro j hj hctr hp ha₀ ha₁ hcoords
    exact (hDeep j hj hctr hp ha₀ ha₁ hcoords).trans (hMidKeep j hctr (by omega))

private def finishProfileOutputCode (pointer stride : ℤ) : List Instr :=
  [.sub 0 pointer (-15), .udiv 0 0 stride, .halt]

private theorem finishProfileOutput {w m n : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (pointer stride : ℤ) (hm : 0 < m) (hStride : stride ≠ 0)
    (hPointFits : outputRowStart m n < 2 ^ w) (hStrideFits : 2 * m < 2 ^ w)
    (hP : s.memory pointer = BitVec.ofInt w (outputRowStart m n : ℤ))
    (hS : s.memory stride = BitVec.ofNat w (2 * m)) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (finishProfileOutputCode pointer stride)) :
    let out (j : ℤ) := if j = 0 then BitVec.ofNat w n else s.memory j
    exec P ω 3 s.pc s.coin s.memory = some out ∧ outCount out = n ∧
      ∀ r, outRatVec m out r = outRatVec m s.memory r := by
  have h₀ : P.getD s.pc Instr.halt = .sub 0 pointer (-15) := by
    simpa [finishProfileOutputCode] using hCode 0 (by change 0 < 3; decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .udiv 0 0 stride := by
    simpa [finishProfileOutputCode] using hCode 1 (by change 1 < 3; decide)
  have h₂ : P.getD (s.pc + 2) Instr.halt = .halt := by
    simpa [finishProfileOutputCode] using hCode 2 (by change 2 < 3; decide)
  let width := 2 * m
  have hStridePos : 0 < width := Nat.mul_pos (by decide) hm
  have hIndex : outputRowStart m n = 1 + width * n := by unfold outputRowStart width; ring
  have hMulFits : width * n < 2 ^ w := by rw [hIndex] at hPointFits; omega
  have hnFit : n < 2 ^ w := (Nat.le_mul_of_pos_left _ hStridePos).trans_lt hMulFits
  have hSubtract : s.memory pointer - s.memory (-15) = BitVec.ofNat w (width * n) := by
    rw [hP, hOne, word_sub, hIndex, ← BitVec.ofInt_natCast]
    push_cast
    congr 1
    omega
  have hDivide : BitVec.ofNat w (width * n) / BitVec.ofNat w width = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    have hWidthFits : width < 2 ^ w := hStrideFits
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMulFits, Nat.mod_eq_of_lt hWidthFits,
      Nat.mod_eq_of_lt hnFit, Nat.mul_div_cancel_left _ hStridePos]
  have hStrideValue : s.memory stride = BitVec.ofNat w width := hS
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs =>
      rw [exec]
      simp only [h₀, hSubtract]
      rw [exec]
      simp only [h₁, if_true, if_neg hStride, hStrideValue, hDivide]
      rw [exec]
      simp only [show s.pc + 1 + 1 = s.pc + 2 by omega, h₂]
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  · simp only [outCount, if_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnFit]
  · intro r
    funext i
    simp only [outRatVec, if_neg (show 1 + 2 * ((r * m + i.val : ℕ) : ℤ) ≠ 0 by omega),
      if_neg (show 2 + 2 * ((r * m + i.val : ℕ) : ℤ) ≠ 0 by omega)]

private def baselineOutputSource (m : ℕ) (cell : ℤ) : ℤ :=
  if cell = 0 then -25
  else if cell.toNat % 2 = 0 then -15
  else
    let coord := (cell.toNat - 1) / 2
    if coord / m = coord % m then -31 else -28

private def baselineOutputAddresses (m : ℕ) : List ℤ :=
  (List.range (1 + 2 * m * m)).map ((↑) : ℕ → ℤ)

private def baselineOutputCode (m : ℕ) : List Instr :=
  directCopiesCode (-28) (baselineOutputSource m) (baselineOutputAddresses m)

private theorem baselineOutputAddressMembership {m : ℕ} {j : ℤ} :
    j ∈ baselineOutputAddresses m ↔ 0 ≤ j ∧ j < (1 + 2 * m * m : ℕ) := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast List.mem_range.1 hn⟩
  · intro ⟨h₀, h₁⟩
    refine List.mem_map.2 ⟨j.toNat, List.mem_range.2 ?_, Int.toNat_of_nonneg h₀⟩
    omega

private theorem baselineOutputSource_negative (m : ℕ) (cell : ℤ) : baselineOutputSource m cell < 0 := by
  dsimp only [baselineOutputSource]
  split_ifs <;> decide

private theorem throughWriteBaseline {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (m : ℕ) (hz : s.memory (-28) = 0) (hcode : CodeAt P s.pc (baselineOutputCode m)) :
    RunsThrough P ω (1 + 2 * m * m) s ⟨s.pc + (1 + 2 * m * m), s.coin,
      fun j => if j ∈ baselineOutputAddresses m then s.memory (baselineOutputSource m j) else s.memory j⟩ := by
  have hOutside (j : ℤ) (hj : j < 0) : j ∉ baselineOutputAddresses m :=
    fun h => (not_le_of_gt hj) (baselineOutputAddressMembership.1 h).1
  simpa only [baselineOutputAddresses, List.length_map, List.length_range] using
    throughDirectCopies P ω s (-28) (baselineOutputSource m) (baselineOutputAddresses m) hz
      (hOutside _ (by decide)) (fun j _ => hOutside _ (baselineOutputSource_negative m j)) hcode

private theorem decodeBaselineOutput {w m : ℕ} (mem : ℤ → BitVec w) (J : List ℕ)
    (hCount : (mem (-25)).toNat = m) (hTotal : (mem (-31)).toNat = J.sum)
    (hZero : (mem (-28)).toNat = 0) (hOne : (mem (-15)).toNat = 1) :
    let out (j : ℤ) := if j ∈ baselineOutputAddresses m then mem (baselineOutputSource m j) else mem j
    outCount out = m ∧ outRatSet m out = Set.range (singleMachineProfile J : Fin m → _) := by
  let out (j : ℤ) := if j ∈ baselineOutputAddresses m then mem (baselineOutputSource m j) else mem j
  have hzero : (0 : ℤ) ∈ baselineOutputAddresses m := by
    apply baselineOutputAddressMembership.2
    exact ⟨le_rfl, by exact_mod_cast (show 0 < 1 + 2 * m * m by omega)⟩
  have hc : outCount out = m := by
    simp only [outCount, out, if_pos hzero, baselineOutputSource, if_true, hCount]
  have hrow (r : ℕ) (hr : r < m) : outRatVec m out r = singleMachineProfile J (⟨r, hr⟩ : Fin m) := by
    funext i
    let k := r * m + i.val
    have hk : k < m * m := calc
      _ < r * m + m := Nat.add_lt_add_left i.isLt _
      _ = (r + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right _ (by omega)
    have hDiv : k / m = r := by
      rw [show k = i.val + r * m from Nat.add_comm _ _, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hMod : k % m = i.val := by
      rw [show k = i.val + r * m from Nat.add_comm _ _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    let num : ℤ := 1 + 2 * (k : ℤ)
    let den : ℤ := 2 + 2 * (k : ℤ)
    have hNumNat : num.toNat = 1 + 2 * k := by omega
    have hDenNat : den.toNat = 2 + 2 * k := by omega
    have hkInt : (k : ℤ) < (m : ℤ) * (m : ℤ) := by exact_mod_cast hk
    have hk₀ : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
    have hNumMem : num ∈ baselineOutputAddresses m := by
      apply baselineOutputAddressMembership.2
      dsimp only [num]
      push_cast
      constructor <;> nlinarith only [hkInt, hk₀]
    have hDenMem : den ∈ baselineOutputAddresses m := by
      apply baselineOutputAddressMembership.2
      dsimp only [den]
      push_cast
      constructor <;> nlinarith only [hkInt, hk₀]
    have hNumSrc : baselineOutputSource m num = if r = i.val then -31 else -28 := by
      unfold baselineOutputSource
      rw [if_neg (by omega : num ≠ 0), hNumNat, if_neg (by omega : (1 + 2 * k) % 2 ≠ 0)]
      simp only [show (1 + 2 * k - 1) / 2 = k by omega, hDiv, hMod]
    have hDenSrc : baselineOutputSource m den = -15 := by
      unfold baselineOutputSource
      rw [if_neg (by omega : den ≠ 0), hDenNat, if_pos (by omega : (2 + 2 * k) % 2 = 0)]
    change ((out num).toNat : ℝ) / ((out den).toNat : ℝ) = _
    simp only [out, if_pos hNumMem, if_pos hDenMem, hNumSrc, hDenSrc, hOne, Nat.cast_one, div_one]
    by_cases he : r = i.val
    · simp [he, hTotal, singleMachineProfile]
    · have he' : i ≠ (⟨r, hr⟩ : Fin m) := fun h => he (congrArg Fin.val h.symm)
      simp [he, hZero, he', singleMachineProfile]
  refine ⟨hc, ?_⟩
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [hc] at hr
    exact ⟨⟨r, hr⟩, (hrow r hr).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, ?_, (hrow i.val i.isLt).symm⟩
    change (i : ℕ) < outCount out
    rw [hc]
    exact i.isLt

private def floorLogWordCode (entry exit : ℕ) : List Instr :=
  [.sub (-25) (-24) (-17), .bltz (-25) exit, .udiv (-24) (-24) (-17),
    .add (-26) (-26) (-15), .bltz (-16) entry]

private theorem throughFloorLogWord {w : ℕ} (hw : 2 ≤ w) (P : List Instr) (ω : Coins)
    (entry exit coin x count : ℕ) (mem : ℤ → BitVec w)
    (hCode : CodeAt P entry (floorLogWordCode entry exit)) (hFit : x ≤ 2 ^ (w - 1))
    (hx : mem (-24) = BitVec.ofNat w x) (hCount : mem (-26) = BitVec.ofNat w count)
    (hOne : mem (-15) = BitVec.ofNat w 1) (hTwo : mem (-17) = BitVec.ofNat w 2)
    (hJump : (mem (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (5 * Nat.log2 x + 2) ⟨entry, coin, mem⟩ ⟨exit, coin, out⟩ ∧
      out (-26) = BitVec.ofNat w (count + Nat.log2 x) ∧
      ∀ j : ℤ, j ≠ -24 → j ≠ -25 → j ≠ -26 → out j = mem j := by
  have hfetch (i : ℕ) (hi : i < 5) := hCode i hi
  have h₀ : P.getD entry Instr.halt = .sub (-25) (-24) (-17) := by
    simpa [floorLogWordCode] using hfetch 0 (by decide)
  have h₁ : P.getD (entry + 1) Instr.halt = .bltz (-25) exit := by
    simpa [floorLogWordCode] using hfetch 1 (by decide)
  have h₂ : P.getD (entry + 2) Instr.halt = .udiv (-24) (-24) (-17) := by
    simpa [floorLogWordCode] using hfetch 2 (by decide)
  have h₃ : P.getD (entry + 3) Instr.halt = .add (-26) (-26) (-15) := by
    simpa [floorLogWordCode] using hfetch 3 (by decide)
  have h₄ : P.getD (entry + 4) Instr.halt = .bltz (-16) entry := by
    simpa [floorLogWordCode] using hfetch 4 (by decide)
  have hPow : (2 : ℤ) ≤ 2 ^ (w - 1) := by
    calc
      (2 : ℤ) = 2 ^ (1 : ℕ) := by decide
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have hUnsigned : 2 ^ (w - 1) < (2 : ℕ) ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  induction x using Nat.strong_induction_on generalizing count mem with
  | h x ih =>
    let afterCompare (j : ℤ) := if j = -25 then BitVec.ofInt w ((x : ℤ) - 2) else mem j
    have hBits : (afterCompare (-25)).toInt = (x : ℤ) - 2 := by
      simp only [afterCompare, if_true]
      have hFit' : (x : ℤ) ≤ 2 ^ (w - 1) := by exact_mod_cast hFit
      exact int_word (by omega) (by omega) (by omega)
    have hCmp : RunsThrough P ω 1 ⟨entry, coin, mem⟩ ⟨entry + 1, coin, afterCompare⟩ := by
      apply throughMachineStep
      simp only [machineStep, h₀, hx, hTwo, ← BitVec.ofInt_natCast, word_sub, afterCompare]
      rfl
    rw [Nat.log2_def]
    by_cases hX₂ : 2 ≤ x
    · simp only [if_pos hX₂]
      have hSkip : ¬ (afterCompare (-25)).toInt < 0 := by rw [hBits]; omega
      have hXFit : x < (2 : ℕ) ^ w := hFit.trans_lt hUnsigned
      have hTFit : 2 < (2 : ℕ) ^ w := by omega
      have hHalfFit : x / 2 < (2 : ℕ) ^ w := (Nat.div_le_self _ _).trans_lt hXFit
      have hDivide : BitVec.ofNat w x / BitVec.ofNat w 2 = BitVec.ofNat w (x / 2) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXFit, Nat.mod_eq_of_lt hTFit,
          Nat.mod_eq_of_lt hHalfFit]
      let next (j : ℤ) := if j = -26 then BitVec.ofNat w (count + 1)
        else if j = -24 then BitVec.ofNat w (x / 2) else afterCompare j
      have hStep : RunsThrough P ω 4 ⟨entry + 1, coin, afterCompare⟩ ⟨entry, coin, next⟩ := by
        intro fuel
        rw [show 4 + fuel = (((fuel + 1) + 1) + 1) + 1 by omega]
        conv_lhs =>
          rw [exec]
          simp only [h₁, if_neg hSkip]
          rw [exec]
          simp (config := { decide := true }) only [show entry + 1 + 1 = entry + 2 by omega, h₂, afterCompare,
            if_false, hx, hTwo, hDivide]
          rw [exec]
          simp (config := { decide := true }) only [show entry + 2 + 1 = entry + 3 by omega, h₃, if_false,
            hCount, hOne, BitVec.ofNat_add_ofNat]
          rw [exec]
          simp (config := { decide := true }) only [show entry + 3 + 1 = entry + 4 by omega, h₄, if_false,
            hJump, if_true]
      have hLess : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨out, hRun, hOut, hKeep⟩ := ih (x / 2) hLess (count + 1) next
        ((Nat.div_le_self _ _).trans hFit) (by simp [next]) (by simp [next])
        (by simp [next, afterCompare, hOne]) (by simp [next, afterCompare, hTwo])
        (by simp [next, afterCompare, hJump])
      refine ⟨out, ?_, ?_, ?_⟩
      · rw [show 5 * ((x / 2).log2 + 1) + 2 = 1 + 4 + (5 * (x / 2).log2 + 2) by omega]
        exact (hCmp.trans hStep).trans hRun
      · convert hOut using 2
        omega
      · intro j hj24 hj25 hj26
        rw [hKeep j hj24 hj25 hj26]
        simp only [next, afterCompare, if_neg hj24, if_neg hj25, if_neg hj26]
    · simp only [if_neg hX₂, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      have hTake : (afterCompare (-25)).toInt < 0 := by rw [hBits]; omega
      have hRun := throughUnconditionalJump P ω ⟨entry + 1, coin, afterCompare⟩ (-25) exit h₁ hTake
      exact ⟨afterCompare, hCmp.trans hRun, by simp [afterCompare, hCount],
        fun j _ hj25 _ => by simp only [afterCompare, if_neg hj25]⟩

private def tallyJobsCode (entry exit : ℕ) : List Instr :=
  [.bltz (-14) exit, .add (-13) (-14) (-17), .load (-13) (-13), .add (-31) (-31) (-13),
    .sub (-14) (-14) (-15), .bltz (-16) entry]

private theorem throughTallyJobs {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit coin n total : ℕ) (job : ℕ → ℕ) (mem : ℤ → BitVec w)
    (hCode : CodeAt P entry (tallyJobsCode entry exit))
    (hFit : (n : ℤ) + 2 < 2 ^ (w - 1)) (hIndex : mem (-14) = BitVec.ofInt w ((n : ℤ) - 1))
    (hTotal : mem (-31) = BitVec.ofNat w total) (hOne : mem (-15) = BitVec.ofInt w 1)
    (hTwo : mem (-17) = BitVec.ofInt w 2) (hJump : (mem (-16)).toInt < 0)
    (hJobs : ∀ i < n, mem ((i : ℤ) + 2) = BitVec.ofNat w (job i)) :
    ∃ out, RunsThrough P ω (6 * n + 1) ⟨entry, coin, mem⟩ ⟨exit, coin, out⟩ ∧
      out (-31) = BitVec.ofNat w (total + ∑ i ∈ Finset.range n, job i) ∧
      ∀ j : ℤ, j ≠ -13 → j ≠ -14 → j ≠ -31 → out j = mem j := by
  have hp (i : ℕ) (hi : i < 6) := hCode i hi
  have h₀ : P.getD entry Instr.halt = .bltz (-14) exit := by simpa [tallyJobsCode] using hp 0 (by decide)
  have h₁ : P.getD (entry + 1) Instr.halt = .add (-13) (-14) (-17) := by
    simpa [tallyJobsCode] using hp 1 (by decide)
  have h₂ : P.getD (entry + 2) Instr.halt = .load (-13) (-13) := by simpa [tallyJobsCode] using hp 2 (by decide)
  have h₃ : P.getD (entry + 3) Instr.halt = .add (-31) (-31) (-13) := by
    simpa [tallyJobsCode] using hp 3 (by decide)
  have h₄ : P.getD (entry + 4) Instr.halt = .sub (-14) (-14) (-15) := by
    simpa [tallyJobsCode] using hp 4 (by decide)
  have h₅ : P.getD (entry + 5) Instr.halt = .bltz (-16) entry := by simpa [tallyJobsCode] using hp 5 (by decide)
  have hPow : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction n generalizing total mem with
  | zero =>
    have hNeg : (mem (-14)).toInt < 0 := by rw [hIndex, int_word hw] <;> omega
    refine ⟨mem, throughUnconditionalJump P ω ⟨entry, coin, mem⟩ (-14) exit h₀ hNeg, ?_, fun _ _ _ _ => rfl⟩
    simpa using hTotal
  | succ n ih =>
    have hI : mem (-14) = BitVec.ofInt w (n : ℤ) := by rw [hIndex]; congr 1; omega
    have hGo : ¬ (mem (-14)).toInt < 0 := by rw [hI, int_word hw] <;> omega
    have hLoad : (BitVec.ofInt w ((n : ℤ) + 2)).toInt = (n : ℤ) + 2 := int_word hw (by omega) (by omega)
    have hCell : mem ((n : ℤ) + 2) = BitVec.ofNat w (job n) := hJobs n (by omega)
    let next (j : ℤ) := if j = -14 then BitVec.ofInt w ((n : ℤ) - 1)
      else if j = -31 then BitVec.ofNat w (total + job n)
      else if j = -13 then BitVec.ofNat w (job n) else mem j
    have hStep : RunsThrough P ω 6 ⟨entry, coin, mem⟩ ⟨entry, coin, next⟩ := by
      intro fuel
      rw [show 6 + fuel = (((((fuel + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      conv_lhs =>
        rw [exec]
        simp only [h₀, if_neg hGo]
        rw [exec]
        simp only [h₁, hI, hTwo, ← BitVec.ofInt_add]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 1 + 1 = entry + 2 by omega, h₂, if_true,
          hLoad, if_false, show (n : ℤ) + 2 ≠ -13 by omega, hCell]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 2 + 1 = entry + 3 by omega, h₃, if_true, if_false,
          hTotal, BitVec.ofNat_add_ofNat]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 3 + 1 = entry + 4 by omega, h₄, if_false, hI,
          hOne, word_sub]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 4 + 1 = entry + 5 by omega, h₅, if_false, hJump, if_true]
      congr 1
      funext j
      by_cases hj : j = -13 <;> simp [next, hj]
    have hNext : ∀ i < n, next ((i : ℤ) + 2) = BitVec.ofNat w (job i) := by
      intro i hi
      simp only [next, if_neg (show (i : ℤ) + 2 ≠ -14 by omega), if_neg (show (i : ℤ) + 2 ≠ -13 by omega),
        if_neg (show (i : ℤ) + 2 ≠ -31 by omega), hJobs i (by omega : i < n + 1)]
    obtain ⟨out, hOut, hSum, hKeep⟩ := ih (total + job n) next (by omega) (by simp [next]) (by simp [next])
      (by simp [next, hOne]) (by simp [next, hTwo]) (by simp [next, hJump]) hNext
    refine ⟨out, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using hStep.trans hOut
    · rw [hSum, Finset.sum_range_succ]
      congr 1
      omega
    · intro j hj13 hj14 hj31
      rw [hKeep j hj13 hj14 hj31]
      simp only [next, if_neg hj13, if_neg hj14, if_neg hj31]

private def initializeCompleteCode : List Instr :=
  [.one (-15), .sub (-28) (-15) (-15), .sub (-16) (-28) (-15), .add (-17) (-15) (-15),
    .sub (-14) 1 (-15), .sub (-31) (-28) (-28)]

private def completeTallyPrefix : List Instr := initializeCompleteCode ++ tallyJobsCode 6 12

private theorem completeInputJobWord {m w ℓ : ℕ} (J : List ℕ) (t : Fin m → ℚ) (q : ℚ)
    (i : ℕ) (hi : i < J.length) :
    loadWords w (completeInput ℓ J t q) ((i : ℤ) + 2) = BitVec.ofNat w (J.getD i 0) := by
  have hz : ¬ (i : ℤ) + 2 < 0 := by omega
  have hnat : ((i : ℤ) + 2).toNat = i + 2 := by omega
  have hlist : i < (J.map (fun x : ℕ => (x : ℤ))).length := by simpa using hi
  have hcastList : (List.map (fun x : ℤ => x) (do let a ← J; pure (a : ℤ))) =
      J.map (fun x : ℕ => (x : ℤ)) := by
    rw [List.map_id']
    exact (@List.map_eq_flatMap ℕ ℤ (fun x : ℕ => (x : ℤ)) J).symm
  simp only [loadWords, hz, if_false, hnat, completeInput, hcastList, List.getD_cons_succ, List.append_assoc]
  rw [List.getD_append _ _ _ _ hlist]
  exact congrArg (BitVec.ofInt w) (List.getD_map J 0 (fun x : ℕ => (x : ℤ)))

private theorem completeInputTallyValue (J : List ℕ) : (∑ i ∈ Finset.range J.length, J.getD i 0) = J.sum := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => J.getD i 0)]
  have h : (fun i : Fin J.length => J.getD i.val 0) = fun i : Fin J.length => J[i.val] := by
    funext i
    exact List.getD_eq_getElem _ _ i.isLt
  rw [h, ← Fin.sum_ofFn, List.ofFn_getElem]

private theorem throughCompleteTallyPrefix {m w ℓ : ℕ} (hw : 0 < w) (J : List ℕ)
    (t : Fin m → ℚ) (q : ℚ) (P : List Instr) (ω : Coins)
    (hCode : CodeAt P 0 completeTallyPrefix) (hFit : (J.length : ℤ) + 2 < 2 ^ (w - 1)) :
    ∃ out, RunsThrough P ω (6 + (6 * J.length + 1)) ⟨0, 0, loadWords w (completeInput ℓ J t q)⟩ ⟨12, 0, out⟩ ∧
      out (-31) = BitVec.ofNat w J.sum ∧ out (-15) = BitVec.ofInt w 1 ∧
      out (-17) = BitVec.ofInt w 2 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      ∀ j : ℤ, 0 ≤ j → out j = loadWords w (completeInput ℓ J t q) j := by
  let input := loadWords w (completeInput ℓ J t q)
  obtain ⟨hInit, hLoop⟩ := (show CodeAt P 0 (initializeCompleteCode ++ tallyJobsCode 6 12) from hCode).split
  have h₀ : P.getD 0 Instr.halt = .one (-15) := by simpa [initializeCompleteCode] using hInit 0 (by decide)
  have h₁ : P.getD 1 Instr.halt = .sub (-28) (-15) (-15) := by simpa [initializeCompleteCode] using hInit 1 (by decide)
  have h₂ : P.getD 2 Instr.halt = .sub (-16) (-28) (-15) := by simpa [initializeCompleteCode] using hInit 2 (by decide)
  have h₃ : P.getD 3 Instr.halt = .add (-17) (-15) (-15) := by simpa [initializeCompleteCode] using hInit 3 (by decide)
  have h₄ : P.getD 4 Instr.halt = .sub (-14) 1 (-15) := by simpa [initializeCompleteCode] using hInit 4 (by decide)
  have h₅ : P.getD 5 Instr.halt = .sub (-31) (-28) (-28) := by simpa [initializeCompleteCode] using hInit 5 (by decide)
  have hLen : input 1 = BitVec.ofInt w (J.length : ℤ) := rfl
  have hNegSeed : BitVec.ofNat w 0 - BitVec.ofInt w 1 = BitVec.ofInt w (-1) := by
    rw [← BitVec.ofInt_natCast w 0]
    change BitVec.ofInt w 0 - BitVec.ofInt w 1 = BitVec.ofInt w (-1)
    rw [word_sub, zero_sub]
  let initialized (j : ℤ) : BitVec w :=
    if j = -31 then BitVec.ofNat w 0 else if j = -14 then BitVec.ofInt w ((J.length : ℤ) - 1)
    else if j = -17 then BitVec.ofInt w 2 else if j = -16 then BitVec.ofInt w (-1)
    else if j = -28 then BitVec.ofNat w 0 else if j = -15 then BitVec.ofInt w 1 else input j
  have hStart : RunsThrough P ω 6 ⟨0, 0, input⟩ ⟨6, 0, initialized⟩ := by
    intro fuel
    rw [show 6 + fuel = (((((fuel + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [h₀]
      rw [exec]
      simp (config := { decide := true }) only [h₁, if_true, BitVec.sub_self]
      rw [exec]
      simp (config := { decide := true }) only [h₂, if_true, if_false,
        show (1 : BitVec w) = BitVec.ofInt w 1 by rfl, hNegSeed]
      rw [exec]
      simp (config := { decide := true }) only [h₃, if_true, if_false,
        show (1 : BitVec w) = BitVec.ofInt w 1 by rfl, ← BitVec.ofInt_add, Int.reduceAdd]
      rw [exec]
      simp (config := { decide := true }) only [h₄, if_true, if_false, hLen, word_sub,
        show (1 : BitVec w) = BitVec.ofInt w 1 by rfl]
      rw [exec]
      simp (config := { decide := true }) only [h₅, if_true, if_false, BitVec.sub_self]
  have hOne : initialized (-15) = BitVec.ofInt w 1 := by simp [initialized]
  have hTwo : initialized (-17) = BitVec.ofInt w 2 := by simp [initialized]
  have hZero : initialized (-28) = 0 := by simp [initialized]
  have hNegative : (initialized (-16)).toInt < 0 := by
    have hpow : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
    simp only [initialized, show (-16 : ℤ) ≠ -31 by decide, show (-16 : ℤ) ≠ -14 by decide,
      show (-16 : ℤ) ≠ -17 by decide, if_true, if_false]
    rw [int_word hw (by omega) (by omega)]
    decide
  have hOriginal (j : ℤ) (hj : 0 ≤ j) : initialized j = input j := by
    dsimp only [initialized]
    split_ifs <;> first | rfl | omega
  have hJobs (i : ℕ) (hi : i < J.length) : initialized ((i : ℤ) + 2) = BitVec.ofNat w (J.getD i 0) := by
    rw [hOriginal _ (by omega)]
    exact completeInputJobWord J t q i hi
  obtain ⟨out, hOut, hSum, hKeep⟩ := throughTallyJobs hw P ω 6 12 0 J.length 0 (fun i => J.getD i 0) initialized
    hLoop hFit (by simp [initialized]) (by simp [initialized]) hOne hTwo hNegative hJobs
  refine ⟨out, hStart.trans hOut, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_add, completeInputTallyValue] using hSum
  · exact (hKeep (-15) (by decide) (by decide) (by decide)).trans hOne
  · exact (hKeep (-17) (by decide) (by decide) (by decide)).trans hTwo
  · exact (hKeep (-28) (by decide) (by decide) (by decide)).trans hZero
  · rwa [hKeep (-16) (by decide) (by decide) (by decide)]
  · intro j hj
    exact (hKeep j (by omega) (by omega) (by omega)).trans (hOriginal j hj)

private theorem completeInputMetadataWord {w m ℓ : ℕ} (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ) (i : ℕ) :
    loadWords w (completeInput ℓ J targets q) (((J.length + 2 : ℕ) : ℤ) + i) =
      BitVec.ofInt w ((ratVecWords targets ++ ratWords q).getD i 0) := by
  have hNat : (((J.length + 2 : ℕ) : ℤ) + i).toNat = J.length + i + 2 := by omega
  have hNonneg : ¬ (((J.length + 2 : ℕ) : ℤ) + i) < 0 := by omega
  have hcastList : (List.map (fun x : ℤ => x) (do let a ← J; pure (a : ℤ))) =
      J.map (fun x : ℕ => (x : ℤ)) := by
    rw [List.map_id']
    exact (@List.map_eq_flatMap ℕ ℤ (fun x : ℕ => (x : ℤ)) J).symm
  simp only [loadWords, hNonneg, if_false, hNat, completeInput, hcastList, List.getD_cons_succ, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

private def readCompleteMetadataCode (destinations : List ℤ) : List Instr :=
  [.add (-18) 1 (-17)] ++ readIndirectWordsCode (-18) (-15) destinations

private theorem throughReadCompleteMetadata {m w ℓ : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ) (destinations : List ℤ)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hDest : ∀ j ∈ destinations, j < -31) (hDistinct : destinations.Nodup)
    (hFit : J.length + 2 + destinations.length ≤ 2 ^ (w - 1))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hTwo : s.memory (-17) = BitVec.ofInt w 2)
    (hCode : CodeAt P s.pc (readCompleteMetadataCode destinations)) :
    ∃ t, RunsThrough P ω (1 + 2 * destinations.length) s t ∧
      t.pc = s.pc + 1 + 2 * destinations.length ∧ t.coin = s.coin ∧
      (∀ i < destinations.length, t.memory (destinations.getD i 0) =
        BitVec.ofInt w ((ratVecWords targets ++ ratWords q).getD i 0)) ∧
      ∀ j : ℤ, j ≠ -18 → j ∉ destinations → t.memory j = s.memory j := by
  obtain ⟨hInit, hRead⟩ := (show CodeAt P s.pc
    ([.add (-18) 1 (-17)] ++ readIndirectWordsCode (-18) (-15) destinations) from hCode).split
  have h₀ : P.getD s.pc Instr.halt = .add (-18) 1 (-17) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hInit 0 Nat.zero_lt_one
  have hLen : s.memory 1 = BitVec.ofInt w (J.length : ℤ) := hInput 1 (by decide)
  let start := J.length + 2
  let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => if j = -18 then BitVec.ofInt w (start : ℤ) else s.memory j⟩
  have hInitRun : RunsThrough P ω 1 s mid := throughMachineStep (by
    simp only [machineStep, h₀, hLen, hTwo, ← BitVec.ofInt_add, mid, start, Nat.cast_add, Nat.cast_ofNat])
  have hValid (j : ℤ) (hj : j ∈ destinations) : j < 0 ∧ j ≠ -18 ∧ j ≠ -15 := by
    have hlo := hDest j hj
    omega
  obtain ⟨t, hRun, hPc, hCoin, _, hVal, hKeep⟩ :=
    throughReadIndirectWords hw P ω mid (-18) (-15) (by decide) (by decide) destinations hValid hDistinct
      start hFit (by simp [mid]) (by simpa [mid] using hOne) hRead
  refine ⟨t, hInitRun.trans hRun, hPc, hCoin, ?_, ?_⟩
  · intro i hi
    have hj : (0 : ℤ) ≤ (start : ℤ) + i := by positivity
    have hmem : mid.memory ((start : ℤ) + i) = s.memory ((start : ℤ) + i) := by
      simp only [mid, if_neg (show (start : ℤ) + i ≠ -18 by omega)]
    rw [hVal i hi, hmem, hInput _ hj]
    exact completeInputMetadataWord J targets q i
  · intro j hj hn
    rw [hKeep j hj hn]
    simp only [mid, if_neg hj]

private inductive NaturalArithmeticInstruction
  | one (destination : ℤ)
  | add (destination left right : ℤ)
  | multiply (destination left right : ℤ)

private def NaturalArithmeticInstruction.compile : NaturalArithmeticInstruction → Instr
  | .one i => .one i
  | .add i j k => .add i j k
  | .multiply i j k => .mul i j k

private def NaturalArithmeticInstruction.interpret (mem : ℤ → ℕ) :
    NaturalArithmeticInstruction → ℤ → ℕ
  | .one i => fun a => if a = i then 1 else mem a
  | .add i j k => fun a => if a = i then mem j + mem k else mem a
  | .multiply i j k => fun a => if a = i then mem j * mem k else mem a

private theorem throughNaturalArithmetic {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (program : List NaturalArithmeticInstruction) (natural : ℤ → ℕ)
    (hMem : ∀ j : ℤ, s.memory j = BitVec.ofNat w (natural j))
    (hCode : CodeAt P s.pc (program.map NaturalArithmeticInstruction.compile)) :
    RunsThrough P ω program.length s
      ⟨s.pc + program.length, s.coin, fun j => BitVec.ofNat w
        ((program.foldl NaturalArithmeticInstruction.interpret natural) j)⟩ := by
  induction program generalizing natural s with
  | nil =>
    intro fuel
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero, List.foldl_nil]
    congr 1
    exact funext hMem
  | cons instr rest ih =>
    obtain ⟨hInstr, hRest⟩ := (show CodeAt P s.pc ([instr.compile] ++ rest.map NaturalArithmeticInstruction.compile) from hCode).split
    have hp : P.getD s.pc Instr.halt = instr.compile := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hInstr 0 Nat.zero_lt_one
    let after := instr.interpret natural
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => BitVec.ofNat w (after j)⟩
    have hStep : RunsThrough P ω 1 s mid := by
      apply throughMachineStep
      cases instr <;> simp only [machineStep, hp, NaturalArithmeticInstruction.compile, NaturalArithmeticInstruction.interpret,
        hMem, mid, after, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat, apply_ite]
      all_goals rfl
    have ht : CodeAt P mid.pc (rest.map NaturalArithmeticInstruction.compile) := hRest
    have hRun := hStep.trans (ih mid after (fun _ => rfl) ht)
    simpa only [List.length_cons, List.foldl_cons, mid, Nat.succ_eq_add_one, Nat.add_comm 1 rest.length,
      Nat.add_assoc] using hRun

private def naturalMemoryUnderWords {w : ℕ} (mem : ℤ → BitVec w) (words : List (ℤ × ℕ)) (j : ℤ) : ℕ :=
  words.foldr (fun word value => if j = word.1 then word.2 else value) (mem j).toNat

private theorem naturalMemoryUnderWords_sound {w : ℕ} (memory : ℤ → BitVec w) (words : List (ℤ × ℕ))
    (hWords : ∀ item ∈ words, memory item.1 = BitVec.ofNat w item.2) :
    ∀ j : ℤ, memory j = BitVec.ofNat w (naturalMemoryUnderWords memory words j) := by
  intro j
  induction words with
  | nil => simp [naturalMemoryUnderWords, BitVec.ofNat_toNat]
  | cons a rest ih =>
    by_cases hj : j = a.1
    · subst j
      simpa only [naturalMemoryUnderWords, List.foldr_cons, if_true] using hWords a List.mem_cons_self
    · simpa only [naturalMemoryUnderWords, List.foldr_cons, if_neg hj] using ih
        (fun b hb => hWords b (List.mem_cons_of_mem _ hb))

private theorem naturalMemoryUnderWords_unknown {w : ℕ} (memory : ℤ → BitVec w) (words : List (ℤ × ℕ))
    (j : ℤ) (hj : j ∉ words.map Prod.fst) : naturalMemoryUnderWords memory words j = (memory j).toNat := by
  induction words with
  | nil => rfl
  | cons a rest ih =>
    have h₀ : j ≠ a.1 := fun h => hj (show j ∈ a.1 :: rest.map Prod.fst from List.mem_cons.2 (Or.inl h))
    have h₁ : j ∉ rest.map Prod.fst := fun h => hj (show j ∈ a.1 :: rest.map Prod.fst from List.mem_cons_of_mem _ h)
    simpa only [naturalMemoryUnderWords, List.foldr_cons, if_neg h₀] using ih h₁

private def powerByFixedExponentCode (destination base : ℤ) (exponent : ℕ) : List Instr :=
  .one destination :: List.replicate exponent (.mul destination destination base)

private theorem throughRepeatedMultiply {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (destination base : ℤ) (hDistinct : destination ≠ base) (n b x : ℕ)
    (hBase : s.memory base = BitVec.ofNat w b) (hFactor : s.memory destination = BitVec.ofNat w x)
    (hCode : CodeAt P s.pc (List.replicate n (.mul destination destination base))) :
    ∃ t, RunsThrough P ω n s t ∧ t.pc = s.pc + n ∧ t.coin = s.coin ∧
      t.memory destination = BitVec.ofNat w (x * b ^ n) ∧
      ∀ j : ℤ, j ≠ destination → t.memory j = s.memory j := by
  induction n generalizing s x with
  | zero =>
    exact ⟨s, by simp [RunsThrough], by simp, rfl, by simpa using hFactor, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc ([.mul destination destination base] ++
      List.replicate n (.mul destination destination base)) from hCode).split
    have hFetch : P.getD s.pc Instr.halt = .mul destination destination base := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hFirst 0 Nat.zero_lt_one
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j =>
      if j = destination then BitVec.ofNat w (x * b) else s.memory j⟩
    have hStep : RunsThrough P ω 1 s mid :=
      throughMachineStep (by simp only [machineStep, hFetch, hFactor, hBase, BitVec.ofNat_mul_ofNat, mid])
    obtain ⟨t, hRun, hPc, hCoin, hProduct, hKeep⟩ := ih mid (x * b)
      (by simp only [mid, if_neg hDistinct.symm, hBase]) (by simp [mid]) hTail
    refine ⟨t, ?_, ?_, hCoin, ?_, ?_⟩
    · simpa only [Nat.add_comm 1 n] using hStep.trans hRun
    · rw [hPc]
      dsimp [mid]
      omega
    · simpa only [pow_succ', Nat.mul_assoc] using hProduct
    · intro j hj
      rw [hKeep j hj]
      simp only [mid, if_neg hj]

private theorem throughPowerByFixedExponent {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (destination base : ℤ) (hDistinct : destination ≠ base) (n b : ℕ)
    (hBase : s.memory base = BitVec.ofNat w b)
    (hCode : CodeAt P s.pc (powerByFixedExponentCode destination base n)) :
    ∃ t, RunsThrough P ω (1 + n) s t ∧ t.pc = s.pc + 1 + n ∧ t.coin = s.coin ∧
      t.memory destination = BitVec.ofNat w (b ^ n) ∧
      ∀ j : ℤ, j ≠ destination → t.memory j = s.memory j := by
  obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc
    ([.one destination] ++ List.replicate n (.mul destination destination base)) from hCode).split
  have hFetch : P.getD s.pc Instr.halt = .one destination := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hFirst 0 Nat.zero_lt_one
  let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j =>
    if j = destination then 1 else s.memory j⟩
  have hStep : RunsThrough P ω 1 s mid := throughMachineStep (by simp only [machineStep, hFetch, mid])
  obtain ⟨t, hRun, hPc, hCoin, hResult, hKeep⟩ := throughRepeatedMultiply P ω mid destination base hDistinct n b 1
    (by simp only [mid, if_neg hDistinct.symm, hBase]) (by simp [mid]) hTail
  refine ⟨t, hStep.trans hRun, hPc, hCoin, by simpa only [Nat.one_mul] using hResult, ?_⟩
  intro j hj
  rw [hKeep j hj]
  simp only [mid, if_neg hj]

private def doublingPowerLoopCode (entry exit : ℕ) (destination : ℤ) : List Instr :=
  [.bltz (-17) exit, .add destination destination destination, .sub (-17) (-17) (-15), .bltz (-16) entry]

private theorem throughDoublingPowerLoop {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit coin n value : ℕ) (destination : ℤ) (mem : ℤ → BitVec w) (hDestination : destination < -31)
    (hCode : CodeAt P entry (doublingPowerLoopCode entry exit destination)) (hFit : n ≤ 2 ^ (w - 1))
    (hCtr : mem (-17) = BitVec.ofInt w ((n : ℤ) - 1)) (hValue : mem destination = BitVec.ofNat w value)
    (hOne : mem (-15) = BitVec.ofInt w 1) (hJump : (mem (-16)).toInt < 0) :
    ∃ out, RunsThrough P ω (4 * n + 1) ⟨entry, coin, mem⟩ ⟨exit, coin, out⟩ ∧
      out destination = BitVec.ofNat w (value * 2 ^ n) ∧ ∀ j : ℤ, j ≠ destination → j ≠ -17 → out j = mem j := by
  have hp (i : ℕ) (hi : i < 4) := hCode i hi
  have hp₀ : P.getD entry Instr.halt = .bltz (-17) exit := by simpa [doublingPowerLoopCode] using hp 0 (by decide)
  have hp₁ : P.getD (entry + 1) Instr.halt = .add destination destination destination := by
    simpa [doublingPowerLoopCode] using hp 1 (by decide)
  have hp₂ : P.getD (entry + 2) Instr.halt = .sub (-17) (-17) (-15) := by
    simpa [doublingPowerLoopCode] using hp 2 (by decide)
  have hp₃ : P.getD (entry + 3) Instr.halt = .bltz (-16) entry := by simpa [doublingPowerLoopCode] using hp 3 (by decide)
  have hP : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
  induction n generalizing value mem with
  | zero =>
    have hNeg : (mem (-17)).toInt < 0 := by rw [hCtr, int_word hw] <;> omega
    exact ⟨mem, throughUnconditionalJump P ω ⟨entry, coin, mem⟩ (-17) exit hp₀ hNeg,
      by simpa using hValue, fun _ _ _ => rfl⟩
  | succ n ih =>
    have hIndex : mem (-17) = BitVec.ofInt w (n : ℤ) := by rw [hCtr]; congr 1; omega
    have hBound : (n : ℤ) < 2 ^ (w - 1) := by exact_mod_cast (show n < 2 ^ (w - 1) by omega)
    have hGo : ¬ (mem (-17)).toInt < 0 := by rw [hIndex, int_word hw (by omega) hBound]; omega
    let next (j : ℤ) : BitVec w := if j = -17 then BitVec.ofInt w ((n : ℤ) - 1)
      else if j = destination then BitVec.ofNat w (value * 2) else mem j
    have hDouble : mem destination + mem destination = BitVec.ofNat w (value * 2) := by
      rw [hValue, BitVec.ofNat_add_ofNat, Nat.mul_two]
    have hNext : RunsThrough P ω 4 ⟨entry, coin, mem⟩ ⟨entry, coin, next⟩ := by
      intro fuel
      rw [show 4 + fuel = (((fuel + 1) + 1) + 1) + 1 by omega]
      conv_lhs =>
        rw [exec]
        simp only [hp₀, if_neg hGo]
        rw [exec]
        simp only [hp₁, hDouble]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 1 + 1 = entry + 2 by omega, hp₂,
          if_neg (show (-17 : ℤ) ≠ destination by omega), if_neg (show (-15 : ℤ) ≠ destination by omega), hIndex, hOne, word_sub]
        rw [exec]
        simp (config := { decide := true }) only [show entry + 2 + 1 = entry + 3 by omega, hp₃, if_false,
          if_neg (show (-16 : ℤ) ≠ destination by omega), hJump, if_true]
    obtain ⟨out, hOut, hValue', hKeep⟩ := ih (value * 2) next (by omega) (by simp [next])
      (by simp [next, show destination ≠ -17 by omega])
      (by simp [next, show (-15 : ℤ) ≠ destination by omega, hOne])
      (by simp [next, show (-16 : ℤ) ≠ destination by omega, hJump])
    refine ⟨out, ?_, ?_, ?_⟩
    · rw [show 4 * (n + 1) + 1 = 4 + (4 * n + 1) by omega]
      exact hNext.trans hOut
    · simpa only [pow_succ', Nat.mul_assoc] using hValue'
    · intro j hd hm
      rw [hKeep j hd hm]
      simp only [next, if_neg hm, if_neg hd]

private def powerOfTwoFromRegisterCode (entry : ℕ) (destination exponent : ℤ) : List Instr :=
  [.sub (-17) exponent (-15), .one destination] ++ doublingPowerLoopCode (entry + 2) (entry + 6) destination

private theorem throughPowerOfTwoFromRegister {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (destination exponent : ℤ) (n : ℕ)
    (hDest : destination < -31) (hExp : s.memory exponent = BitVec.ofNat w n) (hFit : n ≤ 2 ^ (w - 1))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (powerOfTwoFromRegisterCode s.pc destination exponent)) :
    ∃ t, RunsThrough P ω (4 * n + 3) s t ∧ t.pc = s.pc + 6 ∧ t.coin = s.coin ∧
      t.memory destination = BitVec.ofNat w (2 ^ n) ∧
      ∀ j : ℤ, j ≠ destination → j ≠ -17 → t.memory j = s.memory j := by
  obtain ⟨hInit, hLoop⟩ := (show CodeAt P s.pc
    ([.sub (-17) exponent (-15), .one destination] ++ doublingPowerLoopCode (s.pc + 2) (s.pc + 6) destination)
      from hCode).split
  have hp₀ : P.getD s.pc Instr.halt = .sub (-17) exponent (-15) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hInit 0 (Nat.zero_lt_succ 1)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .one destination := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hInit 1 (Nat.lt_succ_self 1)
  let mem (j : ℤ) : BitVec w := if j = destination then 1
    else if j = -17 then BitVec.ofInt w ((n : ℤ) - 1) else s.memory j
  have hSet : RunsThrough P ω 2 s ⟨s.pc + 2, s.coin, mem⟩ := by
    intro fuel
    rw [show 2 + fuel = (fuel + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hExp, hOne, ← BitVec.ofInt_natCast, word_sub]
      rw [exec]
      simp only [hp₁]
  obtain ⟨out, hRun, hRes, hKeep⟩ := throughDoublingPowerLoop hw P ω (s.pc + 2) (s.pc + 6) s.coin n 1 destination
    mem hDest hLoop hFit (by simp [mem, show (-17 : ℤ) ≠ destination by omega]) (by simp [mem])
    (by simp [mem, show (-15 : ℤ) ≠ destination by omega, hOne])
    (by simp [mem, show (-16 : ℤ) ≠ destination by omega, hJump])
  refine ⟨⟨s.pc + 6, s.coin, out⟩, ?_, rfl, rfl, ?_, ?_⟩
  · rw [show 4 * n + 3 = 2 + (4 * n + 1) by omega]
    exact hSet.trans hRun
  · simpa only [Nat.one_mul] using hRes
  · intro j hd hm
    change out j = s.memory j
    rw [hKeep j hd hm]
    simp only [mem, if_neg hd, if_neg hm]

private def chooseDyadicCallBudgetCode (entry : ℕ) (num den count : ℤ) (output : ℤ × ℤ) : List Instr :=
  [.mul (-20) den count, .add (-19) num (-28), .sub (-17) (-28) (-28), .one (-18), .sub (-21) (-20) (-19)] ++
    (dyadicBudgetLoopCode (entry + 5) (entry + 11) ++ copyRegisterPairCode output.1 output.2 (-17) (-18))

private theorem throughChooseDyadicCallBudget {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (num den count : ℤ) (output : ℤ × ℤ) (n q N p : ℕ)
    (hDeep : ∀ j ∈ [num, den, count, output.1, output.2], j < -31) (hDistinct : output.1 ≠ output.2)
    (hBound : 2 * (q * N) < 2 ^ (w - 1))
    (hBefore : ∀ j < p, n * 2 ^ j ≤ q * N) (hAfter : q * N < n * 2 ^ p)
    (hMax : n * 2 ^ p ≤ 2 * (q * N))
    (hNum : s.memory num = BitVec.ofNat w n) (hDen : s.memory den = BitVec.ofNat w q)
    (hCount : s.memory count = BitVec.ofNat w N) (hZero : s.memory (-28) = 0)
    (hOne : s.memory (-15) = BitVec.ofNat w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (chooseDyadicCallBudgetCode s.pc num den count output)) :
    ∃ t, RunsThrough P ω (6 * p + 8) s t ∧ t.pc = s.pc + 13 ∧ t.coin = s.coin ∧
      t.memory output.1 = BitVec.ofNat w p ∧ t.memory output.2 = BitVec.ofNat w (2 ^ p) ∧
      ∀ j : ℤ, (j < -21 ∨ -17 < j) → j ≠ output.1 → j ≠ output.2 → t.memory j = s.memory j := by
  have hNumD := hDeep num List.mem_cons_self
  have hDenD := hDeep den (by simp)
  have hCountD := hDeep count (by simp)
  have hOutD₀ := hDeep output.1 (by simp)
  have hOutD₁ := hDeep output.2 (by simp)
  let initialCode : List Instr :=
    [.mul (-20) den count, .add (-19) num (-28), .sub (-17) (-28) (-28), .one (-18), .sub (-21) (-20) (-19)]
  let loop := dyadicBudgetLoopCode (s.pc + 5) (s.pc + 11)
  let copy := copyRegisterPairCode output.1 output.2 (-17) (-18)
  obtain ⟨hInit, hTail⟩ := (show CodeAt P s.pc (initialCode ++ (loop ++ copy)) from hCode).split
  obtain ⟨hLoop, hCopy⟩ := hTail.split
  have hp (i : ℕ) (hi : i < 5) := hInit i hi
  have h₀ : P.getD s.pc Instr.halt = .mul (-20) den count := by simpa [initialCode] using hp 0 (by decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .add (-19) num (-28) := by simpa [initialCode] using hp 1 (by decide)
  have h₂ : P.getD (s.pc + 2) Instr.halt = .sub (-17) (-28) (-28) := by simpa [initialCode] using hp 2 (by decide)
  have h₃ : P.getD (s.pc + 3) Instr.halt = .one (-18) := by simpa [initialCode] using hp 3 (by decide)
  have h₄ : P.getD (s.pc + 4) Instr.halt = .sub (-21) (-20) (-19) := by simpa [initialCode] using hp 4 (by decide)
  let threshold := q * N
  let mem : ℤ → BitVec w := fun j =>
    if j = -21 then BitVec.ofInt w ((threshold : ℤ) - n)
    else if j = -18 then 1 else if j = -17 then BitVec.ofNat w 0
    else if j = -19 then BitVec.ofNat w n else if j = -20 then BitVec.ofNat w threshold else s.memory j
  have hNumAdd : s.memory num + s.memory (-28) = BitVec.ofNat w n := by
    rw [hZero]
    exact (BitVec.add_zero _).trans hNum
  have hThresholdWord : s.memory den * s.memory count = BitVec.ofNat w threshold := by
    rw [hDen, hCount, BitVec.ofNat_mul_ofNat]
  have hDiff : BitVec.ofNat w threshold - BitVec.ofNat w n = BitVec.ofInt w ((threshold : ℤ) - n) := by
    rw [← BitVec.ofInt_natCast w threshold, ← BitVec.ofInt_natCast w n, word_sub]
  have hStart : RunsThrough P ω 5 s ⟨s.pc + 5, s.coin, mem⟩ := by
    intro fuel
    rw [show 5 + fuel = ((((fuel + 1) + 1) + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [h₀, hThresholdWord]
      rw [exec]
      simp (config := { decide := true }) only [h₁, if_false, if_neg (show num ≠ -20 by omega), hNumAdd]
      rw [exec]
      simp (config := { decide := true }) only [show s.pc + 1 + 1 = s.pc + 2 by omega, h₂, if_false, BitVec.sub_self]
      rw [exec]
      simp only [show s.pc + 2 + 1 = s.pc + 3 by omega, h₃]
      rw [exec]
      simp (config := { decide := true }) only [show s.pc + 3 + 1 = s.pc + 4 by omega, h₄, if_false, if_true, hDiff]
  have hTemp (j : ℤ) (h21 : j ≠ -21) (h18 : j ≠ -18) (h17 : j ≠ -17) (h19 : j ≠ -19) (h20 : j ≠ -20) :
      mem j = s.memory j := by simp only [mem, if_neg h21, if_neg h18, if_neg h17, if_neg h19, if_neg h20]
  obtain ⟨midMem, hRun, hExp, hPow, hKeep⟩ := throughDyadicBudgetLoop hw P ω (s.pc + 5) (s.pc + 11) s.coin
    n threshold p mem hLoop hBound hBefore hAfter hMax (by simp [mem]) (by simp [mem])
    (by simp [mem]) (by simp [mem, BitVec.ofInt_natCast]) (by simp [mem])
    ((hTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOne)
    (by rwa [hTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)])
  let mid : ExecutionPoint w := ⟨s.pc + 11, s.coin, midMem⟩
  have hZ : mid.memory (-28) = 0 := (hKeep _ (by decide) (by decide) (by decide) (by decide)).trans
    ((hTemp _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hZero)
  obtain ⟨t, hStore, hPc, hCoin, hA, hB, hPres⟩ := throughCopyRegisterPair P ω mid output.1 output.2 (-17) (-18)
    hDistinct (by omega) (by omega) (by omega) (by omega) hZ hCopy
  refine ⟨t, ?_, hPc, hCoin, hA.trans hExp, hB.trans hPow, ?_⟩
  · rw [show 6 * p + 8 = 5 + (6 * p + 1) + 2 by omega]
    exact (hStart.trans hRun).trans hStore
  · intro j hj h0 h1
    have h21 : j ≠ -21 := by rcases hj with h | h <;> omega
    have h20 : j ≠ -20 := by rcases hj with h | h <;> omega
    have h19 : j ≠ -19 := by rcases hj with h | h <;> omega
    have h18 : j ≠ -18 := by rcases hj with h | h <;> omega
    have h17 : j ≠ -17 := by rcases hj with h | h <;> omega
    exact (hPres j h0 h1).trans ((hKeep j h17 h18 h19 h21).trans (hTemp j h21 h18 h17 h19 h20))

private theorem outRatSetAppend {m w v d : ℕ} (before after : ℤ → BitVec w)
    (guest : ℤ → BitVec v) (extend : (Fin d → ℝ) → Fin m → ℝ)
    (hCount : outCount after = outCount before + outCount guest)
    (hPrefix : ∀ r < outCount before, outRatVec m after r = outRatVec m before r)
    (hSuffix : ∀ r < outCount guest, outRatVec m after (outCount before + r) = extend (outRatVec d guest r)) :
    outRatSet m after = outRatSet m before ∪ extend '' outRatSet d guest := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases hOld : r < outCount before
    · exact Or.inl ⟨r, hOld, hPrefix r hOld⟩
    · have hNew : r - outCount before < outCount guest := by omega
      have hRow := hSuffix (r - outCount before) hNew
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hOld)] at hRow
      exact Or.inr ⟨outRatVec d guest (r - outCount before), ⟨_, hNew, rfl⟩, hRow.symm⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨r, by omega, (hPrefix r hr).symm⟩
    · exact ⟨outCount before + r, by omega, (hSuffix r hr).symm⟩

private def repeatUnitShiftCode (dest one : ℤ) (subtract : Bool) (n : ℕ) : List Instr :=
  List.replicate n (if subtract then .sub dest dest one else .add dest dest one)

private theorem throughRepeatUnitShift {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (dest one : ℤ) (hneq : dest ≠ one) (subtract : Bool) (n : ℕ) (value : ℤ)
    (hone : s.memory one = BitVec.ofInt w 1) (hval : s.memory dest = BitVec.ofInt w value)
    (hcode : CodeAt P s.pc (repeatUnitShiftCode dest one subtract n)) :
    ∃ t, RunsThrough P ω n s t ∧ t.pc = s.pc + n ∧ t.coin = s.coin ∧
      t.memory dest = BitVec.ofInt w (if subtract then value - n else value + n) ∧
      ∀ j : ℤ, j ≠ dest → t.memory j = s.memory j := by
  induction n generalizing s value with
  | zero =>
    refine ⟨s, by simp [RunsThrough], by simp, rfl, ?_, fun _ _ => rfl⟩
    cases subtract <;> simpa using hval
  | succ n ih =>
    let op := if subtract then Instr.sub dest dest one else Instr.add dest dest one
    obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc ([op] ++ repeatUnitShiftCode dest one subtract n) from
      by simpa only [repeatUnitShiftCode, op, List.replicate_succ, List.cons_append, List.nil_append] using hcode).split
    have h₀ : P.getD s.pc Instr.halt = op := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using hFirst 0 Nat.zero_lt_one
    let value' : ℤ := if subtract then value - 1 else value + 1
    let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin, fun j => if j = dest then BitVec.ofInt w value' else s.memory j⟩
    have h₁ : RunsThrough P ω 1 s mid := by
      apply throughMachineStep
      cases subtract <;>
        simp only [machineStep, h₀, op, mid, value', Bool.false_eq_true, if_false, if_true, hval, hone,
          word_sub, ← BitVec.ofInt_add]
    have hOne' : mid.memory one = BitVec.ofInt w 1 := by simp [mid, hneq.symm, hone]
    have hVal' : mid.memory dest = BitVec.ofInt w value' := by simp [mid]
    have hCode' : CodeAt P mid.pc (repeatUnitShiftCode dest one subtract n) := hTail
    obtain ⟨t, ht, hpc, hc, hR, hkeep⟩ := ih mid value' hOne' hVal' hCode'
    refine ⟨t, ?_, ?_, hc, ?_, ?_⟩
    · rw [show n + 1 = 1 + n by omega]
      exact h₁.trans ht
    · rw [hpc]
      dsimp [mid]
      omega
    · rw [hR]
      congr 1
      cases subtract <;> dsimp [value'] <;> omega
    · intro j hj
      rw [hkeep j hj]
      simp only [mid, if_neg hj]

private def writeLiteralCode (dest one a : ℤ) : List Instr :=
  [.sub dest dest dest] ++ repeatUnitShiftCode dest one (decide (a < 0)) a.natAbs

private theorem throughWriteLiteral {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (dest one a : ℤ) (hneq : dest ≠ one) (hone : s.memory one = BitVec.ofInt w 1)
    (hcode : CodeAt P s.pc (writeLiteralCode dest one a)) :
    ∃ t, RunsThrough P ω (writeLiteralCode dest one a).length s t ∧ t.pc = s.pc + (writeLiteralCode dest one a).length ∧
      t.coin = s.coin ∧ t.memory dest = BitVec.ofInt w a ∧ ∀ j : ℤ, j ≠ dest → t.memory j = s.memory j := by
  obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc ([.sub dest dest dest] ++
    repeatUnitShiftCode dest one (decide (a < 0)) a.natAbs) from hcode).split
  have h₀ : P.getD s.pc Instr.halt = .sub dest dest dest := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hFirst 0 Nat.zero_lt_one
  let mid : ExecutionPoint w := ⟨s.pc + 1, s.coin,
    fun j => if j = dest then s.memory dest - s.memory dest else s.memory j⟩
  have hR : RunsThrough P ω 1 s mid := by
    apply throughMachineStep
    simp only [machineStep, h₀, mid]
  have hOne' : mid.memory one = BitVec.ofInt w 1 := by simp [mid, hneq.symm, hone]
  have hVal' : mid.memory dest = BitVec.ofInt w 0 := by simp [mid]
  obtain ⟨t, ht, hpc, hc, hOut, hKeep⟩ := throughRepeatUnitShift P ω mid dest one hneq (decide (a < 0))
    a.natAbs 0 hOne' hVal' hTail
  refine ⟨t, ?_, ?_, hc, ?_, ?_⟩
  · simpa only [writeLiteralCode, repeatUnitShiftCode, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.zero_add] using hR.trans ht
  · simpa only [writeLiteralCode, repeatUnitShiftCode, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.zero_add, Nat.add_assoc, mid] using hpc
  · rw [hOut]
    congr 1
    by_cases h : a < 0
    · simp only [decide_eq_true h, if_true, zero_sub, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
    · simp only [decide_eq_false h, Bool.false_eq_true, if_false, zero_add, Int.natAbs_of_nonneg (le_of_not_gt h)]
  · intro j hj
    rw [hKeep j hj]
    simp only [mid, if_neg hj]

private def writeGuestLiteralsCode (literals : List ℤ) : List Instr :=
  literals.flatMap fun a => writeLiteralCode (guestLiteralCell a) (-15) a

private theorem throughWriteGuestLiterals {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (literals : List ℤ) (hone : s.memory (-15) = BitVec.ofInt w 1)
    (hcode : CodeAt P s.pc (writeGuestLiteralsCode literals)) :
    ∃ t, RunsThrough P ω (writeGuestLiteralsCode literals).length s t ∧
      t.pc = s.pc + (writeGuestLiteralsCode literals).length ∧ t.coin = s.coin ∧
      (∀ a ∈ literals, t.memory (guestLiteralCell a) = BitVec.ofInt w a) ∧
      ∀ j : ℤ, (∀ a ∈ literals, j ≠ guestLiteralCell a) → t.memory j = s.memory j := by
  induction literals generalizing s with
  | nil =>
    refine ⟨s, by simp [writeGuestLiteralsCode, RunsThrough], by simp [writeGuestLiteralsCode], rfl, ?_, ?_⟩
    · simp
    · intros
      rfl
  | cons a ls ih =>
    obtain ⟨hHead, hTail⟩ := (show CodeAt P s.pc (writeLiteralCode (guestLiteralCell a) (-15) a ++
      writeGuestLiteralsCode ls) from hcode).split
    have hne : guestLiteralCell a ≠ -15 := by have h := guestLiteralCell_bound a; omega
    obtain ⟨mid, hm, hMpc, hMc, hMval, hMkeep⟩ := throughWriteLiteral P ω s (guestLiteralCell a) (-15) a hne hone hHead
    have hOne' : mid.memory (-15) = BitVec.ofInt w 1 := (hMkeep (-15) hne.symm).trans hone
    have hTail' : CodeAt P mid.pc (writeGuestLiteralsCode ls) := by rwa [hMpc]
    obtain ⟨t, ht, hTpc, hTc, hTval, hTkeep⟩ := ih mid hOne' hTail'
    refine ⟨t, ?_, ?_, hTc.trans hMc, ?_, ?_⟩
    · simpa only [writeGuestLiteralsCode, List.flatMap_cons, List.length_append] using hm.trans ht
    · rw [hTpc, hMpc]
      simp only [writeGuestLiteralsCode, List.flatMap_cons, List.length_append, Nat.add_assoc]
    · intro b hb
      rcases List.mem_cons.1 hb with hba | hb
      · subst b
        by_cases ha : a ∈ ls
        · exact hTval a ha
        · have hKeep : ∀ b ∈ ls, guestLiteralCell a ≠ guestLiteralCell b := by
            intro b hb heq
            exact ha ((guestLiteralCell_injective heq).symm ▸ hb)
          exact (hTkeep (guestLiteralCell a) hKeep).trans hMval
      · exact hTval b hb
    · intro j hj
      exact (hTkeep j (fun b hb => hj b (List.mem_cons_of_mem _ hb))).trans
        (hMkeep j (hj a List.mem_cons_self))

private def prepareGuestFrameCode (literals : List ℤ) : List Instr :=
  [.sub (-4) (-28) (-15), .sub (-8) (-28) (-28), .udiv (-3) (-2) (-17)] ++ writeGuestLiteralsCode literals

private theorem throughPrepareGuestFrame {v w base : ℕ} (hv : 0 < v) (hvw : v < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (literals : List ℤ)
    (hCode : CodeAt P s.pc (prepareGuestFrameCode literals))
    (hBase : s.memory (-1) = BitVec.ofNat w base) (hMod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hTwo : s.memory (-17) = BitVec.ofNat w 2)
    (hZero : s.memory (-28) = 0) :
    ∃ u, RunsThrough P ω (prepareGuestFrameCode literals).length s u ∧
      u.pc = s.pc + (prepareGuestFrameCode literals).length ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base 0 literals u.memory u.memory ∧
      ∀ j : ℤ, (∀ a ∈ literals, j ≠ guestLiteralCell a) → j ≠ -3 → j ≠ -4 → j ≠ -8 → u.memory j = s.memory j := by
  obtain ⟨hSetup, hLiterals⟩ := (show CodeAt P s.pc
    ([.sub (-4) (-28) (-15), .sub (-8) (-28) (-28), .udiv (-3) (-2) (-17)] ++
      writeGuestLiteralsCode literals) from hCode).split
  have hp₀ : P.getD s.pc Instr.halt = .sub (-4) (-28) (-15) := by
    simpa only [Nat.add_zero, List.getD_cons_zero] using hSetup 0 (Nat.zero_lt_succ 2)
  have hp₁ : P.getD (s.pc + 1) Instr.halt = .sub (-8) (-28) (-28) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hSetup 1 (by decide)
  have hp₂ : P.getD (s.pc + 2) Instr.halt = .udiv (-3) (-2) (-17) := by
    simpa only [List.getD_cons_succ, List.getD_cons_zero] using hSetup 2 (by decide)
  have hFit : (2 : ℕ) ^ v < 2 ^ w := Nat.pow_lt_pow_right (by decide) hvw
  have hFitTwo : (2 : ℕ) < 2 ^ w := (by decide : (2 : ℕ) ≤ 2 ^ (1 : ℕ)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hHalf : (2 : ℕ) ^ (v - 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have hHalfEq : (2 : ℕ) ^ v / 2 = 2 ^ (v - 1) := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hDiv : BitVec.ofNat w (2 ^ v) / BitVec.ofNat w 2 = BitVec.ofNat w (2 ^ (v - 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hFit, Nat.mod_eq_of_lt hFitTwo, Nat.mod_eq_of_lt (hHalf.trans_lt hFit), hHalfEq]
  let mid : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    if j = -3 then BitVec.ofNat w (2 ^ (v - 1)) else if j = -8 then BitVec.ofNat w 0
    else if j = -4 then BitVec.ofInt w (-1) else s.memory j⟩
  have hInitial : RunsThrough P ω 3 s mid := by
    intro fuel
    rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega]
    conv_lhs =>
      rw [exec]
      simp only [hp₀, hZero, hOne, show (0 : BitVec w) = BitVec.ofInt w 0 by rfl, word_sub, zero_sub]
      rw [exec]
      simp (config := { decide := true }) only [hp₁, if_false, hZero, BitVec.sub_self]
      rw [exec]
      simp (config := { decide := true }) only [show s.pc + 1 + 1 = s.pc + 2 by omega, hp₂, if_false, hMod, hTwo, hDiv]
  have hOne' : mid.memory (-15) = BitVec.ofInt w 1 := by simpa [mid] using hOne
  have hLiterals' : CodeAt P mid.pc (writeGuestLiteralsCode literals) := hLiterals
  obtain ⟨u, hU, hPc, hCoin, hLitWords, hKeep⟩ := throughWriteGuestLiterals P ω mid literals hOne' hLiterals'
  have hRetain (j : ℤ) (hj : -31 ≤ j) : u.memory j = mid.memory j :=
    hKeep j (fun a _ h => by have hb := guestLiteralCell_bound a; omega)
  refine ⟨u, ?_, ?_, hCoin, ?_, ?_⟩
  · simpa only [prepareGuestFrameCode, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using
      hInitial.trans hU
  · rw [hPc]
    simp only [prepareGuestFrameCode, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, mid,
      Nat.add_assoc]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hLitWords, fun _ _ _ _ _ _ => rfl⟩
    · rw [hRetain (-1) (by decide)]
      simpa [mid] using hBase
    · rw [hRetain (-2) (by decide)]
      simpa [mid] using hMod
    · rw [hRetain (-3) (by decide)]
      rfl
    · rw [hRetain (-4) (by decide)]
      simp only [mid, show (-4 : ℤ) ≠ -3 by decide, show (-4 : ℤ) ≠ -8 by decide, if_false, if_true]
      have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
      rw [int_word (by omega) (by omega) (by omega)]
      decide
    · rw [hRetain (-15) (by decide)]
      exact hOne'
    · rw [hRetain (-8) (by decide)]
      rfl
  · intro j hj h3 h4 h8
    rw [hKeep j hj]
    simp only [mid, if_neg h3, if_neg h4, if_neg h8]

private def materializeGuestCallCode (entry : ℕ) (sources literals : List ℤ) : List Instr :=
  copyStoredArrayCode entry (entry + 10) ++ writeIndirectWordsCode (-21) (-15) sources ++
    prepareGuestFrameCode literals

private theorem throughMaterializeGuestCall {v w base src : ℕ} (hv : 0 < v) (hvw : v < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (savedInput suffix sources literals : List ℤ)
    (hCode : CodeAt P s.pc (materializeGuestCallCode s.pc sources literals))
    (hBoundary : base + 2 ^ v ≤ 2 ^ (w - 1)) (hDisjoint : src + savedInput.length ≤ base)
    (hCapacity : (savedInput ++ suffix).length ≤ 2 ^ (v - 1))
    (hWords : ∀ a ∈ savedInput ++ suffix, 0 ≤ a ∧ a < (2 : ℤ) ^ v)
    (hSuffixLen : sources.length = suffix.length)
    (hSource : ∀ j ∈ sources, j < -14 ∧ j ≠ -21)
    (hPrefix : ∀ i < savedInput.length, s.memory ((src : ℤ) + i) = BitVec.ofInt w (savedInput.getD i 0))
    (hSuffix : ∀ i < sources.length, s.memory (sources.getD i 0) = BitVec.ofInt w (suffix.getD i 0))
    (hFresh : ∀ (i : ℕ), i < 2 ^ v → s.memory ((base : ℤ) + i) = 0)
    (hBase : s.memory (-1) = BitVec.ofNat w base) (hMod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hCopySrc : s.memory (-19) = BitVec.ofInt w (src : ℤ)) (hCopyDst : s.memory (-20) = BitVec.ofInt w (base : ℤ))
    (hCopyLen : s.memory (-18) = BitVec.ofInt w (savedInput.length : ℤ))
    (hTailPtr : s.memory (-21) = BitVec.ofInt w ((base + savedInput.length : ℕ) : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hTwo : s.memory (-17) = BitVec.ofNat w 2)
    (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0) :
    ∃ u, RunsThrough P ω (7 * savedInput.length + 4 + 2 * suffix.length + (prepareGuestFrameCode literals).length) s u ∧
      u.pc = s.pc + (materializeGuestCallCode s.pc sources literals).length ∧ u.coin = s.coin ∧
      GuestFrameHeader v w base 0 literals u.memory u.memory ∧
      MemoryEmbeds base (loadWords v (savedInput ++ suffix)) u.memory ∧
      (∀ j : ℤ, 0 ≤ j → j < base → u.memory j = s.memory j) ∧
      (∀ j : ℤ, j < -14 → j ≠ -21 → (∀ a ∈ literals, j ≠ guestLiteralCell a) → u.memory j = s.memory j) := by
  have hw : 0 < w := by omega
  have hCap : savedInput.length + suffix.length ≤ 2 ^ v := by
    rw [List.length_append] at hCapacity
    exact hCapacity.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hCodeFront, hCodeHeader⟩ := (show CodeAt P s.pc
    ((copyStoredArrayCode s.pc (s.pc + 10) ++ writeIndirectWordsCode (-21) (-15) sources) ++
      prepareGuestFrameCode literals) from (by simpa only [materializeGuestCallCode, ← List.append_assoc] using hCode)).split
  obtain ⟨hCodeCopy, hCodeSuffix⟩ := hCodeFront.split
  have hc₀ : src + savedInput.length ≤ 2 ^ (w - 1) := by omega
  have hc₁ : base + savedInput.length ≤ 2 ^ (w - 1) := by omega
  obtain ⟨copied, hCopyRun, hCopyPos, hCopyNeg⟩ := throughCopyStoredArray hw P ω s (s.pc + 10)
    src base savedInput.length hCodeCopy hc₀ hc₁ (Or.inl hDisjoint) hCopySrc hCopyDst hCopyLen hOne hZero hJump
  let t : ExecutionPoint w := ⟨s.pc + 10, s.coin, copied⟩
  have hCopied (j : ℤ) (hj : j < -14) : copied j = s.memory j := hCopyNeg j (by omega) (Or.inl hj)
  have hCodeSuffix' : CodeAt P t.pc (writeIndirectWordsCode (-21) (-15) sources) := hCodeSuffix
  have hsCap : base + savedInput.length + sources.length ≤ 2 ^ (w - 1) := by omega
  obtain ⟨z, hWriteRun, hZpc, hZcoin, _, hZmem⟩ := throughWriteIndirectWords hw P ω t (-21) (-15)
    (by decide) (by decide) (by decide) sources (fun j hj => ⟨by have h := (hSource j hj).1; omega, (hSource j hj).2⟩)
    (base + savedInput.length) hsCap ((hCopied _ (by decide)).trans hTailPtr) ((hCopied _ (by decide)).trans hOne)
    hCodeSuffix'
  have hZbelow (j : ℤ) (hj : j < base) (hne : j ≠ -21) : z.memory j = copied j := by
    have htest : ¬ ((↑(base + savedInput.length) : ℤ) ≤ j ∧
        j < (↑(base + savedInput.length) : ℤ) + sources.length) := by omega
    simpa only [t, if_neg htest] using hZmem j hne
  have hOldBase : z.memory (-1) = BitVec.ofNat w base := by
    rw [hZbelow (-1) (by omega) (by decide), hCopyNeg (-1) (by decide) (Or.inr (by decide)), hBase]
  have hOldMod : z.memory (-2) = BitVec.ofNat w (2 ^ v) := by
    rw [hZbelow (-2) (by omega) (by decide), hCopyNeg (-2) (by decide) (Or.inr (by decide)), hMod]
  have hOldOne : z.memory (-15) = BitVec.ofInt w 1 := by
    rw [hZbelow (-15) (by omega) (by decide), hCopied (-15) (by decide), hOne]
  have hOldTwo : z.memory (-17) = BitVec.ofNat w 2 := by
    rw [hZbelow (-17) (by omega) (by decide), hCopied (-17) (by decide), hTwo]
  have hOldZero : z.memory (-28) = 0 := by
    rw [hZbelow (-28) (by omega) (by decide), hCopied (-28) (by decide), hZero]
  have hHeaderCode : CodeAt P z.pc (prepareGuestFrameCode literals) := by
    rw [hZpc]
    have hCopyCodeLen : (copyStoredArrayCode s.pc (s.pc + 10)).length = 10 := rfl
    simpa only [t, List.length_append, hCopyCodeLen, writeIndirectWordsCode_length, Nat.add_assoc] using hCodeHeader
  obtain ⟨u, hUrun, hUpc, hUcoin, hHeader, hUmem⟩ := throughPrepareGuestFrame hv hvw P ω z literals
    hHeaderCode hOldBase hOldMod hOldOne hOldTwo hOldZero
  have hAboveLiterals (j : ℤ) (hlo : -31 ≤ j) (a : ℤ) (_ : a ∈ literals) : j ≠ guestLiteralCell a := by
    have ha := guestLiteralCell_bound a
    omega
  refine ⟨u, ?_, ?_, hUcoin.trans hZcoin, hHeader, ?_, ?_, ?_⟩
  · rw [← hSuffixLen]
    exact (hCopyRun.trans hWriteRun).trans hUrun
  · rw [hUpc, hZpc]
    simp only [t, materializeGuestCallCode, copyStoredArrayCode, copyFrameWordsCode, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, writeIndirectWordsCode_length, Nat.add_assoc]
    omega
  · apply embeddedInputFromWrittenWords hv hvw.le (savedInput ++ suffix) hCapacity hWords u.memory
    · intro i hi
      have hNonneg : (0 : ℤ) ≤ (base : ℤ) + i := by positivity
      rw [hUmem _ (hAboveLiterals _ (by omega)) (by omega) (by omega) (by omega), hZmem _ (by omega)]
      change (if (↑(base + savedInput.length) : ℤ) ≤ (base : ℤ) + i ∧
          (base : ℤ) + i < (↑(base + savedInput.length) : ℤ) + sources.length then
          copied (sources.getD (((base : ℤ) + i) - (↑(base + savedInput.length) : ℤ)).toNat 0)
        else copied ((base : ℤ) + i)) = _
      by_cases hLeft : i < savedInput.length
      · rw [if_neg (by omega), hCopyPos _ hNonneg, if_pos (by omega)]
        rw [show (src : ℤ) + ((base : ℤ) + i - base) = (src : ℤ) + i by omega, hPrefix i hLeft]
        rw [List.getD_append _ _ _ _ hLeft]
      · rw [List.length_append] at hi
        have hInd : i - savedInput.length < sources.length := by omega
        have hI := hSource (sources.getD (i - savedInput.length) 0)
          (by rw [List.getD_eq_getElem _ _ hInd]; exact List.getElem_mem hInd)
        rw [if_pos (by omega),
          show (((base : ℤ) + i) - (↑(base + savedInput.length) : ℤ)).toNat = i - savedInput.length by omega,
          hCopied _ hI.1, hSuffix _ hInd, List.getD_append_right _ _ _ _ (by omega)]
    · intro i hAbove hi
      rw [List.length_append] at hAbove
      rw [hUmem _ (hAboveLiterals _ (by omega)) (by omega) (by omega) (by omega), hZmem _ (by omega)]
      simp only [if_neg (show ¬ ((↑(base + savedInput.length) : ℤ) ≤ (base : ℤ) + i ∧
        (base : ℤ) + i < (↑(base + savedInput.length) : ℤ) + sources.length) by omega), t]
      rw [hCopyPos _ (by omega), if_neg (by omega), hFresh i hi]
  · intro j hj hLt
    rw [hUmem _ (hAboveLiterals _ (by omega)) (by omega) (by omega) (by omega), hZbelow j hLt (by omega),
      hCopyPos _ hj, if_neg (by omega)]
  · intro j hhi hne hSafe
    rw [hUmem _ hSafe (by omega) (by omega) (by omega), hZbelow j (by omega) hne, hCopied j hhi]

private theorem runMaterializedGuestCall {v w base : ℕ} (hv : 0 < v) (hvw : v < w)
    (hBoundary : base + 2 ^ v ≤ 2 ^ (w - 1)) (guest front rear : List Instr) (ω : Coins) (ret exit : ℕ)
    (input : List ℤ) (prep fuel : ℕ) (start prepared : ExecutionPoint w) (final : ℤ → BitVec v)
    (hPrep : RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω prep start prepared)
    (hEntry : prepared.pc = front.length) (hCoin : prepared.coin = start.coin)
    (hHeader : GuestFrameHeader v w base 0 (guest.flatMap instructionAddresses) prepared.memory prepared.memory)
    (hMem : MemoryEmbeds base (loadWords v input) prepared.memory)
    (hRun : exec guest (fun i => ω (i + start.coin)) fuel 0 0 (loadWords v input) = some final)
    (hWidths : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (hFuel : fuel ≤ 2 ^ (w - 1)) (hLimit : prepared.memory (-30) = BitVec.ofNat w fuel)
    (hZero : prepared.memory (-28) = 0) (hJump : (prepared.memory (-16)).toInt < 0)
    (hCode : CodeAt (front ++ guestProgramCode front.length ret guest ++ rear) ret (coinPaddingAfterGuestCode ret exit)) :
    ∃ steps ≤ prep + 20 * fuel + 3, ∃ out,
      RunsThrough (front ++ guestProgramCode front.length ret guest ++ rear) ω steps start
        ⟨exit, start.coin + fuel, out⟩ ∧
      MemoryEmbeds base final out ∧
      (∀ j < (base : ℤ), j ≠ -5 → j ≠ -6 → j ≠ -7 → j ≠ -8 → j ≠ -29 → out j = prepared.memory j) := by
  let guestInitial : ExecutionPoint v := ⟨0, 0, loadWords v input⟩
  have hRel : RelatedGuestState guest front.length base start.coin prepared.memory guestInitial prepared := by
    refine ⟨?_, ?_, hHeader, hMem⟩
    · simpa only [guestInitial, guestBlockStart, Nat.min_zero, Nat.mul_zero, Nat.add_zero] using hEntry
    · simpa only [guestInitial, Nat.zero_add] using hCoin
  obtain ⟨steps, hs, out, hPadded, hOutput, hKeep⟩ := exactGuestReturnWithPadding hv hvw hBoundary
    guest front rear ω start.coin ret exit hWidths fuel hFuel guestInitial prepared final rfl hRel
    hRun hLimit hZero hJump hCode
  exact ⟨prep + steps, by omega, out, hPrep.trans hPadded, hOutput, hKeep⟩

private theorem runAndAppendPreparedGuest {v w d m base : ℕ} (hv : 0 < v) (hvw : v < w) (hd : 0 < d)
    (hBoundary : base + 2 ^ v ≤ 2 ^ (w - 1)) (program front rear : List Instr) (ω : Coins)
    (ret returned exit : ℕ) (input : List ℤ) (prep fuel : ℕ) (start prepared : ExecutionPoint w)
    (final : ℤ → BitVec v) (e : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d)
    (first exponent : ℕ) (shift : RationalWords)
    (hPrep : RunsThrough (front ++ guestProgramCode front.length ret program ++ rear) ω prep start prepared)
    (hEntry : prepared.pc = front.length) (hCoin : prepared.coin = start.coin)
    (hHeader : GuestFrameHeader v w base 0 (program.flatMap instructionAddresses) prepared.memory prepared.memory)
    (hMem : MemoryEmbeds base (loadWords v input) prepared.memory)
    (hRun : exec program (fun i => ω (i + start.coin)) fuel 0 0 (loadWords v input) = some final)
    (hWidths : Nat.log2 (maxWord (program.flatMap instructionAddresses)) + 2 ≤ v)
    (hFuel : fuel ≤ 2 ^ (w - 1)) (hLimit : prepared.memory (-30) = BitVec.ofNat w fuel)
    (hZero : prepared.memory (-28) = 0) (hJump : (prepared.memory (-16)).toInt < 0)
    (hCode : CodeAt (front ++ guestProgramCode front.length ret program ++ rear) ret (coinPaddingAfterGuestCode ret returned))
    (hAppend : CodeAt (front ++ guestProgramCode front.length ret program ++ rear)
      returned (appendGuestOutputCode returned exit e reg))
    (hGuestSize : 2 * (outCount final * d) + 2 ≤ 2 ^ (v - 1))
    (hSeparate : outputRowStart m (first + outCount final) ≤ base + 1)
    (hArith : exponent + v * d ≤ w - 1)
    (hShiftSize : shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent) (hShiftDen : 0 < shift.2)
    (hDest : prepared.memory reg.pointer = BitVec.ofInt w (outputRowStart m first : ℤ))
    (hShift₀ : prepared.memory reg.shift.1 = BitVec.ofNat w shift.1)
    (hShift₁ : prepared.memory reg.shift.2 = BitVec.ofNat w shift.2) :
    ∃ steps ≤ prep + 20 * fuel + 3 + ((5 + 24 * d + 4 * m) * outCount final + 4), ∃ out,
      RunsThrough (front ++ guestProgramCode front.length ret program ++ rear) ω steps start ⟨exit, start.coin + fuel, out⟩ ∧
      out reg.pointer = BitVec.ofInt w (outputRowStart m (first + outCount final) : ℤ) ∧
      (∀ r < outCount final, outRatVec m out (first + r) = restoredWordProfile e shift (guestProfileWordPair final r)) ∧
      (∀ j : ℤ, 0 ≤ j → j < base → (j < (outputRowStart m first : ℤ) ∨
        (outputRowStart m (first + outCount final) : ℤ) ≤ j) → out j = prepared.memory j) ∧
      out (-15) = BitVec.ofInt w 1 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      (∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
        j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) → out j = prepared.memory j) := by
  let host := front ++ guestProgramCode front.length ret program ++ rear
  obtain ⟨used, hUsed, mem, hPadded, hOutput, hKeep⟩ := runMaterializedGuestCall hv hvw hBoundary program front rear
      ω ret returned input prep fuel start prepared final hPrep hEntry hCoin hHeader hMem hRun hWidths hFuel hLimit
      hZero hJump hCode
  have hKeepDeep (j : ℤ) (hj : j < -31) : mem j = prepared.memory j :=
    hKeep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSeed₀ := reg.stableRegisters reg.shift.1 (by simp)
  have hSeed₁ := reg.stableRegisters reg.shift.2 (by simp)
  let mid : ExecutionPoint w := ⟨returned, start.coin + fuel, mem⟩
  obtain ⟨used', hUsed', out, hRunAppend, hPointer, hRows, hPres, hMOne, hMZero, hMJump, hDeep⟩ :=
    throughAppendGuestOutput hv hvw.le hd host ω mid final
    exit first exponent e reg shift hAppend hOutput hBoundary hGuestSize hSeparate hArith hShiftSize hShiftDen
    (by change mem (-1) = _; rw [hKeep _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      BitVec.ofInt_natCast]; exact hHeader.baseWord)
    ((hKeepDeep _ reg.pointerDeep).trans hDest) ((hKeepDeep _ hSeed₀.1).trans hShift₀)
    ((hKeepDeep _ hSeed₁.1).trans hShift₁)
    ((hKeep _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hHeader.oneWord)
    ((hKeep _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hZero)
    (by change (mem (-16)).toInt < 0; rwa [hKeep _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
  refine ⟨used + used', by omega, out, hPadded.trans hRunAppend, hPointer, hRows, ?_, hMOne, hMZero, hMJump, ?_⟩
  · intro j hj hj' hRange
    exact (hPres j hj hRange).trans (hKeep j hj' (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro j hj hc hp ha₀ ha₁ hr
    exact (hDeep j hj hc hp ha₀ ha₁ hr).trans (hKeepDeep j hj)

private structure GeometricBoxDriverRegisters (d : ℕ) where
  remainingBoxes : ℤ
  ordinal : ℤ
  radix : ℤ
  ratio : ℤ × ℤ
  geometricWords : List GeometricCoordinateWords
  checks : GeometricBoxChecks
  projectedKappas : List (ℤ × ℤ)
  projectedSum : ℤ × ℤ
  inputSuffix : List ℤ
  total : ℤ
  error : ℤ
  archive : ℤ
  prefixLength : ℤ
  pageSize : ℤ
  frameBase : ℤ
  fuel : ℤ
  output : ProfileOutputRegisters d

private def geometricOrdinalSource {d : ℕ} (reg : GeometricBoxDriverRegisters d) (j : ℤ) : ℤ :=
  if j = reg.ordinal then reg.remainingBoxes else if j = -20 then reg.ratio.1 else reg.ratio.2

private def beginGeometricOrdinalCode {d : ℕ} (reg : GeometricBoxDriverRegisters d) : List Instr :=
  directCopiesCode (-28) (geometricOrdinalSource reg) [reg.ordinal, -20, -21]

private theorem throughBeginGeometricOrdinal {w d : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : GeometricBoxDriverRegisters d) (ordinal R : ℕ)
    (hOrd : reg.ordinal < -31) (hDistinct : ∀ j ∈ [reg.remainingBoxes, reg.ratio.1, reg.ratio.2],
      j < -31 ∧ j ≠ reg.ordinal)
    (hCounter : s.memory reg.remainingBoxes = BitVec.ofNat w ordinal)
    (hNum : s.memory reg.ratio.1 = BitVec.ofNat w (1 + R))
    (hDen : s.memory reg.ratio.2 = BitVec.ofNat w R)
    (hZero : s.memory (-28) = 0) (hCode : CodeAt P s.pc (beginGeometricOrdinalCode reg)) :
    ∃ t, RunsThrough P ω 3 s t ∧ t.pc = s.pc + 3 ∧ t.coin = s.coin ∧
      t.memory reg.ordinal = BitVec.ofNat w ordinal ∧ t.memory (-20) = BitVec.ofNat w (1 + R) ∧
      t.memory (-21) = BitVec.ofNat w R ∧
      ∀ j : ℤ, j ≠ reg.ordinal → j ≠ -20 → j ≠ -21 → t.memory j = s.memory j := by
  let cells := [reg.ordinal, (-20 : ℤ), -21]
  have hCopy (j : ℤ) (_ : j ∈ cells) : geometricOrdinalSource reg j ∉ cells := by
    have hSource : geometricOrdinalSource reg j ∈ [reg.remainingBoxes, reg.ratio.1, reg.ratio.2] := by
      unfold geometricOrdinalSource
      split_ifs <;> simp
    have ⟨hlo, hne⟩ := hDistinct _ hSource
    simp [cells, hne, show geometricOrdinalSource reg j ≠ -20 by omega, show geometricOrdinalSource reg j ≠ -21 by omega]
  have hZeroOutside : (-28 : ℤ) ∉ cells := by
    simp [cells, show (-28 : ℤ) ≠ reg.ordinal by omega]
  let t : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    if j ∈ cells then s.memory (geometricOrdinalSource reg j) else s.memory j⟩
  have hRun : RunsThrough P ω 3 s t := throughDirectCopies P ω s (-28) (geometricOrdinalSource reg) cells hZero
    hZeroOutside hCopy hCode
  refine ⟨t, hRun, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [t, cells, geometricOrdinalSource, hCounter]
  · simp [t, cells, geometricOrdinalSource, show (-20 : ℤ) ≠ reg.ordinal by omega, hNum]
  · simp [t, cells, geometricOrdinalSource, show (-21 : ℤ) ≠ reg.ordinal by omega, hDen]
  · intro j hj h20 h21
    simp [t, cells, hj, h20, h21]

private def beginGeometricChecksCode {d : ℕ} (reg : GeometricBoxDriverRegisters d) : List Instr :=
  copyRegisterPairCode reg.checks.sumRegister.1 reg.checks.sumRegister.2 (-28) (-15)

private theorem throughInitializeDeepFraction {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (registers : ℤ × ℤ) (hDistinct : registers.1 ≠ registers.2)
    (hDeep₀ : registers.1 < -31) (hDeep₁ : registers.2 < -31)
    (hZero : s.memory (-28) = 0) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (copyRegisterPairCode registers.1 registers.2 (-28) (-15))) :
    ∃ t, RunsThrough P ω 2 s t ∧ t.pc = s.pc + 2 ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory registers (0, 1) ∧
      ∀ j : ℤ, j ≠ registers.1 → j ≠ registers.2 → t.memory j = s.memory j := by
  obtain ⟨t, hRun, hPc, hCoin, h₀, h₁, hKeep⟩ := throughCopyRegisterPair P ω s registers.1 registers.2 (-28) (-15)
    hDistinct (by omega) (by omega) (by omega) (by omega) hZero hCode
  have hOne' : s.memory (-15) = BitVec.ofNat w 1 := by rw [← BitVec.ofInt_natCast w 1]; exact hOne
  exact ⟨t, hRun, hPc, hCoin, ⟨h₀.trans hZero, h₁.trans hOne'⟩, hKeep⟩

private def decodeGeometricBoxCode {d : ℕ} (entry : ℕ) (reg : GeometricBoxDriverRegisters d) : List Instr :=
  beginGeometricOrdinalCode reg ++
    (saveGeometricDigitsCode reg.ordinal reg.radix (entry + 3) reg.geometricWords ++ beginGeometricChecksCode reg)

private theorem decodeGeometricBoxCode_length {d : ℕ} (entry : ℕ) (reg : GeometricBoxDriverRegisters d) :
    (decodeGeometricBoxCode entry reg).length = 5 + 13 * reg.geometricWords.length := by
  have h₀ : (beginGeometricOrdinalCode reg).length = 3 := rfl
  have h₁ : (beginGeometricChecksCode reg).length = 2 := rfl
  simp only [decodeGeometricBoxCode, List.length_append, h₀, h₁, saveGeometricDigitsCode_length]
  omega

private theorem throughDecodeGeometricBox {w d : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (reg : GeometricBoxDriverRegisters d) (ordinal B R : ℕ)
    (hOrd : reg.ordinal < -31) (hRad : reg.radix < -31) (hOrdRad : reg.ordinal ≠ reg.radix)
    (hSources : ∀ j ∈ [reg.remainingBoxes, reg.ratio.1, reg.ratio.2], j < -31 ∧ j ≠ reg.ordinal)
    (hRegs : ∀ j ∈ reg.geometricWords.flatMap GeometricCoordinateWords.cells,
      j < -31 ∧ j ≠ reg.ordinal ∧ j ≠ reg.radix ∧ j ≠ reg.checks.sumRegister.1 ∧ j ≠ reg.checks.sumRegister.2)
    (hDistinct : (reg.geometricWords.flatMap GeometricCoordinateWords.cells).Nodup)
    (hSum₀ : reg.checks.sumRegister.1 < -31) (hSum₁ : reg.checks.sumRegister.2 < -31)
    (hSumDistinct : reg.checks.sumRegister.1 ≠ reg.checks.sumRegister.2)
    (hB : 0 < B) (hBFit : B ≤ 2 ^ (w - 1)) (hQFit : ordinal < 2 ^ w)
    (hCounter : s.memory reg.remainingBoxes = BitVec.ofNat w ordinal)
    (hRadix : s.memory reg.radix = BitVec.ofNat w B)
    (hNum : s.memory reg.ratio.1 = BitVec.ofNat w (1 + R))
    (hDen : s.memory reg.ratio.2 = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (decodeGeometricBoxCode s.pc reg)) :
    ∃ used ≤ (5 * B + 9) * reg.geometricWords.length + 5, ∃ t,
      RunsThrough P ω used s t ∧ t.pc = s.pc + 5 + 13 * reg.geometricWords.length ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory reg.checks.sumRegister (0, 1) ∧
      List.Forall₂ (fun u i => t.memory u.digit = BitVec.ofNat w i ∧
        t.memory u.numerator = BitVec.ofNat w ((1 + R) ^ i) ∧ t.memory u.denominator = BitVec.ofNat w (R ^ i))
        reg.geometricWords (geometricDigitList B reg.geometricWords.length ordinal) ∧
      ∀ j : ℤ, (j < -22 ∨ -17 < j) → j ≠ reg.ordinal → j ≠ reg.checks.sumRegister.1 →
        j ≠ reg.checks.sumRegister.2 → j ∉ reg.geometricWords.flatMap GeometricCoordinateWords.cells →
        t.memory j = s.memory j := by
  let decode := saveGeometricDigitsCode reg.ordinal reg.radix (s.pc + 3) reg.geometricWords
  let reset := beginGeometricChecksCode reg
  obtain ⟨hInit, hTail⟩ := (show CodeAt P s.pc (beginGeometricOrdinalCode reg ++ (decode ++ reset)) from hCode).split
  obtain ⟨hDecode, hReset⟩ := hTail.split
  obtain ⟨a, hInitRun, hAPc, hACoin, hOrdinal, hRatio₀, hRatio₁, hAKeep⟩ :=
    throughBeginGeometricOrdinal P ω s reg ordinal R hOrd hSources hCounter hNum hDen hZero hInit
  have hDecode' : CodeAt P a.pc (saveGeometricDigitsCode reg.ordinal reg.radix a.pc reg.geometricWords) := by
    rw [hAPc]
    exact hDecode
  have hRegs' (j : ℤ) (hj : j ∈ reg.geometricWords.flatMap GeometricCoordinateWords.cells) :
      j < -31 ∧ j ≠ reg.ordinal ∧ j ≠ reg.radix := by
    obtain ⟨h₀, h₁, h₂, _, _⟩ := hRegs j hj
    exact ⟨h₀, h₁, h₂⟩
  obtain ⟨n, hn, b, hBRun, hBPc, hBCoin, _, hBDigits, hBKeep⟩ :=
    throughSaveGeometricDigits hw P ω a reg.ordinal reg.radix ordinal B R reg.geometricWords hOrd hRad hOrdRad hRegs'
      hDistinct hBFit hB hQFit hOrdinal ((hAKeep _ hOrdRad.symm (by omega) (by omega)).trans hRadix) hRatio₀ hRatio₁
      ((hAKeep _ (by omega) (by decide) (by decide)).trans hOne)
      (by rwa [hAKeep _ (by omega) (by decide) (by decide)])
      ((hAKeep _ (by omega) (by decide) (by decide)).trans hZero) hDecode'
  have hReset' : CodeAt P b.pc
      (copyRegisterPairCode reg.checks.sumRegister.1 reg.checks.sumRegister.2 (-28) (-15)) := by
    rw [hBPc, hAPc]
    have hInitLen : (beginGeometricOrdinalCode reg).length = 3 := rfl
    simpa only [decode, reset, hInitLen, saveGeometricDigitsCode_length, beginGeometricChecksCode] using hReset
  have hUnchanged (j : ℤ) (hj : j < -22 ∨ -17 < j) (hOrd' : j ≠ reg.ordinal)
      (hNone : j ∉ reg.geometricWords.flatMap GeometricCoordinateWords.cells) : b.memory j = s.memory j := by
    have h22 : j ≠ -22 := by rcases hj with h | h <;> omega
    have h17 : j ≠ -17 := by rcases hj with h | h <;> omega
    have h18 : j ≠ -18 := by rcases hj with h | h <;> omega
    have h19 : j ≠ -19 := by rcases hj with h | h <;> omega
    have h20 : j ≠ -20 := by rcases hj with h | h <;> omega
    have h21 : j ≠ -21 := by rcases hj with h | h <;> omega
    exact (hBKeep j hOrd' h22 h17 h18 h19 hNone).trans (hAKeep j hOrd' h20 h21)
  have hOutside (j : ℤ) (hj : -31 ≤ j) : j ∉ reg.geometricWords.flatMap GeometricCoordinateWords.cells :=
    fun h => by have hBad := (hRegs j h).1; omega
  obtain ⟨t, hResetRun, hTPc, hTCoin, hTSum, hTKeep⟩ :=
    throughInitializeDeepFraction P ω b reg.checks.sumRegister hSumDistinct hSum₀ hSum₁
      ((hUnchanged (-28) (Or.inl (by decide)) (by omega) (hOutside _ (by decide))).trans hZero)
      ((hUnchanged (-15) (Or.inr (by decide)) (by omega) (hOutside _ (by decide))).trans hOne) hReset'
  refine ⟨3 + n + 2, by omega, t, (hInitRun.trans hBRun).trans hResetRun,
    ?_, hTCoin.trans (hBCoin.trans hACoin), hTSum, ?_, ?_⟩
  · rw [hTPc, hBPc, hAPc]
    omega
  · refine List.forall₂_iff_get.2 ⟨hBDigits.length_eq, fun i hi hD => ?_⟩
    let loc := reg.geometricWords.get ⟨i, hi⟩
    have hLoc : loc ∈ reg.geometricWords := List.getElem_mem hi
    have hx := hBDigits.get hi hD
    have keep (j : ℤ) (hj : j ∈ loc.cells) : t.memory j = b.memory j := by
      have wds := hRegs j (List.mem_flatMap.2 ⟨loc, hLoc, hj⟩)
      exact hTKeep j wds.2.2.2.1 wds.2.2.2.2
    exact ⟨(keep loc.digit List.mem_cons_self).trans hx.1, (keep loc.numerator (by simp [GeometricCoordinateWords.cells])).trans hx.2.1,
      (keep loc.denominator (by simp [GeometricCoordinateWords.cells])).trans hx.2.2⟩
  · intro j hj hOrd' hSum' hSum'' hNone
    exact (hTKeep j hSum' hSum'').trans (hUnchanged j hj hOrd' hNone)

private def guestCallMetadataSource {d : ℕ} (reg : GeometricBoxDriverRegisters d) (j : ℤ) : ℤ :=
  if j = -1 then reg.frameBase else if j = -2 then reg.pageSize else if j = -18 then reg.prefixLength
  else if j = -19 then reg.archive else if j = -20 then reg.frameBase else reg.fuel

private def marshalGuestCallMetadataCode {d : ℕ} (reg : GeometricBoxDriverRegisters d) : List Instr :=
  directCopiesCode (-28) (guestCallMetadataSource reg) [-1, -2, -18, -19, -20, -30] ++
    [.add (-21) reg.frameBase reg.prefixLength, .add (-17) (-15) (-15)]

private theorem throughMarshalGuestCallMetadata {w d : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : GeometricBoxDriverRegisters d) (base page length archive fuel : ℕ)
    (hDeep : ∀ j ∈ [reg.frameBase, reg.pageSize, reg.prefixLength, reg.archive, reg.fuel], j < -31)
    (hBase : s.memory reg.frameBase = BitVec.ofNat w base) (hPage : s.memory reg.pageSize = BitVec.ofNat w page)
    (hLength : s.memory reg.prefixLength = BitVec.ofNat w length) (hArchive : s.memory reg.archive = BitVec.ofNat w archive)
    (hFuel : s.memory reg.fuel = BitVec.ofNat w fuel) (hZero : s.memory (-28) = 0)
    (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (marshalGuestCallMetadataCode reg)) :
    ∃ t, RunsThrough P ω 8 s t ∧ t.pc = s.pc + 8 ∧ t.coin = s.coin ∧
      t.memory (-1) = BitVec.ofNat w base ∧ t.memory (-2) = BitVec.ofNat w page ∧
      t.memory (-18) = BitVec.ofInt w (length : ℤ) ∧ t.memory (-19) = BitVec.ofInt w (archive : ℤ) ∧
      t.memory (-20) = BitVec.ofInt w (base : ℤ) ∧ t.memory (-21) = BitVec.ofInt w ((base + length : ℕ) : ℤ) ∧
      t.memory (-30) = BitVec.ofNat w fuel ∧ t.memory (-17) = BitVec.ofNat w 2 ∧
      ∀ j : ℤ, j ∉ [-1, -2, -17, -18, -19, -20, -21, -30] → t.memory j = s.memory j := by
  let cells : List ℤ := [-1, -2, -18, -19, -20, -30]
  obtain ⟨hCopy, hAdd⟩ := (show CodeAt P s.pc
    (directCopiesCode (-28) (guestCallMetadataSource reg) cells ++
      [.add (-21) reg.frameBase reg.prefixLength, .add (-17) (-15) (-15)]) from hCode).split
  have hOutside (j : ℤ) (hj : j < -31) : j ∉ cells := by
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hSrc (j : ℤ) (_ : j ∈ cells) : guestCallMetadataSource reg j ∉ cells := by
    apply hOutside
    apply hDeep
    unfold guestCallMetadataSource
    split_ifs <;> simp
  let mid : ExecutionPoint w := ⟨s.pc + 6, s.coin, fun j =>
    if j ∈ cells then s.memory (guestCallMetadataSource reg j) else s.memory j⟩
  have hMove : RunsThrough P ω 6 s mid := throughDirectCopies P ω s (-28) (guestCallMetadataSource reg) cells
    hZero (by decide) hSrc hCopy
  have hp : P.getD mid.pc Instr.halt = .add (-21) reg.frameBase reg.prefixLength := by
    simpa only [mid, cells, directCopiesCode, List.length_map, List.length_cons, List.length_nil, Nat.add_zero,
      List.getD_cons_zero] using hAdd 0 (by change 0 < 2; decide)
  have hB : mid.memory reg.frameBase = BitVec.ofNat w base := by
    simpa only [mid, if_neg (hOutside reg.frameBase (hDeep reg.frameBase List.mem_cons_self))] using hBase
  have hL : mid.memory reg.prefixLength = BitVec.ofNat w length := by
    simpa only [mid, if_neg (hOutside reg.prefixLength (hDeep reg.prefixLength (by simp)))] using hLength
  let next : ExecutionPoint w := ⟨mid.pc + 1, s.coin, fun j =>
    if j = -21 then BitVec.ofNat w (base + length) else mid.memory j⟩
  have hTail : mid.memory reg.frameBase + mid.memory reg.prefixLength = BitVec.ofNat w (base + length) := by
    rw [hB, hL, BitVec.ofNat_add_ofNat]
  have hRun : RunsThrough P ω 1 mid next := throughMachineStep (by
    simp only [machineStep, hp, hTail, next, mid])
  have hp₂ : P.getD next.pc Instr.halt = .add (-17) (-15) (-15) := by
    simpa only [next, mid, cells, directCopiesCode, List.length_map, List.length_cons, List.length_nil,
      List.getD_cons_succ, List.getD_cons_zero, Nat.add_assoc] using hAdd 1 (by change 1 < 2; decide)
  have hTwo : next.memory (-15) + next.memory (-15) = BitVec.ofNat w 2 := by
    have hFifteen : next.memory (-15) = s.memory (-15) := by
      simp (config := { decide := true }) only [next, mid, cells, List.mem_cons, List.not_mem_nil, or_false, if_false]
    rw [hFifteen, hOne]
    change BitVec.ofNat w 1 + BitVec.ofNat w 1 = BitVec.ofNat w 2
    exact BitVec.ofNat_add_ofNat ..
  let t : ExecutionPoint w := ⟨next.pc + 1, s.coin, fun j =>
    if j = -17 then BitVec.ofNat w 2 else next.memory j⟩
  have hFinal : RunsThrough P ω 1 next t := throughMachineStep (by
    simp only [machineStep, hp₂, hTwo, next, t])
  refine ⟨t, (hMove.trans hRun).trans hFinal, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, next, mid, cells, guestCallMetadataSource, hBase]
  · simp [t, next, mid, cells, guestCallMetadataSource, hPage]
  · simp [t, next, mid, cells, guestCallMetadataSource, hLength]
  · simp [t, next, mid, cells, guestCallMetadataSource, hArchive]
  · simp [t, next, mid, cells, guestCallMetadataSource, hBase]
  · change BitVec.ofNat w (base + length) = BitVec.ofInt w ((base + length : ℕ) : ℤ)
    exact (BitVec.ofInt_natCast w (base + length)).symm
  · simp [t, next, mid, cells, guestCallMetadataSource, hFuel]
  · rfl
  · intro j hj
    have h21 : j ≠ -21 := fun h => hj (by simp [h])
    have h17 : j ≠ -17 := fun h => hj (by simp [h])
    have hCells : j ∉ cells := by
      simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      tauto
    simp only [t, next, mid, if_neg h17, if_neg h21, if_neg hCells]

private def prepareGeometricCallCode {d : ℕ} (reg : GeometricBoxDriverRegisters d) : List Instr :=
  copyRegisterPairCode reg.projectedSum.1 reg.projectedSum.2 (-28) (-15) ++
    (sumPlacedFractionsCode reg.projectedSum reg.projectedKappas ++
    (prepareProfileShiftCode reg.total reg.error reg.projectedSum reg.output.shift ++
    marshalGuestCallMetadataCode reg))

private theorem throughPrepareGeometricCall {w d : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : GeometricBoxDriverRegisters d) (values : List RationalWords)
    (total error frame page inputLength archive fuel : ℕ)
    (hProjected : reg.projectedSum.1 ≠ reg.projectedSum.2)
    (hS₀ : reg.projectedSum.1 < -31) (hS₁ : reg.projectedSum.2 < -31)
    (hTermsDeep : ∀ j ∈ flattenedRegisterPairs reg.projectedKappas,
      j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2)
    (hTerms : List.Forall₂ (fractionRegisterValues s.memory) reg.projectedKappas values)
    (hShiftDistinct : reg.output.shift.1 ≠ reg.output.shift.2)
    (hSepShift : reg.projectedSum.2 ≠ reg.output.shift.1 ∧ reg.projectedSum.2 ≠ reg.output.shift.2)
    (hScalars : ∀ j ∈ [reg.total, reg.error], j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2)
    (hMeta : ∀ j ∈ [reg.frameBase, reg.pageSize, reg.prefixLength, reg.archive, reg.fuel],
      j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2 ∧ j ≠ reg.output.shift.1 ∧ j ≠ reg.output.shift.2)
    (hTotal : s.memory reg.total = BitVec.ofNat w total) (hError : s.memory reg.error = BitVec.ofNat w error)
    (hFrame : s.memory reg.frameBase = BitVec.ofNat w frame) (hPage : s.memory reg.pageSize = BitVec.ofNat w page)
    (hLength : s.memory reg.prefixLength = BitVec.ofNat w inputLength) (hArchive : s.memory reg.archive = BitVec.ofNat w archive)
    (hFuel : s.memory reg.fuel = BitVec.ofNat w fuel) (hZero : s.memory (-28) = 0)
    (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (prepareGeometricCallCode reg)) :
    ∃ t, RunsThrough P ω (15 + 10 * reg.projectedKappas.length) s t ∧
      t.pc = s.pc + (prepareGeometricCallCode reg).length ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory reg.output.shift (profileShiftPair total error (values.foldl addRationalPair (0, 1))) ∧
      t.memory (-1) = BitVec.ofNat w frame ∧ t.memory (-2) = BitVec.ofNat w page ∧
      t.memory (-18) = BitVec.ofInt w (inputLength : ℤ) ∧ t.memory (-19) = BitVec.ofInt w (archive : ℤ) ∧
      t.memory (-20) = BitVec.ofInt w (frame : ℤ) ∧ t.memory (-21) = BitVec.ofInt w ((frame + inputLength : ℕ) : ℤ) ∧
      t.memory (-30) = BitVec.ofNat w fuel ∧ t.memory (-17) = BitVec.ofNat w 2 ∧
      ∀ j : ℤ, (j < -31 ∨ 0 ≤ j ∨ j = -15 ∨ j = -16 ∨ j = -28) →
        j ≠ reg.projectedSum.1 → j ≠ reg.projectedSum.2 → j ≠ reg.output.shift.1 → j ≠ reg.output.shift.2 →
        t.memory j = s.memory j := by
  let zero := copyRegisterPairCode reg.projectedSum.1 reg.projectedSum.2 (-28) (-15)
  let sum := sumPlacedFractionsCode reg.projectedSum reg.projectedKappas
  let shift := prepareProfileShiftCode reg.total reg.error reg.projectedSum reg.output.shift
  let metadataCode := marshalGuestCallMetadataCode reg
  obtain ⟨hZeroCode, hFirst⟩ := (show CodeAt P s.pc (zero ++ (sum ++ (shift ++ metadataCode))) from hCode).split
  obtain ⟨hSumCode, hSecond⟩ := hFirst.split
  obtain ⟨hShiftCode, hMetaCode⟩ := hSecond.split
  have hShiftD₀ := reg.output.stableRegisters reg.output.shift.1 (by simp)
  have hShiftD₁ := reg.output.stableRegisters reg.output.shift.2 (by simp)
  obtain ⟨a, hInit, hAPc, hACoin, hASum, hAKeep⟩ :=
    throughInitializeDeepFraction P ω s reg.projectedSum hProjected hS₀ hS₁ hZero hOne hZeroCode
  have hATerms : List.Forall₂ (fractionRegisterValues a.memory) reg.projectedKappas values := by
    refine List.forall₂_iff_get.2 ⟨hTerms.length_eq, fun i hi hj => ?_⟩
    let r := reg.projectedKappas.get ⟨i, hi⟩
    have hR : r ∈ reg.projectedKappas := List.getElem_mem hi
    have h₀ := hTermsDeep r.1 (List.mem_flatMap.2 ⟨r, hR, List.mem_cons_self⟩)
    have h₁ := hTermsDeep r.2 (List.mem_flatMap.2 ⟨r, hR, by simp⟩)
    have hV := hTerms.get hi hj
    exact ⟨(hAKeep r.1 h₀.2.1 h₀.2.2).trans hV.1, (hAKeep r.2 h₁.2.1 h₁.2.2).trans hV.2⟩
  have hSum' : CodeAt P a.pc sum := by rw [hAPc]; exact hSumCode
  obtain ⟨b, hSumRun, hBPc, hBCoin, hBSum, hBKeep⟩ := throughSumPlacedFractions P ω a reg.projectedSum
    reg.projectedKappas (0, 1) values hProjected hS₀ hS₁ hTermsDeep hASum hATerms
    ((hAKeep _ (by omega) (by omega)).trans hZero) hSum'
  have hZeroLength : zero.length = 2 := rfl
  have hSumLength : sum.length = 10 * reg.projectedKappas.length := sumPlacedFractionsCode_length _ _
  have hShiftLength : shift.length = 5 := rfl
  have hMetaLength : metadataCode.length = 8 := rfl
  have hShift' : CodeAt P b.pc shift := by rw [hBPc, hAPc, ← hZeroLength, ← hSumLength]; exact hShiftCode
  have hStable (j : ℤ) (hj : j < -27 ∨ -20 < j) (h₀ : j ≠ reg.projectedSum.1) (h₁ : j ≠ reg.projectedSum.2) :
      b.memory j = s.memory j := (hBKeep j hj h₀ h₁).trans (hAKeep j h₀ h₁)
  have hD (j : ℤ) (hj : j ∈ [reg.total, reg.error, reg.projectedSum.1, reg.projectedSum.2, reg.output.shift.1,
      reg.output.shift.2]) : j < -31 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hScalars _ (by simp)).1
    · exact (hScalars _ (by simp)).1
    · exact hS₀
    · exact hS₁
    · exact hShiftD₀.1
    · exact hShiftD₁.1
  have hhT := hScalars reg.total List.mem_cons_self
  have hhE := hScalars reg.error (by simp)
  obtain ⟨c, hShiftRun, hCPc, hCCoin, hShift, hCKeep⟩ := throughPrepareProfileShift P ω b reg.total reg.error
    reg.projectedSum reg.output.shift total error (values.foldl addRationalPair (0, 1)) hD hShiftDistinct hSepShift
      ((hStable _ (Or.inl (by omega)) hhT.2.1 hhT.2.2).trans hTotal)
      ((hStable _ (Or.inl (by omega)) hhE.2.1 hhE.2.2).trans hError) hBSum
      ((hStable _ (Or.inl (by decide)) (by omega) (by omega)).trans hZero) hShift'
  have hMeta' : CodeAt P c.pc metadataCode := by
    rw [hCPc, hBPc, hAPc, ← hZeroLength, ← hSumLength, ← hShiftLength]
    exact hMetaCode
  have hCSource (j : ℤ) (hj : j ∈ [reg.frameBase, reg.pageSize, reg.prefixLength, reg.archive, reg.fuel]) :
      c.memory j = s.memory j := by
    obtain ⟨hlo, h₀, h₁, h₂, h₃⟩ := hMeta j hj
    exact (hCKeep j h₂ h₃ (by omega) (by omega) (by omega)).trans (hStable j (Or.inl (by omega)) h₀ h₁)
  have hCZero : c.memory (-28) = 0 :=
    (hCKeep _ (by have h := hShiftD₀.1; omega) (by have h := hShiftD₁.1; omega)
      (by decide) (by decide) (by decide)).trans ((hStable _ (Or.inl (by decide)) (by omega) (by omega)).trans hZero)
  have hCOne : c.memory (-15) = BitVec.ofInt w 1 :=
    (hCKeep _ (by have h := hShiftD₀.1; omega) (by have h := hShiftD₁.1; omega)
      (by decide) (by decide) (by decide)).trans ((hStable _ (Or.inr (by decide)) (by omega) (by omega)).trans hOne)
  obtain ⟨t, hMetaRun, hTPc, hTCoin, hBase, hPower, hLen, hStored, hCopied, hNew, hf, hTwo, hMem⟩ := throughMarshalGuestCallMetadata P ω c
    reg frame page inputLength archive fuel (fun j hj => (hMeta j hj).1)
    ((hCSource _ (by simp)).trans hFrame) ((hCSource _ (by simp)).trans hPage)
    ((hCSource _ (by simp)).trans hLength) ((hCSource _ (by simp)).trans hArchive)
    ((hCSource _ (by simp)).trans hFuel) hCZero hCOne hMeta'
  have hNoMeta (j : ℤ) (hj : j < -31 ∨ 0 ≤ j ∨ j = -15 ∨ j = -16 ∨ j = -28) :
      j ∉ ([-1, -2, -17, -18, -19, -20, -21, -30] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ⟨t, ?_, ?_, hTCoin.trans (hCCoin.trans (hBCoin.trans hACoin)), ?_,
    hBase, hPower, hLen, hStored, hCopied, hNew, hf, hTwo, ?_⟩
  · rw [show 15 + 10 * reg.projectedKappas.length = 2 + 10 * reg.projectedKappas.length + 5 + 8 by omega]
    exact ((hInit.trans hSumRun).trans hShiftRun).trans hMetaRun
  · rw [hTPc, hCPc, hBPc, hAPc]
    change _ = s.pc + (zero ++ (sum ++ (shift ++ metadataCode))).length
    simp only [List.length_append, hZeroLength, hSumLength, hShiftLength, hMetaLength]
    omega
  · exact ⟨(hMem _ (hNoMeta _ (Or.inl hShiftD₀.1))).trans hShift.1,
      (hMem _ (hNoMeta _ (Or.inl hShiftD₁.1))).trans hShift.2⟩
  · intro j hj h₀ h₁ h₂ h₃
    have hSafe : j < -27 ∨ -20 < j := by
      rcases hj with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    exact (hMem j (hNoMeta j hj)).trans
      ((hCKeep j h₂ h₃ (by rcases hSafe with h | h <;> omega)
        (by rcases hSafe with h | h <;> omega) (by rcases hSafe with h | h <;> omega)).trans (hStable j hSafe h₀ h₁))

private noncomputable def geometricBoxLoopSections {d m : ℕ} (entry exit : ℕ) (guest : List Instr)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) : List (List Instr) := by
  let decode := decodeGeometricBoxCode (entry + 1) reg
  let testLength := (verifyGeometricBoxCode 0 reg.checks).length
  let accepted := entry + 1 + decode.length + testLength
  let setup := prepareGeometricCallCode reg
  let prepare := materializeGuestCallCode (accepted + setup.length) reg.inputSuffix (guest.flatMap instructionAddresses)
  let guestEntry := accepted + setup.length + prepare.length
  let ret := guestEntry + 16 * (guest.length + 1)
  let outputEntry := ret + (coinPaddingAfterGuestCode ret 0).length
  let outputLength := (appendGuestOutputCode outputEntry 0 embedding reg.output).length
  let processed := outputEntry + outputLength
  let footer := processed + 1
  exact [[.bltz reg.remainingBoxes exit], decode, verifyGeometricBoxCode footer reg.checks,
    setup, prepare, guestProgramCode guestEntry ret guest, coinPaddingAfterGuestCode ret outputEntry,
    appendGuestOutputCode outputEntry processed embedding reg.output,
    [.sub reg.frameBase reg.frameBase reg.pageSize], decrementAndRepeatCode reg.remainingBoxes entry]

private noncomputable def geometricBoxLoopCode {d m : ℕ} (entry exit : ℕ) (guest : List Instr)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) : List Instr :=
  (geometricBoxLoopSections entry exit guest embedding reg).flatten

private theorem throughGeometricGuestAndAppend {v w d m base archive : ℕ} (hv : 0 < v) (hvw : v < w) (hd : 0 < d)
    (guest front rear : List Instr) (ω : Coins) (s : ExecutionPoint w) (returned exit : ℕ)
    (input suffix sources : List ℤ) (reg : ProfileOutputRegisters d) (e : Fin (d + 1) ↪ Fin m)
    (first fuel exponent : ℕ) (shift : RationalWords) (final : ℤ → BitVec v)
    (hMaterialize : CodeAt (front ++ guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest ++ rear)
      s.pc (materializeGuestCallCode s.pc sources (guest.flatMap instructionAddresses)))
    (hEnter : s.pc + (materializeGuestCallCode s.pc sources (guest.flatMap instructionAddresses)).length = front.length)
    (hPadding : CodeAt (front ++ guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest ++ rear)
      (front.length + 16 * (guest.length + 1)) (coinPaddingAfterGuestCode (front.length + 16 * (guest.length + 1)) returned))
    (hAppend : CodeAt (front ++ guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest ++ rear)
      returned (appendGuestOutputCode returned exit e reg))
    (hBoundary : base + 2 ^ v ≤ 2 ^ (w - 1)) (hDisjoint : archive + input.length ≤ base)
    (hCapacity : (input ++ suffix).length ≤ 2 ^ (v - 1))
    (hWords : ∀ a ∈ input ++ suffix, 0 ≤ a ∧ a < (2 : ℤ) ^ v)
    (hSuffixLen : sources.length = suffix.length)
    (hSource : ∀ j ∈ sources, j < -14 ∧ j ≠ -21)
    (hPrefix : ∀ i < input.length, s.memory ((archive : ℤ) + i) = BitVec.ofInt w (input.getD i 0))
    (hSuffix : ∀ i < sources.length, s.memory (sources.getD i 0) = BitVec.ofInt w (suffix.getD i 0))
    (hFresh : ∀ (i : ℕ), i < 2 ^ v → s.memory ((base : ℤ) + i) = 0)
    (hBase : s.memory (-1) = BitVec.ofNat w base) (hMod : s.memory (-2) = BitVec.ofNat w (2 ^ v))
    (hCopySrc : s.memory (-19) = BitVec.ofInt w (archive : ℤ)) (hCopyDst : s.memory (-20) = BitVec.ofInt w (base : ℤ))
    (hCopyLen : s.memory (-18) = BitVec.ofInt w (input.length : ℤ))
    (hTailPtr : s.memory (-21) = BitVec.ofInt w ((base + input.length : ℕ) : ℤ))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hTwo : s.memory (-17) = BitVec.ofNat w 2)
    (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0)
    (hRun : exec guest (fun i => ω (i + s.coin)) fuel 0 0 (loadWords v (input ++ suffix)) = some final)
    (hWidths : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (hFuel : fuel ≤ 2 ^ (w - 1)) (hLimit : s.memory (-30) = BitVec.ofNat w fuel)
    (hGuestSize : 2 * (outCount final * d) + 2 ≤ 2 ^ (v - 1))
    (hSeparate : outputRowStart m (first + outCount final) ≤ base + 1)
    (hArith : exponent + v * d ≤ w - 1)
    (hShiftSize : shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent) (hShiftDen : 0 < shift.2)
    (hDest : s.memory reg.pointer = BitVec.ofInt w (outputRowStart m first : ℤ))
    (hShift₀ : s.memory reg.shift.1 = BitVec.ofNat w shift.1)
    (hShift₁ : s.memory reg.shift.2 = BitVec.ofNat w shift.2)
    (hRegisterSafe : ∀ j ∈ [reg.pointer, reg.shift.1, reg.shift.2],
      ∀ a ∈ guest.flatMap instructionAddresses, j ≠ guestLiteralCell a) :
    let P := front ++ guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest ++ rear
    ∃ steps ≤ 7 * input.length + 4 + 2 * suffix.length + (prepareGuestFrameCode (guest.flatMap instructionAddresses)).length +
      20 * fuel + 3 + ((5 + 24 * d + 4 * m) * outCount final + 4), ∃ out,
      RunsThrough P ω steps s ⟨exit, s.coin + fuel, out⟩ ∧
      out reg.pointer = BitVec.ofInt w (outputRowStart m (first + outCount final) : ℤ) ∧
      (∀ r < outCount final, outRatVec m out (first + r) = restoredWordProfile e shift (guestProfileWordPair final r)) ∧
      (∀ j : ℤ, 0 ≤ j → j < base → (j < (outputRowStart m first : ℤ) ∨
        (outputRowStart m (first + outCount final) : ℤ) ≤ j) → out j = s.memory j) ∧
      out (-15) = BitVec.ofInt w 1 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      (∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
        j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) →
        (∀ a ∈ guest.flatMap instructionAddresses, j ≠ guestLiteralCell a) → out j = s.memory j) := by
  let ret := front.length + 16 * (guest.length + 1)
  let P := front ++ guestProgramCode front.length ret guest ++ rear
  obtain ⟨u, hPrep, hUpc, hUcoin, hHeader, hMem, hKeep₀, hKeep₁⟩ :=
    throughMaterializeGuestCall hv hvw P ω s input suffix sources (guest.flatMap instructionAddresses)
      hMaterialize hBoundary hDisjoint hCapacity hWords hSuffixLen hSource hPrefix hSuffix hFresh hBase hMod
      hCopySrc hCopyDst hCopyLen hTailPtr hOne hTwo hZero hJump
  have hRetain (j : ℤ) (hj : -31 ≤ j) (hl : j < -14) (hne : j ≠ -21) : u.memory j = s.memory j :=
    hKeep₁ j hl hne (fun a _ h => by have ha := guestLiteralCell_bound a; omega)
  have hSaved (j : ℤ) (hj : j ∈ [reg.pointer, reg.shift.1, reg.shift.2]) : u.memory j = s.memory j := by
    have hd' : j < -31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact reg.pointerDeep
      · exact (reg.stableRegisters reg.shift.1 (by simp)).1
      · exact (reg.stableRegisters reg.shift.2 (by simp)).1
    exact hKeep₁ j (by omega) (by omega) (hRegisterSafe j hj)
  obtain ⟨steps, hSteps, out, hRun', hPointer, hRows, hKeep₂, hOutOne, hOutZero, hOutJump, hDeep⟩ :=
    runAndAppendPreparedGuest hv hvw hd hBoundary guest front rear ω ret returned exit (input ++ suffix) _
      fuel s u final e reg first exponent shift hPrep (hUpc.trans hEnter) hUcoin hHeader hMem hRun hWidths hFuel
      ((hRetain (-30) (by decide) (by decide) (by decide)).trans hLimit)
      ((hRetain (-28) (by decide) (by decide) (by decide)).trans hZero)
      (by rwa [hRetain (-16) (by decide) (by decide) (by decide)]) hPadding hAppend hGuestSize hSeparate hArith
      hShiftSize hShiftDen ((hSaved _ (by simp)).trans hDest) ((hSaved _ (by simp)).trans hShift₀)
      ((hSaved _ (by simp)).trans hShift₁)
  exact ⟨steps, hSteps, out, hRun', hPointer, hRows,
    fun j h₀ hb hr => (hKeep₂ j h₀ hb hr).trans (hKeep₀ j h₀ hb), hOutOne, hOutZero, hOutJump,
    fun j hd' h₀ h₁ h₂ h₃ h₄ h₅ => (hDeep j hd' h₀ h₁ h₂ h₃ h₄).trans (hKeep₁ j (by omega) (by omega) h₅)⟩

private structure DriverFrameMemory {w m : ℕ} (memory : ℤ → BitVec w) (page base : ℕ)
    (input : List ℤ) (rows : List (Fin m → ℝ)) : Prop where
  archived : ∀ i < input.length, memory ((page : ℤ) + i) = BitVec.ofInt w (input.getD i 0)
  unused : ∀ j : ℤ, (2 * page : ℕ) ≤ j → j < (base + page : ℕ) → memory j = 0
  decoded : ∀ i (hi : i < rows.length), outRatVec m memory i = rows[i]

private theorem DriverFrameMemory.copyAtSameFrame {w m page base : ℕ} {memory next : ℤ → BitVec w}
    {input : List ℤ} {rows : List (Fin m → ℝ)} (h : DriverFrameMemory memory page base input rows)
    (hKeep : ∀ j : ℤ, 0 ≤ j → next j = memory j) : DriverFrameMemory next page base input rows := by
  refine ⟨fun i hi => (hKeep _ (by positivity)).trans (h.archived i hi), ?_, ?_⟩
  · intro j h₀ h₁
    exact (hKeep j (by omega)).trans (h.unused j h₀ h₁)
  · intro i hi
    exact (outRatVec_of_unchanged_prefix hi (fun j hj _ => hKeep j hj)).trans (h.decoded i hi)

private theorem DriverFrameMemory.advance {w m page base : ℕ} {memory next : ℤ → BitVec w}
    {input : List ℤ} {rows extra : List (Fin m → ℝ)} (h : DriverFrameMemory memory page base input rows)
    (hInput : page + input.length ≤ base) (hFit : outputRowStart m (rows.length + extra.length) ≤ page)
    (hPage : 0 < page) (hBase : page ≤ base)
    (hKeep : ∀ j : ℤ, 0 ≤ j → j < base → (j < (outputRowStart m rows.length : ℤ) ∨
      (outputRowStart m (rows.length + extra.length) : ℤ) ≤ j) → next j = memory j)
    (hWrite : ∀ i (hi : i < extra.length), outRatVec m next (rows.length + i) = extra[i]) :
    DriverFrameMemory next page (base - page) input (rows ++ extra) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (hKeep _ (by positivity) (by omega) (Or.inr (by omega))).trans (h.archived i hi)
  · intro j h₀ h₁
    exact (hKeep j (by omega) (by omega) (Or.inr (by omega))).trans (h.unused j h₀ (by omega))
  · intro i hi
    by_cases hp : i < rows.length
    · rw [List.getElem_append_left hp]
      exact (outRatVec_of_unchanged_prefix hp (fun j hj hj' => hKeep j hj
        (by have hPrev := (outputRowStart_mono m) (Nat.le_add_right rows.length extra.length); omega) (Or.inl hj'))).trans
        (h.decoded i hp)
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - rows.length < extra.length := by rw [List.length_append] at hi; omega
      simpa only [show rows.length + (i - rows.length) = i by omega] using hWrite (i - rows.length) hi'

private theorem nextGuestFrameWord {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (frame page : ℤ) (base size : ℕ) (hSize : size ≤ base)
    (hBase : s.memory frame = BitVec.ofNat w base) (hPage : s.memory page = BitVec.ofNat w size)
    (hCode : P.getD s.pc Instr.halt = .sub frame frame page) :
    RunsThrough P ω 1 s ⟨s.pc + 1, s.coin, fun j =>
      if j = frame then BitVec.ofNat w (base - size) else s.memory j⟩ := by
  have hSub : s.memory frame - s.memory page = BitVec.ofNat w (base - size) := by
    rw [hBase, hPage, ← BitVec.ofInt_natCast w base, ← BitVec.ofInt_natCast w size, word_sub,
      ← Int.ofNat_sub hSize, BitVec.ofInt_natCast]
  exact throughMachineStep (by simp only [machineStep, hCode, hSub])

private theorem codeAtSection {P : List Instr} {entry : ℕ} {sections : List (List Instr)}
    (h : CodeAt P entry sections.flatten) (i : ℕ) (hi : i < sections.length) :
    CodeAt P (entry + (sections.take i).flatten.length) sections[i] := by
  have hc : CodeAt P entry ((sections.take i).flatten ++ (sections.drop i).flatten) := by
    rw [← List.flatten_append, List.take_append_drop]
    exact h
  have hd := hc.split.2
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons] at hd
  exact hd.split.1

private theorem flattenSectionSplit (sections : List (List Instr)) (i : ℕ) (hi : i < sections.length) :
    sections.flatten = (sections.take i).flatten ++ (sections[i] ++ (sections.drop (i + 1)).flatten) := by
  calc
    _ = ((sections.take i) ++ sections.drop i).flatten := by rw [List.take_append_drop]
    _ = _ := by rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons]

private theorem verifyGeometricBoxCode_length_eq (I J : ℕ) (layout : GeometricBoxChecks) :
    (verifyGeometricBoxCode I layout).length = (verifyGeometricBoxCode J layout).length := by
  have hc (p : ℕ) : (compareScaledFractionsCode p layout.scaleRegister layout.totalRegister layout.sumRegister).length = 10 := rfl
  simp only [verifyGeometricBoxCode, List.length_append, verifyNaturalWordOrderCode_length, verifyScaledFractionsCode_length, hc]

private theorem length_flatMap_le_uniform {α β : Type} (rows : List α) (f : α → List β) (bound : ℕ)
    (h : ∀ row ∈ rows, (f row).length ≤ bound) : (rows.flatMap f).length ≤ rows.length * bound := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h _ List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))).trans_eq (Nat.add_comm _ _)

private theorem geometricOrderRegisters_length_le {k : ℕ} (coordinates : Fin k → GeometricCoordinateWords) :
    (geometricOrderRegisters coordinates).length ≤ k * k := by
  unfold geometricOrderRegisters
  simpa only [List.length_finRange] using length_flatMap_le_uniform (List.finRange k)
    (fun i => (List.finRange k).flatMap fun j => if i ≤ j then [((coordinates i).digit, (coordinates j).digit)] else [])
    k (fun i _ => by
      simpa only [List.length_finRange, Nat.mul_one] using length_flatMap_le_uniform (List.finRange k)
        (fun j => if i ≤ j then [((coordinates i).digit, (coordinates j).digit)] else [])
        1 (fun j _ => by split_ifs <;> simp))

private theorem geometricCoordinateChecksCodeLength {k m : ℕ} (e : Fin k → Fin m)
    (coordinates : Fin k → GeometricCoordinateWords) (targets : Fin m → ℤ × ℤ) (total sum : ℤ × ℤ)
    (scale : ℤ) (reject : ℕ) :
    (verifyGeometricBoxCode reject (geometricCoordinateChecks e coordinates targets total sum scale)).length ≤
      2 * (k * k) + 20 * k + 10 := by
  have hc : (compareScaledFractionsCode reject scale total sum).length = 10 := rfl
  have ho := geometricOrderRegisters_length_le coordinates
  simp only [verifyGeometricBoxCode, geometricCoordinateChecks, List.length_append, verifyNaturalWordOrderCode_length,
    verifyScaledFractionsCode_length, sumPlacedFractionsCode_length, List.length_ofFn, hc]
  omega

private theorem appendGuestOutputCode_length_eq {d m : ℕ} (entry exit entry' exit' : ℕ)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : ProfileOutputRegisters d) :
    (appendGuestOutputCode entry exit embedding reg).length =
      (appendGuestOutputCode entry' exit' embedding reg).length := by
  simp only [appendGuestOutputCode, appendRestoredProfilesCode, List.length_append, List.length_cons, List.length_nil,
    appendRestoredProfileRowCode_length, decrementAndRepeatCode]

private theorem materializeGuestCallCode_length (entry : ℕ) (sources literals : List ℤ) :
    (materializeGuestCallCode entry sources literals).length = 10 + 2 * sources.length + (prepareGuestFrameCode literals).length := by
  have h : (copyStoredArrayCode entry (entry + 10)).length = 10 := rfl
  simp only [materializeGuestCallCode, List.length_append, h, writeIndirectWordsCode_length, Nat.add_assoc]

private theorem geometricBoxLoopCode_length_eq {d m : ℕ} (entry exit entry' exit' : ℕ) (guest : List Instr)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) :
    (geometricBoxLoopCode entry exit guest embedding reg).length =
      (geometricBoxLoopCode entry' exit' guest embedding reg).length := by
  have ht (r : ℕ) : (verifyGeometricBoxCode r reg.checks).length = (verifyGeometricBoxCode 0 reg.checks).length :=
    verifyGeometricBoxCode_length_eq r 0 reg.checks
  have ha (i j : ℕ) : (appendGuestOutputCode i j embedding reg.output).length =
      (appendGuestOutputCode 0 0 embedding reg.output).length := appendGuestOutputCode_length_eq i j 0 0 embedding reg.output
  have hp (i j : ℕ) : (coinPaddingAfterGuestCode i j).length = 6 := rfl
  have hdec (i : ℕ) : (decrementAndRepeatCode reg.remainingBoxes i).length = 2 := rfl
  simp only [geometricBoxLoopCode, geometricBoxLoopSections, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil, List.length_cons, decodeGeometricBoxCode_length, ht, materializeGuestCallCode_length,
    guestProgramCode_length, hp, ha, hdec]

private theorem geometricBoxLoopGuestSection {d m : ℕ} (entry exit : ℕ) (guest : List Instr)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) :
    let blocks := geometricBoxLoopSections entry exit guest embedding reg
    let actual := entry + (blocks.take 5).flatten.length
    ∃ hi : 5 < blocks.length, blocks[5]'hi = guestProgramCode actual (actual + 16 * (guest.length + 1)) guest := by
  let blocks := geometricBoxLoopSections entry exit guest embedding reg
  have hi : 5 < blocks.length := by change 5 < 10; decide
  let actual := entry + (blocks.take 5).flatten.length
  refine ⟨hi, ?_⟩
  let decode := decodeGeometricBoxCode (entry + 1) reg
  let accepted := entry + 1 + decode.length + (verifyGeometricBoxCode 0 reg.checks).length
  let setup := prepareGeometricCallCode reg
  let prepare := materializeGuestCallCode (accepted + setup.length) reg.inputSuffix (guest.flatMap instructionAddresses)
  let planned := accepted + setup.length + prepare.length
  change guestProgramCode planned (planned + 16 * (guest.length + 1)) guest =
    guestProgramCode actual (actual + 16 * (guest.length + 1)) guest
  have hh : planned = actual := by
    have hLen (i : ℕ) : (verifyGeometricBoxCode i reg.checks).length = (verifyGeometricBoxCode 0 reg.checks).length :=
      verifyGeometricBoxCode_length_eq _ _ _
    simp only [planned, accepted, actual, decode, setup, prepare, blocks, geometricBoxLoopSections, List.take_succ_cons,
      List.take_zero, List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero, hLen]
    omega
  rw [hh]

private theorem geometricBoxLoopGuestSplit {d m : ℕ} (outerFront outerRear guest : List Instr) (exit : ℕ)
    (embedding : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) :
    let blocks := geometricBoxLoopSections outerFront.length exit guest embedding reg
    let front := outerFront ++ (blocks.take 5).flatten
    let rear := (blocks.drop 6).flatten ++ outerRear
    let ret := front.length + 16 * (guest.length + 1)
    outerFront ++ geometricBoxLoopCode outerFront.length exit guest embedding reg ++ outerRear =
      front ++ guestProgramCode front.length ret guest ++ rear := by
  let blocks := geometricBoxLoopSections outerFront.length exit guest embedding reg
  let front := outerFront ++ (blocks.take 5).flatten
  let rear := (blocks.drop 6).flatten ++ outerRear
  have hFront : front.length = outerFront.length + (blocks.take 5).flatten.length := List.length_append
  obtain ⟨h, hp⟩ := geometricBoxLoopGuestSection outerFront.length exit guest embedding reg
  have hh : 5 < blocks.length := h
  have hGuest : blocks[5]'hh = guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest := by
    simpa only [blocks, hFront] using hp
  change outerFront ++ blocks.flatten ++ outerRear =
    front ++ guestProgramCode front.length (front.length + 16 * (guest.length + 1)) guest ++ rear
  rw [flattenSectionSplit blocks 5 hh, hGuest]
  simp only [front, rear, List.append_assoc]

private def initializeEmbeddingCountCode {d : ℕ} (reg : GeometricBoxDriverRegisters d) : List Instr :=
  powerByFixedExponentCode reg.remainingBoxes reg.radix (d + 1) ++ [.sub reg.remainingBoxes reg.remainingBoxes (-15)]

private theorem geometricBoxLoopAddresses {d m : ℕ} (outerFront outerRear guest : List Instr) (exit : ℕ)
    (e : Fin (d + 1) ↪ Fin m) (reg : GeometricBoxDriverRegisters d) :
    let entry := outerFront.length
    let P := outerFront ++ geometricBoxLoopCode entry exit guest e reg ++ outerRear
    let decode := decodeGeometricBoxCode (entry + 1) reg
    let afterDecode := entry + 1 + decode.length
    let accepted := afterDecode + (verifyGeometricBoxCode 0 reg.checks).length
    let setup := prepareGeometricCallCode reg
    let afterSetup := accepted + setup.length
    let prepare := materializeGuestCallCode afterSetup reg.inputSuffix (guest.flatMap instructionAddresses)
    let guestStart := afterSetup + prepare.length
    let ret := guestStart + 16 * (guest.length + 1)
    let returned := ret + (coinPaddingAfterGuestCode ret 0).length
    let processed := returned + (appendGuestOutputCode returned 0 e reg.output).length
    let footer := processed + 1
    let blocks := geometricBoxLoopSections entry exit guest e reg
    let front := outerFront ++ (blocks.take 5).flatten
    P.getD entry Instr.halt = .bltz reg.remainingBoxes exit ∧
      CodeAt P (entry + 1) decode ∧
      CodeAt P afterDecode (verifyGeometricBoxCode footer reg.checks) ∧
      CodeAt P accepted setup ∧
      CodeAt P afterSetup prepare ∧ front.length = guestStart ∧
      CodeAt P ret (coinPaddingAfterGuestCode ret returned) ∧
      CodeAt P returned (appendGuestOutputCode returned processed e reg.output) ∧
      P.getD processed Instr.halt = .sub reg.frameBase reg.frameBase reg.pageSize ∧
      CodeAt P footer (decrementAndRepeatCode reg.remainingBoxes entry) := by
  let entry := outerFront.length
  let P := outerFront ++ geometricBoxLoopCode entry exit guest e reg ++ outerRear
  let decode := decodeGeometricBoxCode (entry + 1) reg
  let afterDecode := entry + 1 + decode.length
  let accepted := afterDecode + (verifyGeometricBoxCode 0 reg.checks).length
  let setup := prepareGeometricCallCode reg
  let afterSetup := accepted + setup.length
  let prepare := materializeGuestCallCode afterSetup reg.inputSuffix (guest.flatMap instructionAddresses)
  let guestStart := afterSetup + prepare.length
  let ret := guestStart + 16 * (guest.length + 1)
  let returned := ret + (coinPaddingAfterGuestCode ret 0).length
  let processed := returned + (appendGuestOutputCode returned 0 e reg.output).length
  let footer := processed + 1
  let blocks := geometricBoxLoopSections entry exit guest e reg
  let front := outerFront ++ (blocks.take 5).flatten
  let guard := [Instr.bltz reg.remainingBoxes exit]
  let test := verifyGeometricBoxCode footer reg.checks
  let payload := guestProgramCode guestStart ret guest
  let pad := coinPaddingAfterGuestCode ret returned
  let append := appendGuestOutputCode returned processed e reg.output
  let move := [Instr.sub reg.frameBase reg.frameBase reg.pageSize]
  let endLoop := decrementAndRepeatCode reg.remainingBoxes entry
  have hTest : test.length = (verifyGeometricBoxCode 0 reg.checks).length :=
    verifyGeometricBoxCode_length_eq _ _ _
  have hPad : pad.length = (coinPaddingAfterGuestCode ret 0).length := rfl
  have hAppend : append.length = (appendGuestOutputCode returned 0 e reg.output).length :=
    appendGuestOutputCode_length_eq _ _ _ _ _ _
  have hGuest : payload.length = 16 * (guest.length + 1) := guestProgramCode_length _ _ _
  have hGuard : guard.length = 1 := rfl
  have hMove : move.length = 1 := rfl
  have hCode : CodeAt P entry
      (guard ++ (decode ++ (test ++ (setup ++ (prepare ++ (payload ++ (pad ++ (append ++ (move ++ endLoop))))))))) := by
    have h := codeAtMiddle outerFront (geometricBoxLoopCode entry exit guest e reg) outerRear
    simpa only [geometricBoxLoopCode, geometricBoxLoopSections, List.flatten_cons, List.flatten_nil, List.append_nil,
      P, entry, guard, decode, test, setup, prepare, payload, pad, append, move, endLoop, footer, processed, returned,
      ret, guestStart, afterSetup, accepted, afterDecode] using h
  obtain ⟨hGuardCode, hTail⟩ := hCode.split
  obtain ⟨hDecodeCode, hTail⟩ := hTail.split
  obtain ⟨hTestCode, hTail⟩ := hTail.split
  obtain ⟨hSetupCode, hTail⟩ := hTail.split
  obtain ⟨hPrepareCode, hTail⟩ := hTail.split
  obtain ⟨_, hTail⟩ := hTail.split
  obtain ⟨hPadCode, hTail⟩ := hTail.split
  obtain ⟨hAppendCode, hTail⟩ := hTail.split
  obtain ⟨hMoveCode, hEndCode⟩ := hTail.split
  have hFront : front.length = guestStart := by
    change (outerFront ++ (blocks.take 5).flatten).length = guestStart
    rw [List.length_append]
    change entry + (blocks.take 5).flatten.length = guestStart
    have hb : (blocks.take 5).flatten = guard ++ (decode ++ (test ++ (setup ++ prepare))) := by
      simp only [blocks, geometricBoxLoopSections, List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil,
        List.append_nil, entry, guard, decode, test, setup, prepare, footer, processed, returned, ret, guestStart,
        afterSetup, accepted, afterDecode]
    rw [hb]
    simp only [guestStart, afterSetup, accepted, afterDecode, List.length_append, hGuard, hTest]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hFront, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, guard, List.getD_cons_zero] using hGuardCode 0 Nat.zero_lt_one
  · simpa only [hGuard] using hDecodeCode
  · simpa only [afterDecode, hGuard] using hTestCode
  · simpa only [accepted, afterDecode, hGuard, hTest] using hSetupCode
  · simpa only [afterSetup, accepted, afterDecode, hGuard, hTest] using hPrepareCode
  · simpa only [ret, guestStart, afterSetup, accepted, afterDecode, hGuard, hTest, hGuest] using hPadCode
  · simpa only [returned, ret, guestStart, afterSetup, accepted, afterDecode, hGuard, hTest, hGuest, hPad] using hAppendCode
  · simpa only [processed, returned, ret, guestStart, afterSetup, accepted, afterDecode, hGuard, hTest, hGuest, hPad, hAppend,
      Nat.add_zero, move, List.getD_cons_zero] using hMoveCode 0 Nat.zero_lt_one
  · simpa only [footer, processed, returned, ret, guestStart, afterSetup, accepted, afterDecode, hGuard, hTest, hGuest, hPad,
      hAppend, hMove] using hEndCode

private theorem throughInitializeEmbeddingCount {w d : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : GeometricBoxDriverRegisters d) (B : ℕ)
    (hDistinct : reg.remainingBoxes ≠ reg.radix) (hReg : reg.remainingBoxes ≠ -15)
    (hB : s.memory reg.radix = BitVec.ofNat w B) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (initializeEmbeddingCountCode reg)) :
    ∃ t, RunsThrough P ω (d + 3) s t ∧ t.pc = s.pc + (initializeEmbeddingCountCode reg).length ∧ t.coin = s.coin ∧
      t.memory reg.remainingBoxes = BitVec.ofInt w ((B ^ (d + 1) : ℕ) - (1 : ℤ)) ∧
      ∀ j : ℤ, j ≠ reg.remainingBoxes → t.memory j = s.memory j := by
  obtain ⟨hPow, hSub⟩ := (show CodeAt P s.pc
    (powerByFixedExponentCode reg.remainingBoxes reg.radix (d + 1) ++ [.sub reg.remainingBoxes reg.remainingBoxes (-15)])
      from hCode).split
  obtain ⟨mid, hRun, hPc, hCoin, hCount, hKeep⟩ := throughPowerByFixedExponent P ω s reg.remainingBoxes reg.radix
    hDistinct (d + 1) B hB hPow
  have hp : P.getD mid.pc Instr.halt = .sub reg.remainingBoxes reg.remainingBoxes (-15) := by
    rw [hPc]
    simpa only [powerByFixedExponentCode, List.length_cons, List.length_replicate, List.getD_cons_zero, Nat.add_zero,
      Nat.add_assoc, Nat.add_comm 1 (d + 1)] using hSub 0 Nat.zero_lt_one
  let t : ExecutionPoint w := ⟨mid.pc + 1, mid.coin, fun j => if j = reg.remainingBoxes then
    BitVec.ofInt w ((B ^ (d + 1) : ℕ) - (1 : ℤ)) else mid.memory j⟩
  have hEnd : RunsThrough P ω 1 mid t := by
    apply throughMachineStep
    have h1 := (hKeep (-15) hReg.symm).trans hOne
    simp only [machineStep, hp, h1, hCount, ← BitVec.ofInt_natCast, word_sub, t]
  refine ⟨t, ?_, ?_, hCoin, ?_, ?_⟩
  · simpa only [Nat.add_assoc, Nat.add_comm 1 (d + 1), Nat.add_left_comm] using hRun.trans hEnd
  · simp only [t, hPc, initializeEmbeddingCountCode, List.length_append, powerByFixedExponentCode,
      List.length_cons, List.length_replicate, List.length_nil, Nat.zero_add]
    omega
  · simp [t]
  · intro j hj
    simp only [t, if_neg hj]
    exact hKeep _ hj

private abbrev ActiveEmbedding (m : ℕ) := Σ d : {k : Fin m // 0 < k.val}, Fin (d.val.val + 1) ↪ Fin m

private noncomputable def activeEmbeddings (m : ℕ) : List (ActiveEmbedding m) := by
  classical
  exact (Finset.univ : Finset (ActiveEmbedding m)).toList

private def rawGeometricBoxOfOrdinal {m B : ℕ} (hB : 0 < B) (e : ActiveEmbedding m)
    (ordinal : Fin (B ^ (e.1.val.val + 1))) : RawGeometricBoxChoice m B :=
  ⟨e.1.val, e.2, digitsOfOrdinal hB ordinal⟩

private theorem rawGeometricBoxOfOrdinal_injective {m B : ℕ} (hB : 1 < B) (e : ActiveEmbedding m) :
    Function.Injective (rawGeometricBoxOfOrdinal (by omega : 0 < B) e) := by
  intro x y hh
  have hp := eq_of_heq (Sigma.mk.inj_iff.1 hh).2
  exact (digitsOfOrdinal_bijective hB).1 (congrArg Prod.snd hp)

private theorem rawGeometricBoxEmbeddingUnique {m B : ℕ} (hB : 0 < B)
    (e f : ActiveEmbedding m) (x : Fin (B ^ (e.1.val.val + 1))) (y : Fin (B ^ (f.1.val.val + 1)))
    (hh : rawGeometricBoxOfOrdinal hB e x = rawGeometricBoxOfOrdinal hB f y) : e = f := by
  rcases e with ⟨⟨d, hd⟩, e⟩
  rcases f with ⟨⟨d', hd'⟩, f⟩
  have hEq : d = d' := congrArg Sigma.fst hh
  subst d'
  have hp := eq_of_heq (Sigma.mk.inj_iff.1 hh).2
  have he : e = f := Function.Embedding.ext (congrFun (congrArg Prod.fst hp))
  subst f
  rfl

private noncomputable def geometricOrdinalTraversal {m B : ℕ} (hB : 0 < B) : List (RawGeometricBoxChoice m B) :=
  (activeEmbeddings m).flatMap fun e =>
    ((List.finRange (B ^ (e.1.val.val + 1))).reverse).map (rawGeometricBoxOfOrdinal hB e)

private theorem geometricOrdinalTraversal_nodup {m B : ℕ} (hB : 1 < B) :
    (geometricOrdinalTraversal (m := m) (by omega : 0 < B)).Nodup := by
  classical
  let hB₀ : 0 < B := by omega
  let piece (e : ActiveEmbedding m) := ((List.finRange (B ^ (e.1.val.val + 1))).reverse).map
    (rawGeometricBoxOfOrdinal hB₀ e)
  change ((activeEmbeddings m).flatMap piece).Nodup
  have hE : (activeEmbeddings m).Nodup := Finset.nodup_toList _
  refine List.nodup_flatMap.2 ⟨fun e _ => ?_, ?_⟩
  · apply List.pairwise_map.2
    exact ((List.nodup_finRange _).reverse).imp (fun hne he => hne (rawGeometricBoxOfOrdinal_injective hB e he).symm)
  · apply hE.imp
    intro e f hne
    apply List.disjoint_left.2
    intro b hb hf
    obtain ⟨o, _, ho⟩ := List.mem_map.1 hb
    obtain ⟨p, _, hp⟩ := List.mem_map.1 hf
    exact hne (rawGeometricBoxEmbeddingUnique hB₀ e f o p (ho.trans hp.symm))

private theorem geometricOrdinalTraversal_length {m B : ℕ} (hm : 0 < m) (hB : 1 < B) :
    (geometricOrdinalTraversal (m := m) (by omega : 0 < B)).length ≤ m * (m ^ m * B ^ m) := by
  classical
  let traversal := geometricOrdinalTraversal (m := m) (by omega : 0 < B)
  have hCount : traversal.length = traversal.toFinset.card :=
    (List.toFinset_card_of_nodup (geometricOrdinalTraversal_nodup (m := m) hB)).symm
  change traversal.length ≤ _
  rw [hCount]
  exact (Finset.card_le_univ _).trans (geometricBoxChoiceBound m B hm (by omega))

private theorem acceptedGeometricBox_mem_traversal {m B ℓ a : ℕ} (r : ℚ) (hB : 1 < B)
    (J : List ℕ) (t : Fin m → ℚ) (c : AcceptedGeometricBox r ℓ a B J t) :
    c.val ∈ geometricOrdinalTraversal (by omega : 0 < B) := by
  classical
  let e : ActiveEmbedding m := ⟨⟨c.val.1, c.property.1⟩, geometricBoxEmbedding c⟩
  obtain ⟨ordinal, hDigits⟩ := (digitsOfOrdinal_bijective hB).2 c.val.2.2
  apply List.mem_flatMap.2
  refine ⟨e, by simp [activeEmbeddings], ?_⟩
  apply List.mem_map.2
  refine ⟨ordinal, by simp, ?_⟩
  change (⟨c.val.1, c.val.2.1, digitsOfOrdinal (by omega : 0 < B) ordinal⟩ : RawGeometricBoxChoice m B) = c.val
  rw [hDigits]

private noncomputable def runGeometricEmbeddingCodes {m : ℕ}
    (guest : ActiveEmbedding m → List Instr)
    (registers : (e : ActiveEmbedding m) → GeometricBoxDriverRegisters e.1.val.val) :
    ℕ → List (ActiveEmbedding m) → List Instr
  | _, [] => []
  | entry, e :: rest =>
    let r := registers e
    let initializationCode := initializeEmbeddingCountCode r
    let loop := entry + initializationCode.length
    let exit := loop + (geometricBoxLoopCode loop 0 (guest e) e.2 r).length
    initializationCode ++ geometricBoxLoopCode loop exit (guest e) e.2 r ++ runGeometricEmbeddingCodes guest registers exit rest

private structure CompleteDriverRegisters (m : ℕ) where
  accuracyExponent : ℤ
  jobs : ℤ
  prefixLength : ℤ
  total : ℤ
  targets : Fin m → ℤ × ℤ
  failure : ℤ × ℤ
  one : ℤ
  ratio : ℤ × ℤ
  radixFactor : ℤ
  capacityFactor : ℤ
  widthFactor : ℤ
  timeFactor : ℤ
  radix : ℤ
  capacity : ℤ
  budgetExponent : ℤ
  budgetDenominator : ℤ
  guestWidth : ℤ
  page : ℤ
  accuracyDenominator : ℤ
  firstProduct : ℤ
  secondProduct : ℤ
  logProduct : ℤ
  error : ℤ
  fuel : ℤ
  frame : ℤ
  outputPointer : ℤ
  stride : ℤ

private def completeDriverMetadataCells {m : ℕ} (reg : CompleteDriverRegisters m) : List ℤ :=
  flattenedRegisterPairs (List.ofFn reg.targets) ++ [reg.failure.1, reg.failure.2]

private def initializeBaselineOutputCode (m : ℕ) : List Instr :=
  writeLiteralCode (-25) (-15) (m : ℤ) ++ baselineOutputCode m

private theorem throughInitializeBaselineOutput {m w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (J : List ℕ) (hMach : m < 2 ^ w) (hSum : J.sum < 2 ^ w)
    (hTotal : s.memory (-31) = BitVec.ofNat w J.sum) (hZero : s.memory (-28) = 0)
    (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (initializeBaselineOutputCode m)) :
    ∃ t, RunsThrough P ω (m + 2 + 2 * m * m) s t ∧
      t.pc = s.pc + (initializeBaselineOutputCode m).length ∧ t.coin = s.coin ∧
      outCount t.memory = m ∧ outRatSet m t.memory = Set.range (singleMachineProfile J : Fin m → _) ∧
      ∀ j : ℤ, j ≠ -25 → j ∉ baselineOutputAddresses m → t.memory j = s.memory j := by
  obtain ⟨hCount, hBaseline⟩ := (show CodeAt P s.pc (writeLiteralCode (-25) (-15) (m : ℤ) ++ baselineOutputCode m)
    from hCode).split
  obtain ⟨mid, hInit, hMidPc, hCoin, hM, hKeep⟩ := throughWriteLiteral P ω s (-25) (-15) (m : ℤ) (by decide) hOne hCount
  have hMidCode : CodeAt P mid.pc (baselineOutputCode m) := by rwa [hMidPc]
  have hMidZero : mid.memory (-28) = 0 := (hKeep _ (by decide)).trans hZero
  let out (j : ℤ) := if j ∈ baselineOutputAddresses m then mid.memory (baselineOutputSource m j) else mid.memory j
  have hRun : RunsThrough P ω (1 + 2 * m * m) mid ⟨mid.pc + (1 + 2 * m * m), mid.coin, out⟩ :=
    throughWriteBaseline P ω mid m hMidZero hMidCode
  have hCountNat : (mid.memory (-25)).toNat = m := by
    rw [hM, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMach]
  have hTotalNat : (mid.memory (-31)).toNat = J.sum := by
    rw [hKeep _ (by decide), hTotal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSum]
  have hZeroNat : (mid.memory (-28)).toNat = 0 := by simp [hMidZero]
  have hOneNat : (mid.memory (-15)).toNat = 1 := by
    have hOneFit : 1 < (2 : ℕ) ^ w := one_lt_pow₀ (by decide) hw.ne'
    rw [hKeep _ (by decide), hOne, ← show ((1 : ℕ) : ℤ) = (1 : ℤ) by rfl, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOneFit]
  have hDecoded := decodeBaselineOutput mid.memory J hCountNat hTotalNat hZeroNat hOneNat
  have hInitLen : (writeLiteralCode (-25) (-15) (m : ℤ)).length = 1 + m := by
    simp only [writeLiteralCode, repeatUnitShiftCode, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Int.natAbs_natCast, Nat.zero_add]
  have hBaselineLen : (baselineOutputCode m).length = 1 + 2 * m * m := by
    simp [baselineOutputCode, baselineOutputAddresses, directCopiesCode]
  refine ⟨⟨mid.pc + (1 + 2 * m * m), mid.coin, out⟩, ?_, ?_, hCoin, hDecoded.1, hDecoded.2, ?_⟩
  · rw [show m + 2 + 2 * m * m = (writeLiteralCode (-25) (-15) (m : ℤ)).length + (1 + 2 * m * m) by rw [hInitLen]; omega]
    exact hInit.trans hRun
  · simp only [hMidPc, initializeBaselineOutputCode, List.length_append, hBaselineLen, Nat.add_assoc]
  · intro j hj hOutside
    simpa only [out, if_neg hOutside] using hKeep j hj

private def completeInputScalarSource {m : ℕ} (reg : CompleteDriverRegisters m) (j : ℤ) : ℤ :=
  if j = reg.accuracyExponent then 0 else if j = reg.jobs then 1 else -31

private def captureCompleteInputScalarsCode {m : ℕ} (reg : CompleteDriverRegisters m) : List Instr :=
  directCopiesCode (-28) (completeInputScalarSource reg) [reg.accuracyExponent, reg.jobs, reg.total] ++
    [.add reg.prefixLength 1 (-17)]

private theorem throughCaptureCompleteInputScalars {m w ℓ : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (reg : CompleteDriverRegisters m) (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ)
    (hDeep : ∀ j ∈ [reg.accuracyExponent, reg.jobs, reg.total, reg.prefixLength], j < -31)
    (hDistinct : [reg.accuracyExponent, reg.jobs, reg.total, reg.prefixLength].Nodup)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hSum : s.memory (-31) = BitVec.ofNat w J.sum)
    (hTwo : s.memory (-17) = BitVec.ofInt w 2) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (captureCompleteInputScalarsCode reg)) :
    ∃ t, RunsThrough P ω 4 s t ∧ t.pc = s.pc + 4 ∧ t.coin = s.coin ∧
      t.memory reg.accuracyExponent = BitVec.ofNat w ℓ ∧ t.memory reg.jobs = BitVec.ofNat w J.length ∧
      t.memory reg.total = BitVec.ofNat w J.sum ∧ t.memory reg.prefixLength = BitVec.ofNat w (J.length + 2) ∧
      ∀ j : ℤ, j ∉ [reg.accuracyExponent, reg.jobs, reg.total, reg.prefixLength] → t.memory j = s.memory j := by
  let labels := [reg.accuracyExponent, reg.jobs, reg.total]
  have hLbl (j : ℤ) (hj : j ∈ labels) : j < -31 := hDeep j (by simpa [labels] using List.mem_append_left [reg.prefixLength] hj)
  have hOutside (j : ℤ) (hj : -31 ≤ j) : j ∉ labels := fun h => by have hx := hLbl j h; omega
  obtain ⟨hCopy, hLast⟩ := (show CodeAt P s.pc (directCopiesCode (-28) (completeInputScalarSource reg) labels ++
    [.add reg.prefixLength 1 (-17)]) from hCode).split
  have hSafe (j : ℤ) (_ : j ∈ labels) : completeInputScalarSource reg j ∉ labels := by
    apply hOutside
    unfold completeInputScalarSource
    split_ifs <;> omega
  let mid : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    if j ∈ labels then s.memory (completeInputScalarSource reg j) else s.memory j⟩
  have hRun : RunsThrough P ω 3 s mid := throughDirectCopies P ω s (-28) (completeInputScalarSource reg) labels hZero
    (hOutside _ (by decide)) hSafe hCopy
  have hp : P.getD mid.pc Instr.halt = .add reg.prefixLength 1 (-17) := by
    simp only [mid]
    exact hLast 0 Nat.zero_lt_one
  have hWord₀ : s.memory 0 = BitVec.ofInt w (ℓ : ℤ) := hInput 0 (by decide)
  have hWord₁ : s.memory 1 = BitVec.ofInt w (J.length : ℤ) := hInput 1 (by decide)
  have hLength : mid.memory 1 + mid.memory (-17) = BitVec.ofNat w (J.length + 2) := by
    simp only [mid, if_neg (hOutside 1 (by decide)), if_neg (hOutside (-17) (by decide)), hWord₁, hTwo, ← BitVec.ofInt_add]
    have ht : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
    rw [ht, ← Nat.cast_add, BitVec.ofInt_natCast]
  let t : ExecutionPoint w := ⟨mid.pc + 1, mid.coin, fun j =>
    if j = reg.prefixLength then BitVec.ofNat w (J.length + 2) else mid.memory j⟩
  have hEnd : RunsThrough P ω 1 mid t := throughMachineStep (by simp only [machineStep, hp, hLength, t])
  have ha : reg.accuracyExponent ≠ reg.jobs ∧ reg.accuracyExponent ≠ reg.total ∧ reg.accuracyExponent ≠ reg.prefixLength := by
    have h := (List.nodup_cons.1 hDistinct).1
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using h
  have hn : reg.jobs ≠ reg.total ∧ reg.jobs ≠ reg.prefixLength := by
    have h := (List.nodup_cons.1 (List.nodup_cons.1 hDistinct).2).1
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using h
  have hs : reg.total ≠ reg.prefixLength := by
    have h := (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hDistinct).2).2).1
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  refine ⟨t, hRun.trans hEnd, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, if_neg ha.2.2, mid, labels, List.mem_cons_self, if_true, completeInputScalarSource, hWord₀,
      BitVec.ofInt_natCast]
  · simp [t, hn.2, mid, labels, completeInputScalarSource, ha.1.symm, hWord₁]
  · simp [t, hs, mid, labels, completeInputScalarSource, ha.2.1.symm, hn.1.symm, hSum]
  · simp only [t, if_true]
  · intro j hj
    have hP : j ≠ reg.prefixLength := fun he => hj (by simp [he])
    have hL : j ∉ labels := fun h => hj (by simpa [labels] using List.mem_append_left [reg.prefixLength] h)
    simp only [t, mid, if_neg hP, if_neg hL]

private def storeCompleteConstantsCode (constants : List (ℤ × ℕ)) : List Instr :=
  constants.flatMap (fun (register, value) => writeLiteralCode register (-15) value)

private theorem throughStoreCompleteConstants {w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (constants : List (ℤ × ℕ)) (hDistinct : (constants.map Prod.fst).Nodup)
    (hTarget : ∀ p ∈ constants, p.1 ≠ -15) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hCode : CodeAt P s.pc (storeCompleteConstantsCode constants)) :
    ∃ t, RunsThrough P ω (storeCompleteConstantsCode constants).length s t ∧
      t.pc = s.pc + (storeCompleteConstantsCode constants).length ∧ t.coin = s.coin ∧
      (∀ p ∈ constants, t.memory p.1 = BitVec.ofNat w p.2) ∧
      ∀ j : ℤ, j ∉ constants.map Prod.fst → t.memory j = s.memory j := by
  induction constants generalizing s with
  | nil => exact ⟨s, by simp [storeCompleteConstantsCode, RunsThrough], by simp [storeCompleteConstantsCode], rfl,
      by simp, fun _ _ => rfl⟩
  | cons p tail ih =>
    obtain ⟨hFirst, hRest⟩ := (show CodeAt P s.pc (writeLiteralCode p.1 (-15) p.2 ++ storeCompleteConstantsCode tail) from hCode).split
    obtain ⟨hn, hN⟩ := List.nodup_cons.1 (show (p.1 :: tail.map Prod.fst).Nodup from hDistinct)
    have hP := hTarget p List.mem_cons_self
    obtain ⟨mid, hRun, hPc, hCoin, hValue, hKeep⟩ := throughWriteLiteral P ω s p.1 (-15) p.2 hP hOne hFirst
    have hRest' : CodeAt P mid.pc (storeCompleteConstantsCode tail) := by rw [hPc]; exact hRest
    obtain ⟨t, hRun', hPc', hCoin', hValues, hKeep'⟩ := ih mid hN (fun q hq => hTarget q (List.mem_cons_of_mem _ hq))
      ((hKeep _ hP.symm).trans hOne) hRest'
    refine ⟨t, ?_, ?_, hCoin'.trans hCoin, ?_, ?_⟩
    · simpa only [storeCompleteConstantsCode, List.flatMap_cons, List.length_append] using hRun.trans hRun'
    · rw [hPc', hPc]
      simp only [storeCompleteConstantsCode, List.flatMap_cons, List.length_append, Nat.add_assoc]
    · intro q hq
      rcases List.mem_cons.1 hq with he | hm
      · subst q
        rw [hKeep' _ hn, hValue, BitVec.ofInt_natCast]
      · exact hValues q hm
    · intro j hj
      have hJ : j ≠ p.1 := fun h => hj (show j ∈ p.1 :: tail.map Prod.fst from List.mem_cons.2 (Or.inl h))
      exact (hKeep' j (fun h => hj (show j ∈ p.1 :: tail.map Prod.fst from List.mem_cons_of_mem _ h))).trans (hKeep j hJ)

private def completeRadixCapacityCode {m : ℕ} (reg : CompleteDriverRegisters m) : List Instr :=
  [.add reg.firstProduct reg.accuracyExponent (-15), .mul reg.radix reg.radixFactor reg.firstProduct,
    .add reg.radix reg.radix (-15)] ++
    (powerByFixedExponentCode reg.capacity reg.radix m ++ [.mul reg.capacity reg.capacity reg.capacityFactor])

private def calculateDriverPrecisionsCode {m : ℕ} (entry : ℕ) (reg : CompleteDriverRegisters m) : List Instr :=
  [.add reg.guestWidth reg.accuracyExponent reg.budgetExponent, .add reg.guestWidth reg.guestWidth (-15),
    .mul reg.guestWidth reg.guestWidth reg.widthFactor] ++
  (powerOfTwoFromRegisterCode (entry + 3) reg.page reg.guestWidth ++
  (powerOfTwoFromRegisterCode (entry + 9) reg.accuracyDenominator reg.accuracyExponent ++
  ([.add (-17) (-15) (-15), .add (-24) reg.jobs (-17), .one (-26)] ++ floorLogWordCode (entry + 18) (entry + 23))))

private def initializeDriverClocksCode {m : ℕ} (c : ℕ) (reg : CompleteDriverRegisters m) : List Instr :=
  [.add reg.firstProduct reg.accuracyExponent (-15), .add reg.secondProduct reg.budgetExponent (-15),
    .mul reg.logProduct reg.firstProduct reg.secondProduct, .mul reg.logProduct reg.logProduct (-26)] ++
  (powerByFixedExponentCode reg.error reg.logProduct c ++
  ([.mul reg.error reg.error reg.timeFactor] ++
  (powerByFixedExponentCode reg.firstProduct reg.accuracyDenominator (m - 1) ++
    [.add reg.firstProduct reg.firstProduct reg.jobs, .mul reg.fuel reg.firstProduct reg.error, .add reg.fuel reg.fuel (-15)])))

private def archiveCompleteInputSource {m : ℕ} (reg : CompleteDriverRegisters m) (j : ℤ) : ℤ :=
  if j = -18 then reg.prefixLength else if j = -19 then -28 else reg.page

private def archiveCompleteInputSetupCode {m : ℕ} (reg : CompleteDriverRegisters m) : List Instr :=
  directCopiesCode (-28) (archiveCompleteInputSource reg) [-18, -19, -20]

private def initializeFramesAndBaselineCode {m : ℕ} (entry : ℕ) (reg : CompleteDriverRegisters m) : List Instr :=
  archiveCompleteInputSetupCode reg ++
    (copyStoredArrayCode (entry + 3) (entry + 13) ++
    ([.add reg.frame reg.capacity (-15), .mul reg.frame reg.frame reg.page] ++
    (writeLiteralCode reg.outputPointer (-15) (outputRowStart m m) ++ initializeBaselineOutputCode m)))

private def completeInitializationConstants {m : ℕ} (D C widthFactor : ℕ) (reg : CompleteDriverRegisters m) :
    List (ℤ × ℕ) :=
  [(reg.one, 1), (reg.ratio.1, 2 * m - 1), (reg.ratio.2, 2 * m - 2),
    (reg.radixFactor, D), (reg.capacityFactor, m * m ^ m), (reg.widthFactor, widthFactor),
    (reg.timeFactor, C), (reg.stride, 2 * m)]

private def initializeCompleteNonemptyCode {m : ℕ} (entry D C c widthFactor : ℕ)
    (reg : CompleteDriverRegisters m) : List Instr :=
  let constants := completeInitializationConstants D C widthFactor reg
  let capture := captureCompleteInputScalarsCode reg
  let read := readCompleteMetadataCode (completeDriverMetadataCells reg)
  let prepareConstants := storeCompleteConstantsCode constants
  let boxCount := completeRadixCapacityCode reg
  let budgetEntry := entry + capture.length + read.length + prepareConstants.length + boxCount.length
  let budget := chooseDyadicCallBudgetCode budgetEntry reg.failure.1 reg.failure.2 reg.capacity (reg.budgetExponent, reg.budgetDenominator)
  let precisionEntry := budgetEntry + budget.length
  let precision := calculateDriverPrecisionsCode precisionEntry reg
  let clocks := initializeDriverClocksCode c reg
  let frames := initializeFramesAndBaselineCode (precisionEntry + precision.length + clocks.length) reg
  capture ++ read ++ prepareConstants ++ boxCount ++ budget ++ precision ++ clocks ++
    frames

private noncomputable def completeProfileDriverCode {m : ℕ} (D C c widthFactor : ℕ) (global : CompleteDriverRegisters m)
    (guest : ActiveEmbedding m → List Instr)
    (registers : (e : ActiveEmbedding m) → GeometricBoxDriverRegisters e.1.val.val) : List Instr :=
  let entry := completeTallyPrefix.length + 2
  let initializationCode := initializeCompleteNonemptyCode entry D C c widthFactor global
  let loops := runGeometricEmbeddingCodes guest registers (entry + initializationCode.length) (activeEmbeddings m)
  let finish := finishProfileOutputCode global.outputPointer global.stride
  let empty := entry + initializationCode.length + loops.length + finish.length
  completeTallyPrefix ++ [.sub (-24) 1 (-15), .bltz (-24) empty] ++ initializationCode ++ loops ++ finish ++
    initializeBaselineOutputCode m ++ [.halt]

private theorem workProfilesEmptyJobs (m : ℕ) : workProfiles m (jobsOf []) = {0} := by
  ext x
  constructor
  · rintro ⟨σ, rfl⟩
    apply Set.mem_singleton_iff.2
    funext i
    simp [workProfile]
  · rintro rfl
    refine ⟨Fin.elim0, ?_⟩
    funext i
    simp [workProfile]

private theorem throughCompleteDriverNonemptyPrefix {m w ℓ : ℕ} (hw : 0 < w)
    (J : List ℕ) (hJobs : J ≠ []) (targets : Fin m → ℚ) (q : ℚ)
    (hFit : (J.length : ℤ) + 2 < 2 ^ (w - 1)) (D C c factor : ℕ) (global : CompleteDriverRegisters m)
    (guest : ActiveEmbedding m → List Instr) (registers : (e : ActiveEmbedding m) → GeometricBoxDriverRegisters e.1.val.val)
    (ω : Coins) :
    let P := completeProfileDriverCode D C c factor global guest registers
    ∃ out, RunsThrough P ω (9 + 6 * J.length) ⟨0, 0, loadWords w (completeInput ℓ J targets q)⟩ ⟨14, 0, out⟩ ∧
      out (-31) = BitVec.ofNat w J.sum ∧ out (-15) = BitVec.ofInt w 1 ∧
      out (-17) = BitVec.ofInt w 2 ∧ out (-28) = 0 ∧ (out (-16)).toInt < 0 ∧
      (∀ j : ℤ, 0 ≤ j → out j = loadWords w (completeInput ℓ J targets q) j) ∧
      CodeAt P 14 (initializeCompleteNonemptyCode 14 D C c factor global) := by
  let entry := completeTallyPrefix.length + 2
  let initializationCode := initializeCompleteNonemptyCode entry D C c factor global
  let loops := runGeometricEmbeddingCodes guest registers (entry + initializationCode.length) (activeEmbeddings m)
  let finish := finishProfileOutputCode global.outputPointer global.stride
  let empty := entry + initializationCode.length + loops.length + finish.length
  let guard := [Instr.sub (-24) 1 (-15), Instr.bltz (-24) empty]
  let P := completeProfileDriverCode D C c factor global guest registers
  have hLen : completeTallyPrefix.length = 12 := rfl
  have hP : P = (completeTallyPrefix ++ guard ++ initializationCode) ++
      (loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt]) := by
    simp only [P, completeProfileDriverCode, entry, initializationCode, loops, finish, empty, guard, List.append_assoc]
  have hInitial : CodeAt P 0 completeTallyPrefix := by
    let rest := guard ++ initializationCode ++ loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt]
    have hWhole : P = completeTallyPrefix ++ rest := by rw [hP]; simp only [rest, List.append_assoc]
    rw [hWhole]
    exact codeAtMiddle [] completeTallyPrefix rest
  have hGuard : CodeAt P 12 guard := by
    rw [hP]
    have h := codeAtMiddle completeTallyPrefix guard (initializationCode ++ loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt])
    simpa only [List.append_assoc, hLen] using h
  have hInit : CodeAt P 14 (initializeCompleteNonemptyCode 14 D C c factor global) := by
    rw [hP]
    have h := codeAtMiddle (completeTallyPrefix ++ guard) initializationCode
      (loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt])
    simpa only [entry, initializationCode, List.length_append, List.length_cons, List.length_nil, guard, hLen] using h
  obtain ⟨out, hTally, hTotal, hOne, hTwo, hZero, hJump, hInput⟩ :=
    throughCompleteTallyPrefix (ℓ := ℓ) hw J targets q P ω hInitial hFit
  have hp₀ : P.getD 12 Instr.halt = .sub (-24) 1 (-15) := hGuard 0 (by change 0 < 2; decide)
  have hp₁ : P.getD 13 Instr.halt = .bltz (-24) empty := hGuard 1 (by change 1 < 2; decide)
  let tested (j : ℤ) := if j = -24 then BitVec.ofInt w ((J.length : ℤ) - 1) else out j
  have hWords : out 1 = BitVec.ofInt w (J.length : ℤ) := hInput 1 (by decide)
  have hStep : RunsThrough P ω 1 ⟨12, 0, out⟩ ⟨13, 0, tested⟩ := throughMachineStep (by
    simp only [machineStep, hp₀, hWords, hOne, word_sub, tested])
  have hLength : 0 < J.length := by cases J <;> simp_all
  have hPow : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  have hNotNeg : ¬ (tested (-24)).toInt < 0 := by
    change ¬ (BitVec.ofInt w ((J.length : ℤ) - 1)).toInt < 0
    rw [int_word hw (by omega) (by omega)]
    omega
  have hEnter : RunsThrough P ω 1 ⟨13, 0, tested⟩ ⟨14, 0, tested⟩ := throughMachineStep (by
    simp only [machineStep, hp₁, if_neg hNotNeg])
  have hKeep (j : ℤ) (hj : j ≠ -24) : tested j = out j := if_neg hj
  refine ⟨tested, ?_, (hKeep _ (by decide)).trans hTotal, (hKeep _ (by decide)).trans hOne,
    (hKeep _ (by decide)).trans hTwo, (hKeep _ (by decide)).trans hZero, ?_,
    fun j hj => (hKeep j (by omega)).trans (hInput j hj), hInit⟩
  · rw [show 9 + 6 * J.length = (6 + (6 * J.length + 1)) + 1 + 1 by omega]
    exact (hTally.trans hStep).trans hEnter
  · rwa [hKeep _ (by decide)]

private theorem baselineEmptyJobs {m : ℕ} (hm : 0 < m) :
    Set.range (singleMachineProfile [] : Fin m → _) = {0} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    simp [singleMachineProfile]
  · rintro rfl
    exact ⟨⟨0, hm⟩, by simp [singleMachineProfile]⟩

private theorem completeDriverEmptyRun {m w ℓ : ℕ} (hm : 0 < m) (hWidth : 3 ≤ w) (hMach : m < 2 ^ w)
    (D C c widthFactor : ℕ) (global : CompleteDriverRegisters m)
    (guest : ActiveEmbedding m → List Instr) (registers : (e : ActiveEmbedding m) → GeometricBoxDriverRegisters e.1.val.val)
    (targets : Fin m → ℚ) (q : ℚ) (ω : Coins) :
    ∃ mem, exec (completeProfileDriverCode D C c widthFactor global guest registers) ω
      (m + 12 + 2 * m * m) 0 0 (loadWords w (completeInput ℓ [] targets q)) = some mem ∧
      outCount mem = m ∧ outRatSet m mem = workProfiles m (jobsOf []) := by
  let entry := completeTallyPrefix.length + 2
  let startup := initializeCompleteNonemptyCode entry D C c widthFactor global
  let loops := runGeometricEmbeddingCodes guest registers (entry + startup.length) (activeEmbeddings m)
  let finish := finishProfileOutputCode global.outputPointer global.stride
  let empty := entry + startup.length + loops.length + finish.length
  let branch : List Instr := [.sub (-24) 1 (-15), .bltz (-24) empty]
  let before := completeTallyPrefix ++ branch ++ startup ++ loops ++ finish
  let P := completeProfileDriverCode D C c widthFactor global guest registers
  let input := loadWords w (completeInput ℓ [] targets q)
  have hProgram : P = before ++ initializeBaselineOutputCode m ++ [.halt] := by
    simp only [P, completeProfileDriverCode, entry, startup, loops, finish, empty, branch, before, List.append_assoc]
  have hStart : CodeAt P 0 completeTallyPrefix := by
    have hp := codeAtMiddle ([] : List Instr) completeTallyPrefix
      (branch ++ startup ++ loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt])
    simpa only [hProgram, before, List.nil_append, List.length_nil, List.append_assoc] using hp
  have hP : (2 : ℕ) ^ (2 : ℕ) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hFit : (([] : List ℕ).length : ℤ) + 2 < 2 ^ (w - 1) := by
    have hp : (4 : ℤ) ≤ 2 ^ (w - 1) := by exact_mod_cast hP
    simp
    omega
  obtain ⟨mem, hTally, hTotal, hOne, _, hZero, _, hInput⟩ := throughCompleteTallyPrefix (ℓ := ℓ)
    (by omega : 0 < w) ([] : List ℕ) targets q P ω hStart hFit
  let s : ExecutionPoint w := ⟨12, 0, mem⟩
  have hBranch : CodeAt P s.pc branch := by
    have hb := codeAtMiddle completeTallyPrefix branch (startup ++ loops ++ finish ++ initializeBaselineOutputCode m ++ [.halt])
    have hTLen : completeTallyPrefix.length = 12 := rfl
    simpa only [s, hProgram, before, List.append_assoc, hTLen] using hb
  have h₀ : P.getD s.pc Instr.halt = .sub (-24) 1 (-15) := by simpa [branch] using hBranch 0 (by change 0 < 2; decide)
  have h₁ : P.getD (s.pc + 1) Instr.halt = .bltz (-24) empty := by
    simpa [branch] using hBranch 1 (by change 1 < 2; decide)
  have hInput₁ : s.memory 1 = BitVec.ofInt w 0 := hInput 1 (by decide)
  let gate : ExecutionPoint w := ⟨s.pc + 1, 0, fun j => if j = -24 then BitVec.ofInt w (-1) else s.memory j⟩
  have hGateWord : s.memory 1 - s.memory (-15) = BitVec.ofInt w (-1) := by
    have h1 : s.memory (-15) = BitVec.ofInt w 1 := hOne
    rw [hInput₁, h1, word_sub, zero_sub]
  have hGate : RunsThrough P ω 1 s gate :=
    throughMachineStep (by simp only [machineStep, h₀, hGateWord, gate, s])
  have hNegative : (gate.memory (-24)).toInt < 0 := by
    have hpow : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by decide)
    have hWord : (BitVec.ofInt w (-1)).toInt = -1 := int_word (by omega) (by omega) (by omega)
    simp only [gate, if_true, hWord]
    decide
  have hBranchExec := throughUnconditionalJump P ω gate (-24) empty h₁ hNegative
  let endStart : ExecutionPoint w := ⟨empty, 0, gate.memory⟩
  have hBeforeLength : before.length = empty := by
    simp only [before, empty, entry, branch, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  have hOutputCode : CodeAt P endStart.pc (initializeBaselineOutputCode m) := by
    have hb := codeAtMiddle before (initializeBaselineOutputCode m) [.halt]
    simpa only [endStart, hProgram, hBeforeLength] using hb
  obtain ⟨out, hWrite, hPc, _, hCount, hOut, _⟩ := throughInitializeBaselineOutput (by omega : 0 < w) P ω endStart []
    hMach (by simp) (by simpa [endStart, gate, s] using hTotal) (by simpa [endStart, gate, s] using hZero)
    (by simpa [endStart, gate, s] using hOne) hOutputCode
  have hHalt : P.getD out.pc Instr.halt = .halt := by
    have hh := codeAtMiddle (before ++ initializeBaselineOutputCode m) [Instr.halt] ([] : List Instr)
    have hn := hh 0 Nat.zero_lt_one
    rw [hPc]
    simpa only [endStart, hProgram, List.append_nil, List.length_append, hBeforeLength, Nat.add_zero,
      List.getD_cons_zero] using hn
  have hAll := ((hTally.trans hGate).trans hBranchExec).trans hWrite
  have hExec := hAll 1
  have hDone : exec P ω 1 out.pc out.coin out.memory = some out.memory := by rw [exec, hHalt]
  rw [hDone] at hExec
  have hF : (6 + (6 * ([] : List ℕ).length + 1) + 1 + 1 + (m + 2 + 2 * m * m) + 1) = m + 12 + 2 * m * m := by
    simp
    omega
  refine ⟨out.memory, ?_, hCount, ?_⟩
  · simpa only [P, hF] using hExec
  · rw [hOut, baselineEmptyJobs hm, workProfilesEmptyJobs]

private def driverSpillRegister (literalBound index : ℕ) : ℤ :=
  -100 - 2 * (literalBound : ℤ) - (index : ℤ)

private theorem driverSpillRegister_deep (literalBound index : ℕ) : driverSpillRegister literalBound index < -31 := by
  unfold driverSpillRegister
  omega

private theorem driverSpillRegister_injective (literalBound : ℕ) : Function.Injective (driverSpillRegister literalBound) := by
  intro i j h
  unfold driverSpillRegister at h
  omega

private theorem driverSpillRegister_notLiteral {literalBound index : ℕ} {a : ℤ} (hFit : a.natAbs ≤ literalBound) :
    driverSpillRegister literalBound index ≠ guestLiteralCell a := by
  unfold driverSpillRegister guestLiteralCell
  split_ifs <;> omega

private def defaultCompleteDriverRegisters (m literalBound : ℕ) : CompleteDriverRegisters m where
  accuracyExponent := driverSpillRegister literalBound 0
  jobs := driverSpillRegister literalBound 1
  prefixLength := driverSpillRegister literalBound 2
  total := driverSpillRegister literalBound 3
  targets i := (driverSpillRegister literalBound (64 + 2 * i.val), driverSpillRegister literalBound (64 + 2 * i.val + 1))
  failure := (driverSpillRegister literalBound 4, driverSpillRegister literalBound 5)
  one := driverSpillRegister literalBound 6
  ratio := (driverSpillRegister literalBound 7, driverSpillRegister literalBound 8)
  radixFactor := driverSpillRegister literalBound 9
  capacityFactor := driverSpillRegister literalBound 10
  widthFactor := driverSpillRegister literalBound 11
  timeFactor := driverSpillRegister literalBound 12
  radix := driverSpillRegister literalBound 13
  capacity := driverSpillRegister literalBound 14
  budgetExponent := driverSpillRegister literalBound 15
  budgetDenominator := driverSpillRegister literalBound 16
  guestWidth := driverSpillRegister literalBound 17
  page := driverSpillRegister literalBound 18
  accuracyDenominator := driverSpillRegister literalBound 19
  firstProduct := driverSpillRegister literalBound 20
  secondProduct := driverSpillRegister literalBound 21
  logProduct := driverSpillRegister literalBound 22
  error := driverSpillRegister literalBound 23
  fuel := driverSpillRegister literalBound 24
  frame := driverSpillRegister literalBound 25
  outputPointer := driverSpillRegister literalBound 26
  stride := driverSpillRegister literalBound 27

private def geometricLocalRegister (m literalBound index : ℕ) : ℤ :=
  driverSpillRegister literalBound (64 + 2 * m + index)

private theorem flattenPair_length {α β : Type} (rows : List α) (pairAt : α → β × β) :
    (rows.flatMap fun r => [(pairAt r).1, (pairAt r).2]).length = 2 * rows.length := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; omega

private theorem flattenPair_getD {α β : Type} (rows : List α) (pairAt : α → β × β)
    (default : β) {i : ℕ} (hi : i < rows.length) :
    let words := rows.flatMap fun r => [(pairAt r).1, (pairAt r).2]
    let p := pairAt rows[i]
    words.getD (2 * i) default = p.1 ∧ words.getD (2 * i + 1) default = p.2 := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rows ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have h' : i < rows.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, show 2 * i.succ = (2 * i).succ.succ by omega,
        show 2 * i.succ + 1 = (2 * i + 1).succ.succ by omega,
        List.getD_cons_succ, List.getElem_cons_succ] using ih h'

private theorem defaultCompleteMetadataShape (m literalBound : ℕ) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let dest := completeDriverMetadataCells reg
    dest.length = 2 * m + 2 ∧ dest.Nodup ∧
      (∀ j ∈ dest, j < -31 ∧ ∃ index, j = driverSpillRegister literalBound index ∧
        (index = 4 ∨ index = 5 ∨ 64 ≤ index ∧ index < 64 + 2 * m)) := by
  let spill := driverSpillRegister literalBound
  let reg := defaultCompleteDriverRegisters m literalBound
  let dest := completeDriverMetadataCells reg
  let rows := flattenedRegisterPairs (List.ofFn reg.targets)
  have hEq {i j : ℕ} (h : spill i = spill j) : i = j := driverSpillRegister_injective _ h
  have hTargetIndex (j : ℤ) (hj : j ∈ rows) : ∃ idx, j = spill idx ∧ 64 ≤ idx ∧ idx < 64 + 2 * m := by
    obtain ⟨pair, hp, h⟩ := List.mem_flatMap.1 hj
    obtain ⟨i : Fin m, rfl⟩ := List.mem_ofFn.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, reg, defaultCompleteDriverRegisters] at h
    rcases h with h | h
    · exact ⟨64 + 2 * i.val, h, by omega, by omega⟩
    · exact ⟨64 + 2 * i.val + 1, h, by omega, by omega⟩
  have hRows : rows.Nodup := by
    apply List.nodup_flatMap.2
    constructor
    · intro pair h
      obtain ⟨i : Fin m, rfl⟩ := List.mem_ofFn.1 h
      simp only [reg, defaultCompleteDriverRegisters, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_true]
      intro he
      have h := hEq he
      omega
    · rw [List.pairwise_ofFn]
      intro i j hij
      apply List.disjoint_left.2
      intro cell hi hj
      simp only [reg, defaultCompleteDriverRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> have he := hEq (hi.symm.trans hj) <;> omega
  change (rows ++ [spill 4, spill 5]).length = _ ∧ (rows ++ [spill 4, spill 5]).Nodup ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have hLen : rows.length = 2 * (List.ofFn reg.targets).length := flattenPair_length _ id
    simp only [List.length_append, hLen, List.length_ofFn, List.length_cons, List.length_nil]
  · refine List.nodup_append.2 ⟨hRows, by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      exact fun h => by have he := hEq h; omega, ?_⟩
    intro j hj a ha
    obtain ⟨idx, hIdx, hLow, _⟩ := hTargetIndex j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    intro h
    rcases ha with he | he <;> have h' := hEq (hIdx.symm.trans (h.trans he)) <;> omega
  · intro j hj
    change j ∈ rows ++ [spill 4, spill 5] at hj
    rw [List.mem_append] at hj
    rcases hj with hr | hr
    · obtain ⟨idx, rfl, hlo, hhi⟩ := hTargetIndex j hr
      exact ⟨driverSpillRegister_deep _ _, idx, rfl, Or.inr (Or.inr ⟨hlo, hhi⟩)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨driverSpillRegister_deep _ _, 4, rfl, Or.inl rfl⟩
      · exact ⟨driverSpillRegister_deep _ _, 5, rfl, Or.inr (Or.inl rfl)⟩

private theorem defaultCompleteMetadataRead {m w ℓ : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound : ℕ) (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hFit : J.length + 2 + (2 * m + 2) ≤ 2 ^ (w - 1))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hTwo : s.memory (-17) = BitVec.ofInt w 2) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let dest := completeDriverMetadataCells reg
    let read := readCompleteMetadataCode dest
    CodeAt P s.pc read →
    ∃ t, RunsThrough P ω (1 + 2 * (2 * m + 2)) s t ∧ t.pc = s.pc + read.length ∧ t.coin = s.coin ∧
      (∀ i : Fin m, t.memory (reg.targets i).1 = BitVec.ofInt w (targets i).num ∧
        t.memory (reg.targets i).2 = BitVec.ofNat w (targets i).den) ∧
      t.memory reg.failure.1 = BitVec.ofInt w q.num ∧ t.memory reg.failure.2 = BitVec.ofNat w q.den ∧
      (∀ j : ℤ, j ≠ -18 → j ∉ dest → t.memory j = s.memory j) := by
  intro reg dest read hCode
  obtain ⟨hLength, hDistinct, hDeep⟩ := defaultCompleteMetadataShape m literalBound
  obtain ⟨t, hRun, hPc, hCoin, hRead, hKeep⟩ := throughReadCompleteMetadata hw P ω s J targets q dest hInput
    (fun j hj => (hDeep j hj).1) hDistinct (by rwa [show dest.length = 2 * m + 2 from hLength]) hOne hTwo hCode
  let labels := flattenedRegisterPairs (List.ofFn reg.targets)
  let values := ratVecWords targets
  have hLabelsLen : labels.length = 2 * m := by
    change ((List.ofFn reg.targets).flatMap (fun p => [p.1, p.2])).length = _
    simpa only [id_eq, List.length_ofFn] using (flattenPair_length (List.ofFn reg.targets) id)
  have hValsLen : values.length = 2 * m := by
    change ((List.finRange m).flatMap (fun i => [(targets i).num, ((targets i).den : ℤ)])).length = _
    simpa only [List.length_finRange] using
      (flattenPair_length (List.finRange m) (fun i => ((targets i).num, ((targets i).den : ℤ))))
  have hLabels (i : Fin m) : labels.getD (2 * i.val) 0 = (reg.targets i).1 ∧
      labels.getD (2 * i.val + 1) 0 = (reg.targets i).2 := by
    have hi : i.val < (List.ofFn reg.targets).length := by simpa only [List.length_ofFn] using i.isLt
    simpa only [labels, flattenedRegisterPairs, id_eq, List.getElem_ofFn] using
      (flattenPair_getD (List.ofFn reg.targets) id (0 : ℤ) hi)
  have hValues (i : Fin m) : values.getD (2 * i.val) 0 = (targets i).num ∧
      values.getD (2 * i.val + 1) 0 = ((targets i).den : ℤ) := by
    have hi : i.val < (List.finRange m).length := by simpa only [List.length_finRange] using i.isLt
    have hIndex : (List.finRange m)[i.val]'hi = i := by
      apply Fin.ext
      simp
    simpa only [values, ratVecWords, ratWords, hIndex] using
      (flattenPair_getD (List.finRange m) (fun j => ((targets j).num, ((targets j).den : ℤ))) (0 : ℤ) hi)
  have hPiece (i : ℕ) (hi : i < 2 * m) : t.memory (labels.getD i 0) = BitVec.ofInt w (values.getD i 0) := by
    have hp := hRead i (by rw [show dest.length = 2 * m + 2 from hLength]; omega)
    change t.memory ((labels ++ [reg.failure.1, reg.failure.2]).getD i 0) =
      BitVec.ofInt w ((values ++ ratWords q).getD i 0) at hp
    rw [List.getD_append _ _ _ _ (hLabelsLen.symm ▸ hi),
      List.getD_append _ _ _ _ (hValsLen.symm ▸ hi)] at hp
    exact hp
  have hQ (i : ℕ) (hi : i < 2) : t.memory ([reg.failure.1, reg.failure.2].getD i 0) =
      BitVec.ofInt w ((ratWords q).getD i 0) := by
    have hp := hRead (2 * m + i) (by rw [show dest.length = 2 * m + 2 from hLength]; omega)
    change t.memory ((labels ++ [reg.failure.1, reg.failure.2]).getD (2 * m + i) 0) =
      BitVec.ofInt w ((values ++ ratWords q).getD (2 * m + i) 0) at hp
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      hLabelsLen, hValsLen, Nat.add_sub_cancel_left] at hp
    exact hp
  refine ⟨t, by simpa only [show dest.length = 2 * m + 2 from hLength] using hRun, ?_, hCoin, ?_, ?_, ?_, hKeep⟩
  · have hReadLen : read.length = 1 + 2 * dest.length := by
      have hLen : (readIndirectWordsCode (-18) (-15) dest).length = 2 * dest.length :=
        flattenPair_length dest (fun j => (Instr.load j (-18), Instr.add (-18) (-18) (-15)))
      simp only [read, readCompleteMetadataCode, List.length_append, List.length_cons, List.length_nil, hLen]
    simpa only [hReadLen, Nat.add_assoc] using hPc
  · intro i
    have hi := i.isLt
    have h₀ := hPiece (2 * i.val) (by omega)
    have h₁ := hPiece (2 * i.val + 1) (by omega)
    rw [(hLabels i).1, (hValues i).1] at h₀
    rw [(hLabels i).2, (hValues i).2, BitVec.ofInt_natCast] at h₁
    exact ⟨h₀, h₁⟩
  · exact hQ 0 (by decide)
  · exact (hQ 1 (by decide)).trans (BitVec.ofInt_natCast w q.den)

private theorem geometricLocalRegister_injective (m literalBound : ℕ) :
    Function.Injective (geometricLocalRegister m literalBound) := by
  intro a b h
  have he := driverSpillRegister_injective literalBound h
  omega

private def defaultGeometricCoordinates (m literalBound d : ℕ) : Fin (d + 1) → GeometricCoordinateWords :=
  fun i => ⟨geometricLocalRegister m literalBound (16 + 3 * i.val), geometricLocalRegister m literalBound (16 + 3 * i.val + 1),
    geometricLocalRegister m literalBound (16 + 3 * i.val + 2)⟩

private def defaultOutputCoordinates (m literalBound d : ℕ) : Fin d → ℤ × ℤ :=
  fun i => (geometricLocalRegister m literalBound (16 + 3 * m + 2 * i.val),
    geometricLocalRegister m literalBound (16 + 3 * m + 2 * i.val + 1))

private theorem outputCoordinateRegisters_nodup (m literalBound d : ℕ) :
    (flattenedRegisterPairs (List.ofFn (defaultOutputCoordinates m literalBound d))).Nodup := by
  apply List.nodup_flatMap.2
  constructor
  · intro pair h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    simp only [defaultOutputCoordinates, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, by simp⟩
    intro h
    have h' := geometricLocalRegister_injective m literalBound h
    omega
  · rw [List.pairwise_ofFn]
    intro i j hij
    apply List.disjoint_left.2
    intro word hi hj
    simp only [defaultOutputCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      have h := geometricLocalRegister_injective m literalBound (hi.symm.trans hj) <;> omega

private def defaultProfileOutputRegisters (m literalBound d : ℕ) : ProfileOutputRegisters d := by
  let g := geometricLocalRegister m literalBound
  let ptr := (defaultCompleteDriverRegisters m literalBound).outputPointer
  let cells := defaultOutputCoordinates m literalBound d
  have hDeep (j : ℕ) : g j < -31 := driverSpillRegister_deep _ _
  have hG := geometricLocalRegister_injective m literalBound
  have hPtr (j : ℕ) : g j ≠ ptr := by
    intro h
    have h' : 64 + 2 * m + j = 26 := driverSpillRegister_injective literalBound h
    omega
  have hCell (j : ℤ) (hj : j ∈ flattenedRegisterPairs (List.ofFn cells)) :
      ∃ index ≥ 16 + 3 * m, j = g index := by
    obtain ⟨pair, hp, hj'⟩ := List.mem_flatMap.1 hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    simp only [cells, defaultOutputCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with h | h
    · exact ⟨16 + 3 * m + 2 * i.val, by omega, h⟩
    · exact ⟨16 + 3 * m + 2 * i.val + 1, by omega, h⟩
  refine ⟨ptr, g 6, (g 7, g 8), (g 9, g 10), cells, driverSpillRegister_deep _ _, (hPtr 7).symm, (hPtr 8).symm,
    hDeep 7, hDeep 8, fun h => by have h' := hG h; omega, ?_, outputCoordinateRegisters_nodup m literalBound d, ?_,
    fun h => by have h' := hG h; omega, fun h => by have h' := hG h; omega⟩
  · intro j hj
    obtain ⟨index, hIndex, rfl⟩ := hCell j hj
    exact ⟨hDeep index, fun h => by have h' := hG h; omega, fun h => by have h' := hG h; omega, hPtr index⟩
  · intro j hj
    have hSafe (index : ℕ) (hi : index = 6 ∨ index = 9 ∨ index = 10) :
        g index < -31 ∧ g index ≠ ptr ∧ g index ≠ g 7 ∧ g index ≠ g 8 ∧
          g index ∉ flattenedRegisterPairs (List.ofFn cells) := by
      refine ⟨hDeep index, hPtr index, fun h => by have h' := hG h; omega, fun h => by have h' := hG h; omega, ?_⟩
      intro h
      obtain ⟨idx, hIndex, he⟩ := hCell _ h
      have h' := hG he
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hSafe 6 (by omega)
    · exact hSafe 9 (by omega)
    · exact hSafe 10 (by omega)

private def defaultGeometricBoxDriverRegisters {m : ℕ} (literalBound : ℕ) (caseInfo : ActiveEmbedding m) :
    GeometricBoxDriverRegisters caseInfo.1.val.val := by
  let d := caseInfo.1.val.val
  let global := defaultCompleteDriverRegisters m literalBound
  let g := geometricLocalRegister m literalBound
  let coords := defaultGeometricCoordinates m literalBound d
  let checks := geometricCoordinateChecks caseInfo.2 coords global.targets (global.total, global.one) (g 2, g 3) global.accuracyDenominator
  exact ⟨g 0, g 1, global.radix, global.ratio, List.ofFn coords, checks,
    List.ofFn (fun i : Fin d => coordinateFractionRegisters (coords i.castSucc)), (g 4, g 5),
    geometricGuestSuffixRegisters coords global.one global.budgetDenominator,
    global.total, global.error, global.page, global.prefixLength, global.page, global.frame, global.fuel,
    defaultProfileOutputRegisters m literalBound d⟩

private theorem defaultGeometricCoordinateCell {m literalBound d : ℕ} {j : ℤ}
    (hj : j ∈ (List.ofFn (defaultGeometricCoordinates m literalBound d)).flatMap GeometricCoordinateWords.cells) :
    ∃ i : Fin (d + 1), ∃ offset < 3, j = geometricLocalRegister m literalBound (16 + 3 * i.val + offset) := by
  obtain ⟨coord, hCoord, hCell⟩ := List.mem_flatMap.1 hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hCoord
  simp only [defaultGeometricCoordinates, GeometricCoordinateWords.cells, List.mem_cons, List.not_mem_nil, or_false] at hCell
  rcases hCell with h | h | h
  · exact ⟨i, 0, by decide, h⟩
  · exact ⟨i, 1, by decide, h⟩
  · exact ⟨i, 2, by decide, h⟩

private theorem defaultGeometricCoordinateCells_nodup (m literalBound d : ℕ) :
    ((List.ofFn (defaultGeometricCoordinates m literalBound d)).flatMap GeometricCoordinateWords.cells).Nodup := by
  let g := geometricLocalRegister m literalBound
  have hi {a b : ℕ} (h : g a = g b) : a = b := geometricLocalRegister_injective _ _ h
  apply List.nodup_flatMap.2
  constructor
  · intro coord h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    simp only [defaultGeometricCoordinates, GeometricCoordinateWords.cells, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, or_false, List.nodup_nil, and_true]
    exact ⟨fun h => by rcases h with h | h <;> have he := hi h <;> omega, fun h => by have he := hi h; omega⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    apply List.disjoint_left.2
    intro word hiWord hjWord
    simp only [defaultGeometricCoordinates, GeometricCoordinateWords.cells, List.mem_cons,
      List.not_mem_nil, or_false] at hiWord hjWord
    rcases hiWord with hiWord | hiWord | hiWord <;> rcases hjWord with hjWord | hjWord | hjWord <;>
      have he := hi (hiWord.symm.trans hjWord) <;> omega

private def completeDriverFixedCells (m literalBound : ℕ) : Set ℤ :=
  {j | (∃ index < 64 + 2 * m, index ≠ 25 ∧ index ≠ 26 ∧ j = driverSpillRegister literalBound index) ∨
    j = -15 ∨ j = -16 ∨ j = -28}

private theorem defaultDecodeGeometricBox {m w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound : ℕ) (caseInfo : ActiveEmbedding m) (ordinal B R : ℕ)
    (hB : 0 < B) (hBFit : B ≤ 2 ^ (w - 1)) (hQFit : ordinal < 2 ^ w)
    (hCounter : s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofNat w ordinal)
    (hRadix : s.memory (defaultCompleteDriverRegisters m literalBound).radix = BitVec.ofNat w B)
    (hNum : s.memory (defaultCompleteDriverRegisters m literalBound).ratio.1 = BitVec.ofNat w (1 + R))
    (hDen : s.memory (defaultCompleteDriverRegisters m literalBound).ratio.2 = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (decodeGeometricBoxCode s.pc (defaultGeometricBoxDriverRegisters literalBound caseInfo))) :
    let d := caseInfo.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    ∃ used ≤ (5 * B + 9) * (d + 1) + 5, ∃ t,
      RunsThrough P ω used s t ∧ t.pc = s.pc + (decodeGeometricBoxCode s.pc reg).length ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory reg.checks.sumRegister (0, 1) ∧
      (∀ i : Fin (d + 1), let digit := ordinal / B ^ i.val % B
        let u := defaultGeometricCoordinates m literalBound d i
        t.memory u.digit = BitVec.ofNat w digit ∧
          fractionRegisterValues t.memory (coordinateFractionRegisters u) (geometricKappaWords R digit)) ∧
      (∀ j : ℤ, (j ∈ completeDriverFixedCells m literalBound ∨ 0 ≤ j ∨ j = reg.remainingBoxes ∨
          j = reg.frameBase ∨ j = reg.output.pointer) → t.memory j = s.memory j) := by
  let d := caseInfo.1.val.val
  let g := geometricLocalRegister m literalBound
  let spill := driverSpillRegister literalBound
  let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
  have hEq {i j : ℕ} (h : spill i = spill j) : i = j := driverSpillRegister_injective _ h
  have hDeep (i : ℕ) : spill i < -31 := driverSpillRegister_deep _ _
  have hLow (i : ℕ) (hi : i < 64 + 2 * m) (j : ℕ) : spill i ≠ g j :=
    fun h => by have he : i = 64 + 2 * m + j := hEq h; omega
  have hNe {i j : ℕ} (h : i ≠ j) : g i ≠ g j :=
    fun he => h (geometricLocalRegister_injective _ _ he)
  have hSrc (j : ℤ) (hj : j ∈ [reg.remainingBoxes, reg.ratio.1, reg.ratio.2]) :
      j < -31 ∧ j ≠ reg.ordinal := by
    change j ∈ ([g 0, spill 7, spill 8] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    change j < -31 ∧ j ≠ g 1
    rcases hj with rfl | rfl | rfl
    · exact ⟨hDeep _, hNe (by decide)⟩
    · exact ⟨hDeep _, hLow _ (by omega) _⟩
    · exact ⟨hDeep _, hLow _ (by omega) _⟩
  have hCoords (j : ℤ) (hj : j ∈ reg.geometricWords.flatMap GeometricCoordinateWords.cells) :
      j < -31 ∧ j ≠ reg.ordinal ∧ j ≠ reg.radix ∧ j ≠ reg.checks.sumRegister.1 ∧ j ≠ reg.checks.sumRegister.2 := by
    obtain ⟨i, offset, _, he⟩ := defaultGeometricCoordinateCell (m := m) (literalBound := literalBound) (d := d) hj
    change j = g (16 + 3 * i.val + offset) at he
    change j < -31 ∧ j ≠ g 1 ∧ j ≠ spill 13 ∧ j ≠ g 2 ∧ j ≠ g 3
    subst j
    exact ⟨hDeep _, hNe (by omega), (hLow _ (by omega) _).symm, hNe (by omega), hNe (by omega)⟩
  have hD : reg.geometricWords.length = d + 1 := by
    change (List.ofFn (defaultGeometricCoordinates m literalBound d)).length = _
    exact List.length_ofFn
  obtain ⟨used, hu, t, hRun, hPc, hCoin, hZeroSum, hDigits, hKeep⟩ :=
    throughDecodeGeometricBox hw P ω s reg ordinal B R (hDeep _) (hDeep _) ((hLow _ (by omega) _).symm)
      hSrc hCoords (defaultGeometricCoordinateCells_nodup m literalBound d) (hDeep _) (hDeep _) (hNe (by decide))
      hB hBFit hQFit hCounter hRadix hNum hDen hOne hZero hJump hCode
  have hDigits' : List.Forall₂ (fun u i => t.memory u.digit = BitVec.ofNat w i ∧
      t.memory u.numerator = BitVec.ofNat w ((1 + R) ^ i) ∧ t.memory u.denominator = BitVec.ofNat w (R ^ i))
      (List.ofFn (defaultGeometricCoordinates m literalBound d)) (geometricDigitList B (d + 1) ordinal) := by
    rw [hD] at hDigits
    exact hDigits
  refine ⟨used, by rwa [hD] at hu, t, hRun, ?_, hCoin, hZeroSum,
    geometricDigitsInRegisters t.memory (defaultGeometricCoordinates m literalBound d) ordinal R hDigits', ?_⟩
  · rw [hPc, decodeGeometricBoxCode_length, hD]
    omega
  · intro j hj
    have hOutsideLocal (k : ℕ) (hk : 0 < k) : j ≠ g k := by
      rcases hj with h | hj | h | h | h
      · rcases h with ⟨index, hi, _, _, rfl⟩ | h | h | h
        · exact hLow index hi k
        all_goals subst j; have h' : g k < -31 := hDeep _; omega
      · have h' : g k < -31 := hDeep _
        omega
      · change j = g 0 at h
        rw [h]
        exact hNe (by omega)
      · change j = spill 25 at h
        rw [h]
        exact hLow _ (by omega) k
      · change j = spill 26 at h
        rw [h]
        exact hLow _ (by omega) k
    have hSafe : j < -22 ∨ -17 < j := by
      rcases hj with h | hj | h | h | h
      · rcases h with ⟨index, _, _, _, rfl⟩ | h | h | h
        · exact Or.inl ((driverSpillRegister_deep literalBound index).trans (by decide))
        all_goals omega
      · omega
      · have ha : j = g 0 := h
        have h' : g 0 < -31 := hDeep _
        omega
      · have ha : j = spill 25 := h
        have h' := hDeep 25
        omega
      · have ha : j = spill 26 := h
        have h' := hDeep 26
        omega
    apply hKeep j hSafe (hOutsideLocal 1 (by decide)) (hOutsideLocal 2 (by decide)) (hOutsideLocal 3 (by decide))
    intro hm
    obtain ⟨i, offset, _, h⟩ := defaultGeometricCoordinateCell (m := m) (literalBound := literalBound) (d := d) hm
    exact hOutsideLocal _ (by omega) h

private theorem forall₂_ofFnPointwise {α β : Type} {n : ℕ} (rel : α → β → Prop) (f : Fin n → α) (g : Fin n → β)
    (h : ∀ i, rel (f i) (g i)) : List.Forall₂ rel (List.ofFn f) (List.ofFn g) := by
  refine List.forall₂_iff_get.2 ⟨by simp, ?_⟩
  intro i hi hj
  have hi' : i < n := by simpa only [List.length_ofFn] using hi
  simpa using h ⟨i, hi'⟩

private theorem defaultVerifyGeometricBox {m w B R ℓ a : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound reject : ℕ) (caseInfo : ActiveEmbedding m) (hB : 0 < B) (hR : 0 < R)
    (hRatio : 1 < consecutiveRatio R hR) (hBFit : B ≤ 2 ^ (w - 1))
    (ordinal : Fin (B ^ (caseInfo.1.val.val + 1))) (J : List ℕ) (targets : Fin m → ℚ)
    (hTarget : ∀ j, targets j ≤ a * 4 ^ ℓ) (targetWords : Fin m → RationalWords)
    (hTargetValue : ∀ j, rationalWordsValue (targetWords j) = (targets j : ℝ))
    (hTargets : ∀ j, fractionRegisterValues s.memory ((defaultCompleteDriverRegisters m literalBound).targets j) (targetWords j))
    (hTotal : fractionRegisterValues s.memory ((defaultCompleteDriverRegisters m literalBound).total,
      (defaultCompleteDriverRegisters m literalBound).one) (J.sum, 1))
    (hScale : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyDenominator = BitVec.ofNat w (2 ^ ℓ))
    (hZero : s.memory (-28) = 0)
    (hSum : fractionRegisterValues s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).checks.sumRegister (0, 1))
    (hDigits : ∀ i : Fin (caseInfo.1.val.val + 1), let u := defaultGeometricCoordinates m literalBound caseInfo.1.val.val i
      let digit := (digitsOfOrdinal hB ordinal i).val
      s.memory u.digit = BitVec.ofNat w digit ∧
        fractionRegisterValues s.memory (coordinateFractionRegisters u) (geometricKappaWords R digit))
    (hTargetFit : ∀ i, validFractionComparison w (2 ^ ℓ)
      (targetWords (caseInfo.2 i), geometricKappaWords R (digitsOfOrdinal hB ordinal i).val))
    (hTotalFit : validFractionComparison w (2 ^ ℓ) ((J.sum, 1), (List.ofFn (fun i =>
      geometricKappaWords R (digitsOfOrdinal hB ordinal i).val)).foldl addRationalPair (0, 1)))
    (hCode : CodeAt P s.pc (verifyGeometricBoxCode reject (defaultGeometricBoxDriverRegisters literalBound caseInfo).checks)) :
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    let box := rawGeometricBoxOfOrdinal hB caseInfo ordinal
    ∃ used ≤ (verifyGeometricBoxCode reject reg.checks).length, ∃ t, RunsThrough P ω used s t ∧ t.coin = s.coin ∧
      (geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets box →
        t.pc = s.pc + (verifyGeometricBoxCode reject reg.checks).length) ∧
      (¬ geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets box → t.pc = reject) ∧
      (∀ j : ℤ, (j < -27 ∨ -20 < j) → j ≠ reg.checks.sumRegister.1 → j ≠ reg.checks.sumRegister.2 →
        t.memory j = s.memory j) := by
  classical
  let d := caseInfo.1.val.val
  let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
  let global := defaultCompleteDriverRegisters m literalBound
  let g := geometricLocalRegister m literalBound
  let spill := driverSpillRegister literalBound
  let u := defaultGeometricCoordinates m literalBound d
  let digit := digitsOfOrdinal hB ordinal
  let ends (i : Fin (d + 1)) := geometricKappaWords R (digit i).val
  let box := rawGeometricBoxOfOrdinal hB caseInfo ordinal
  let comparisons := List.ofFn (fun i : Fin (d + 1) => (targetWords (caseInfo.2 i), ends i))
  have hG {x y : ℕ} (h : x ≠ y) : g x ≠ g y := fun he => h (geometricLocalRegister_injective _ _ he)
  have hDeep (n : ℕ) : spill n < -31 := driverSpillRegister_deep _ _
  have hDifferent (n : ℕ) (hn : n < 64 + 2 * m) (k : ℕ) : spill n ≠ g k := by
    intro h
    have he : n = 64 + 2 * m + k := driverSpillRegister_injective literalBound h
    omega
  have hWordNat (i : Fin (d + 1)) : (s.memory (u i).digit).toNat = (digit i).val := by
    rw [(hDigits i).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact (digit i).isLt.trans_le (hBFit.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hOrderPairs (p : ℤ × ℤ) (hp : p ∈ reg.checks.order) :
      ∃ i j : Fin (d + 1), p = ((u i).digit, (u j).digit) := by
    change p ∈ geometricOrderRegisters u at hp
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
    by_cases h : i ≤ j
    · exact ⟨i, j, by simpa only [if_pos h, List.mem_singleton] using hj⟩
    · simp [h] at hj
  have hOrderDeep (p : ℤ × ℤ) (hp : p ∈ reg.checks.order) : p.1 < -31 ∧ p.2 < -31 := by
    obtain ⟨i, j, rfl⟩ := hOrderPairs p hp
    exact ⟨hDeep _, hDeep _⟩
  have hOrderFit (p : ℤ × ℤ) (hp : p ∈ reg.checks.order) :
      (s.memory p.1).toNat < 2 ^ (w - 1) ∧ (s.memory p.2).toNat < 2 ^ (w - 1) := by
    obtain ⟨i, j, rfl⟩ := hOrderPairs p hp
    simpa only [hWordNat] using ⟨(digit i).isLt.trans_le hBFit, (digit j).isLt.trans_le hBFit⟩
  have hBoundsDeep (p : (ℤ × ℤ) × (ℤ × ℤ)) (hp : p ∈ reg.checks.targetBounds) :
      ∀ j ∈ [p.1.1, p.1.2, p.2.1, p.2.2], j < -31 := by
    obtain ⟨i : Fin (d + 1), rfl⟩ := List.mem_ofFn.1 hp
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact hDeep _
  have hBounds : List.Forall₂ (compareFractionRegisters s.memory) reg.checks.targetBounds comparisons := by
    refine forall₂_ofFnPointwise _ _ _ ?_
    intro i
    exact ⟨hTargets (caseInfo.2 i), (hDigits i).2⟩
  have hFit (value : RationalWords × RationalWords) (hVal : value ∈ comparisons) :
      validFractionComparison w (2 ^ ℓ) value := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hVal
    exact hTargetFit i
  have hEndDeep (j : ℤ) (hj : j ∈ flattenedRegisterPairs reg.checks.lowerEnds) :
      j < -31 ∧ j ≠ reg.checks.sumRegister.1 ∧ j ≠ reg.checks.sumRegister.2 := by
    obtain ⟨pair, hp, hCell⟩ := List.mem_flatMap.1 hj
    obtain ⟨i : Fin (d + 1), rfl⟩ := List.mem_ofFn.1 hp
    simp only [coordinateFractionRegisters, u, defaultGeometricCoordinates, List.mem_cons, List.not_mem_nil,
      or_false] at hCell
    rcases hCell with he | he
    · change j = g (16 + 3 * i.val + 1) at he
      subst j
      exact ⟨hDeep _, hG (by omega), hG (by omega)⟩
    · change j = g (16 + 3 * i.val + 2) at he
      subst j
      exact ⟨hDeep _, hG (by omega), hG (by omega)⟩
  have hEnds : List.Forall₂ (fractionRegisterValues s.memory) reg.checks.lowerEnds (List.ofFn ends) := by
    refine forall₂_ofFnPointwise _ _ _ ?_
    intro i
    exact (hDigits i).2
  have hTotalDeep (j : ℤ) (hj : j ∈ [reg.checks.scaleRegister, reg.checks.totalRegister.1, reg.checks.totalRegister.2]) :
      j < -31 ∧ j ≠ reg.checks.sumRegister.1 ∧ j ≠ reg.checks.sumRegister.2 := by
    change j ∈ ([spill 19, spill 3, spill 6] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    change j < -31 ∧ j ≠ g 2 ∧ j ≠ g 3
    rcases hj with rfl | rfl | rfl <;> exact ⟨hDeep _, hDifferent _ (by omega) _, hDifferent _ (by omega) _⟩
  have hCorrect : geometricBoxTestsPass s.memory reg.checks.order comparisons (List.ofFn ends) (J.sum, 1) (2 ^ ℓ) ↔
      geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets box := by
    exact geometricCoordinateTestsCorrect s.memory _ hRatio box caseInfo.1.property caseInfo.2.injective J targets
      hTarget u targetWords ends hWordNat hTargetValue (fun i => geometricKappaWords_value R hR _) (fun i => pow_pos hR _)
  obtain ⟨used, hUsed, t, hRun, hCoin, hPc, _, hKeep⟩ :=
    throughVerifyGeometricBox hw P ω s reject reg.checks comparisons (List.ofFn ends) (J.sum, 1) (2 ^ ℓ)
      hOrderDeep hOrderFit hBoundsDeep hBounds hFit hEndDeep hEnds (hDeep _) (hDeep _) (hG (by decide))
      hSum hTotalDeep hTotal hTotalFit hScale hZero hCode
  exact ⟨used, hUsed, t, hRun, hCoin, fun h => by rw [hPc, if_pos (hCorrect.2 h)],
    fun h => by rw [hPc, if_neg (fun h' => h (hCorrect.1 h'))], hKeep⟩

private theorem throughDefaultBoxTests {m w B R ℓ a : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound reject : ℕ) (caseInfo : ActiveEmbedding m) (hB : 0 < B) (hR : 0 < R)
    (hRatio : 1 < consecutiveRatio R hR) (hBFit : B ≤ 2 ^ (w - 1))
    (ordinal : Fin (B ^ (caseInfo.1.val.val + 1))) (hOrdFit : ordinal.val < 2 ^ w)
    (J : List ℕ) (targets : Fin m → ℚ) (hTarget : ∀ j, targets j ≤ a * 4 ^ ℓ)
    (targetWords : Fin m → RationalWords)
    (hTargetValue : ∀ j, rationalWordsValue (targetWords j) = (targets j : ℝ))
    (hTargets : ∀ j, fractionRegisterValues s.memory ((defaultCompleteDriverRegisters m literalBound).targets j) (targetWords j))
    (hTotal : fractionRegisterValues s.memory ((defaultCompleteDriverRegisters m literalBound).total,
      (defaultCompleteDriverRegisters m literalBound).one) (J.sum, 1))
    (hScale : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyDenominator = BitVec.ofNat w (2 ^ ℓ))
    (hCounter : s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofNat w ordinal.val)
    (hRadix : s.memory (defaultCompleteDriverRegisters m literalBound).radix = BitVec.ofNat w B)
    (hNum : s.memory (defaultCompleteDriverRegisters m literalBound).ratio.1 = BitVec.ofNat w (1 + R))
    (hDen : s.memory (defaultCompleteDriverRegisters m literalBound).ratio.2 = BitVec.ofNat w R)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0)
    (hTargetFit : ∀ i, validFractionComparison w (2 ^ ℓ)
      (targetWords (caseInfo.2 i), geometricKappaWords R (digitsOfOrdinal hB ordinal i).val))
    (hTotalFit : validFractionComparison w (2 ^ ℓ) ((J.sum, 1), (List.ofFn (fun i =>
      geometricKappaWords R (digitsOfOrdinal hB ordinal i).val)).foldl addRationalPair (0, 1)))
    (hCode : let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
      CodeAt P s.pc (decodeGeometricBoxCode s.pc reg ++ verifyGeometricBoxCode reject reg.checks)) :
    let d := caseInfo.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    let box := rawGeometricBoxOfOrdinal hB caseInfo ordinal
    let span := (decodeGeometricBoxCode s.pc reg).length + (verifyGeometricBoxCode 0 reg.checks).length
    ∃ used ≤ (5 * B + 9) * (d + 1) + 5 + (verifyGeometricBoxCode 0 reg.checks).length, ∃ t,
      RunsThrough P ω used s t ∧ t.coin = s.coin ∧
      (geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets box → t.pc = s.pc + span) ∧
      (¬ geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets box → t.pc = reject) ∧
      (∀ i : Fin (d + 1), fractionRegisterValues t.memory
        (coordinateFractionRegisters (defaultGeometricCoordinates m literalBound d i))
        (geometricKappaWords R (digitsOfOrdinal hB ordinal i).val)) ∧
      (∀ j : ℤ, (j ∈ completeDriverFixedCells m literalBound ∨ 0 ≤ j ∨ j = reg.remainingBoxes ∨
        j = reg.frameBase ∨ j = reg.output.pointer) → t.memory j = s.memory j) := by
  let d := caseInfo.1.val.val
  let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
  let spill := driverSpillRegister literalBound
  let g := geometricLocalRegister m literalBound
  let global := defaultCompleteDriverRegisters m literalBound
  let coords := defaultGeometricCoordinates m literalBound d
  obtain ⟨hDecode, hCheck⟩ := hCode.split
  obtain ⟨used₀, hUsed₀, mid, hRun₀, hPc, hCoin₀, hSum, hDigits, hKeep₀⟩ :=
    defaultDecodeGeometricBox hw P ω s literalBound caseInfo ordinal.val B R hB hBFit hOrdFit
      hCounter hRadix hNum hDen hOne hZero hJump hDecode
  have hCheck' : CodeAt P mid.pc (verifyGeometricBoxCode reject reg.checks) := by rwa [hPc]
  have hFixed (index : ℕ) (hi : index < 64 + 2 * m) (hf : index ≠ 25) (hp : index ≠ 26) :
      mid.memory (spill index) = s.memory (spill index) :=
    hKeep₀ _ (Or.inl (Or.inl ⟨index, hi, hf, hp, rfl⟩))
  have hTargets' (i : Fin m) : fractionRegisterValues mid.memory (global.targets i) (targetWords i) :=
    ⟨(hFixed _ (by have hi := i.isLt; omega) (by omega) (by omega)).trans (hTargets i).1,
      (hFixed _ (by have hi := i.isLt; omega) (by omega) (by omega)).trans (hTargets i).2⟩
  have hTotal' : fractionRegisterValues mid.memory (global.total, global.one) (J.sum, 1) :=
    ⟨(hFixed 3 (by omega) (by decide) (by decide)).trans hTotal.1,
      (hFixed 6 (by omega) (by decide) (by decide)).trans hTotal.2⟩
  obtain ⟨used₁, hUsed₁, t, hRun₁, hCoin₁, hAccepted, hRejected, hKeep₁⟩ :=
    defaultVerifyGeometricBox hw P ω mid literalBound reject caseInfo hB hR hRatio hBFit ordinal J targets hTarget targetWords
      hTargetValue hTargets' hTotal' ((hFixed 19 (by omega) (by decide) (by decide)).trans hScale)
      ((hKeep₀ _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))).trans hZero) hSum hDigits hTargetFit hTotalFit hCheck'
  have hLen : (verifyGeometricBoxCode reject reg.checks).length = (verifyGeometricBoxCode 0 reg.checks).length :=
    verifyGeometricBoxCode_length_eq _ _ _
  have hDeep (i : ℕ) : spill i < -31 := driverSpillRegister_deep _ _
  have hDifferent (n : ℕ) (hn : n < 64 + 2 * m) (k : ℕ) : spill n ≠ g k := by
    intro h
    have he : n = 64 + 2 * m + k := driverSpillRegister_injective literalBound h
    omega
  have hLocal (i k : ℕ) (h : i ≠ k) : g i ≠ g k := fun he => h (geometricLocalRegister_injective _ _ he)
  have hPres (i : ℕ) (hi : i < 64 + 2 * m) : t.memory (spill i) = mid.memory (spill i) :=
    hKeep₁ _ (Or.inl (by have h := hDeep i; omega)) (hDifferent i hi 2) (hDifferent i hi 3)
  have hPresCoord (i : ℕ) (hi : 16 ≤ i) : t.memory (g i) = mid.memory (g i) :=
    hKeep₁ _ (Or.inl (by have h : g i < -31 := hDeep _; omega)) (hLocal i 2 (by omega)) (hLocal i 3 (by omega))
  refine ⟨used₀ + used₁, Nat.add_le_add hUsed₀ (hLen ▸ hUsed₁), t, hRun₀.trans hRun₁, hCoin₁.trans hCoin₀, ?_,
    hRejected, ?_, ?_⟩
  · intro h
    rw [hAccepted h, hPc, hLen]
    exact Nat.add_assoc _ _ _
  · intro i
    exact ⟨(hPresCoord _ (by omega)).trans (hDigits i).2.1, (hPresCoord _ (by omega)).trans (hDigits i).2.2⟩
  · intro j hj
    refine (show t.memory j = mid.memory j from ?_).trans (hKeep₀ j hj)
    have hShallow (h : -31 ≤ j) (hSafe : j < -27 ∨ -20 < j) : t.memory j = mid.memory j :=
      hKeep₁ j hSafe (fun h' => by have ha : g 2 < -31 := hDeep _; change j = g 2 at h'; omega)
        (fun h' => by have ha : g 3 < -31 := hDeep _; change j = g 3 at h'; omega)
    rcases hj with hj | hj | hj | hj | hj
    · rcases hj with ⟨idx, hIdx, _, _, rfl⟩ | rfl | rfl | rfl
      · exact hPres idx hIdx
      · exact hShallow (by decide) (Or.inr (by decide))
      · exact hShallow (by decide) (Or.inr (by decide))
      · exact hShallow (by decide) (Or.inl (by decide))
    · exact hShallow (by omega) (Or.inr (by omega))
    · change j = g 0 at hj
      subst j
      exact hKeep₁ _ (Or.inl (by have h : g 0 < -31 := hDeep _; omega)) (hLocal 0 2 (by decide)) (hLocal 0 3 (by decide))
    · change j = spill 25 at hj
      rw [hj]
      exact hPres _ (by omega)
    · change j = spill 26 at hj
      rw [hj]
      exact hPres _ (by omega)

private theorem defaultPrepareGeometricCall {m w R : ℕ} (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound : ℕ) (caseInfo : ActiveEmbedding m) (hR : 0 < R)
    (digit : Fin (caseInfo.1.val.val + 1) → ℕ) (total error frame v len fuel p : ℕ)
    (hDigits : ∀ i : Fin (caseInfo.1.val.val + 1), let u := defaultGeometricCoordinates m literalBound caseInfo.1.val.val i
      fractionRegisterValues s.memory (coordinateFractionRegisters u) (geometricKappaWords R (digit i)))
    (hTotal : s.memory (defaultCompleteDriverRegisters m literalBound).total = BitVec.ofNat w total)
    (hError : s.memory (defaultCompleteDriverRegisters m literalBound).error = BitVec.ofNat w error)
    (hFrame : s.memory (defaultCompleteDriverRegisters m literalBound).frame = BitVec.ofNat w frame)
    (hPage : s.memory (defaultCompleteDriverRegisters m literalBound).page = BitVec.ofNat w (2 ^ v))
    (hLen : s.memory (defaultCompleteDriverRegisters m literalBound).prefixLength = BitVec.ofNat w len)
    (hFuel : s.memory (defaultCompleteDriverRegisters m literalBound).fuel = BitVec.ofNat w fuel)
    (hLiteralOne : s.memory (defaultCompleteDriverRegisters m literalBound).one = BitVec.ofInt w 1)
    (hBudget : s.memory (defaultCompleteDriverRegisters m literalBound).budgetDenominator = BitVec.ofNat w (2 ^ p))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hZero : s.memory (-28) = 0)
    (hCode : CodeAt P s.pc (prepareGeometricCallCode (defaultGeometricBoxDriverRegisters literalBound caseInfo))) :
    let d := caseInfo.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    let shift := profileShiftPair total error
      ((List.ofFn (fun i : Fin d => geometricKappaWords R (digit i.castSucc))).foldl addRationalPair (0, 1))
    let suffix := ratVecWords (fun i : Fin d => (consecutiveRatio R hR) ^ digit i.castSucc) ++ ratWords (dyadicBudgetRational p)
    ∃ t, RunsThrough P ω (15 + 10 * d) s t ∧ t.pc = s.pc + (prepareGeometricCallCode reg).length ∧ t.coin = s.coin ∧
      fractionRegisterValues t.memory reg.output.shift shift ∧
      reg.inputSuffix.map t.memory = suffix.map (BitVec.ofInt w) ∧
      t.memory (-1) = BitVec.ofNat w frame ∧ t.memory (-2) = BitVec.ofNat w (2 ^ v) ∧
      t.memory (-18) = BitVec.ofInt w (len : ℤ) ∧ t.memory (-19) = BitVec.ofInt w ((2 ^ v : ℕ) : ℤ) ∧
      t.memory (-20) = BitVec.ofInt w (frame : ℤ) ∧ t.memory (-21) = BitVec.ofInt w ((frame + len : ℕ) : ℤ) ∧
      t.memory (-30) = BitVec.ofNat w fuel ∧ t.memory (-17) = BitVec.ofNat w 2 ∧
      (∀ j : ℤ, (j ∈ completeDriverFixedCells m literalBound ∨ 0 ≤ j ∨ j = reg.remainingBoxes ∨
        j = reg.frameBase ∨ j = reg.output.pointer) → t.memory j = s.memory j) := by
  let d := caseInfo.1.val.val
  let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
  let global := defaultCompleteDriverRegisters m literalBound
  let spill := driverSpillRegister literalBound
  let g := geometricLocalRegister m literalBound
  let u := defaultGeometricCoordinates m literalBound d
  let projected := List.ofFn (fun i : Fin d => geometricKappaWords R (digit i.castSucc))
  have hG {x y : ℕ} (h : x ≠ y) : g x ≠ g y := fun he => h (geometricLocalRegister_injective _ _ he)
  have hDeep (n : ℕ) : spill n < -31 := driverSpillRegister_deep _ _
  have hDifferent (n : ℕ) (hn : n < 64 + 2 * m) (k : ℕ) : spill n ≠ g k := by
    intro h
    have he : n = 64 + 2 * m + k := driverSpillRegister_injective literalBound h
    omega
  have hTerms (j : ℤ) (hj : j ∈ flattenedRegisterPairs reg.projectedKappas) :
      ∃ k ≥ 16, j = g k := by
    obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 hj
    obtain ⟨i : Fin d, rfl⟩ := List.mem_ofFn.1 ha
    simp only [coordinateFractionRegisters, defaultGeometricCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with he | he
    · exact ⟨_, by omega, he⟩
    · exact ⟨_, by omega, he⟩
  have hTermsDeep (j : ℤ) (hj : j ∈ flattenedRegisterPairs reg.projectedKappas) :
      j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2 := by
    obtain ⟨k, hk, rfl⟩ := hTerms j hj
    exact ⟨hDeep _, hG (by omega), hG (by omega)⟩
  have hTermValues : List.Forall₂ (fractionRegisterValues s.memory) reg.projectedKappas projected :=
    forall₂_ofFnPointwise _ _ _ (fun i : Fin d => hDigits i.castSucc)
  have hSpillSafe (j : ℤ) (hj : ∃ idx < 64 + 2 * m, j = spill idx) : j < -31 ∧
      j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2 ∧ j ≠ reg.output.shift.1 ∧ j ≠ reg.output.shift.2 := by
    obtain ⟨idx, hIdx, rfl⟩ := hj
    exact ⟨hDeep _, hDifferent idx hIdx _, hDifferent idx hIdx _, hDifferent idx hIdx _, hDifferent idx hIdx _⟩
  have hScalars (j : ℤ) (hj : j ∈ [reg.total, reg.error]) : j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2 := by
    change j ∈ ([spill 3, spill 23] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have h : ∃ idx < 64 + 2 * m, j = spill idx := by
      rcases hj with rfl | rfl
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨23, by omega, rfl⟩
    exact ⟨(hSpillSafe j h).1, (hSpillSafe j h).2.1, (hSpillSafe j h).2.2.1⟩
  have hMeta (j : ℤ) (hj : j ∈ [reg.frameBase, reg.pageSize, reg.prefixLength, reg.archive, reg.fuel]) :
      j < -31 ∧ j ≠ reg.projectedSum.1 ∧ j ≠ reg.projectedSum.2 ∧ j ≠ reg.output.shift.1 ∧ j ≠ reg.output.shift.2 := by
    apply hSpillSafe
    change j ∈ ([spill 25, spill 18, spill 2, spill 18, spill 24] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, by omega, rfl⟩
    · exact ⟨18, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨18, by omega, rfl⟩
    · exact ⟨24, by omega, rfl⟩
  obtain ⟨t, hRun, hPc, hCoin, hShift, hBase, hSize, hLen', hArchive, hDst, hTail, hLimit, hTwo, hKeep⟩ :=
    throughPrepareGeometricCall P ω s reg projected total error frame (2 ^ v) len (2 ^ v) fuel
      (hG (by decide)) (hDeep _) (hDeep _) hTermsDeep hTermValues (hG (by decide)) ⟨hG (by decide), hG (by decide)⟩
      hScalars hMeta hTotal hError hFrame hPage hLen hPage hFuel hZero hOne hCode
  have hRelated (j : ℤ) (hj : j ∈ completeDriverFixedCells m literalBound ∨ 0 ≤ j ∨ j = reg.remainingBoxes ∨
      j = reg.frameBase ∨ j = reg.output.pointer) : t.memory j = s.memory j := by
    have hUse (idx : ℕ) (hi : idx < 64 + 2 * m) : t.memory (spill idx) = s.memory (spill idx) := by
      obtain ⟨ha, hb, hc, hd, he⟩ := hSpillSafe (spill idx) ⟨idx, hi, rfl⟩
      exact hKeep _ (Or.inl ha) hb hc hd he
    have hShallow (h : -31 ≤ j) (hs : j < -31 ∨ 0 ≤ j ∨ j = -15 ∨ j = -16 ∨ j = -28) :
        t.memory j = s.memory j := by
      have hNe (n : ℕ) : j ≠ g n := by have hd : g n < -31 := hDeep _; omega
      exact hKeep j hs (hNe _) (hNe _) (hNe _) (hNe _)
    rcases hj with hj | hj | hj | hj | hj
    · rcases hj with ⟨index, hi, _, _, rfl⟩ | rfl | rfl | rfl
      · exact hUse index hi
      · exact hShallow (by decide) (by simp)
      · exact hShallow (by decide) (by simp)
      · exact hShallow (by decide) (by simp)
    · exact hShallow (by omega) (Or.inr (Or.inl hj))
    · change j = g 0 at hj
      subst j
      exact hKeep _ (Or.inl (hDeep _)) (hG (by decide)) (hG (by decide)) (hG (by decide)) (hG (by decide))
    · change j = spill 25 at hj
      rw [hj]
      exact hUse _ (by omega)
    · change j = spill 26 at hj
      rw [hj]
      exact hUse _ (by omega)
  have hKappa (i : Fin (d + 1)) :
      fractionRegisterValues t.memory (coordinateFractionRegisters (u i)) (geometricKappaWords R (digit i)) := by
    have hk (n : ℕ) (hn : 16 ≤ n) : t.memory (g n) = s.memory (g n) :=
      hKeep _ (Or.inl (hDeep _)) (hG (by omega)) (hG (by omega)) (hG (by omega)) (hG (by omega))
    exact ⟨(hk _ (by omega)).trans (hDigits i).1, (hk _ (by omega)).trans (hDigits i).2⟩
  have hWordOne : t.memory global.one = BitVec.ofInt w 1 :=
    (hRelated _ (Or.inl (Or.inl ⟨6, by omega, by decide, by decide, rfl⟩))).trans hLiteralOne
  have hWordBudget : t.memory global.budgetDenominator = BitVec.ofNat w (2 ^ p) :=
    (hRelated _ (Or.inl (Or.inl ⟨16, by omega, by decide, by decide, rfl⟩))).trans hBudget
  have hSuffix := geometricGuestSuffixValues t.memory u digit R hR p global.one global.budgetDenominator hKappa hWordOne hWordBudget
  have hLenProjected : reg.projectedKappas.length = d := by
    change (List.ofFn fun i : Fin d => coordinateFractionRegisters (u i.castSucc)).length = d
    exact List.length_ofFn
  exact ⟨t, by rwa [hLenProjected] at hRun, hPc, hCoin, hShift, hSuffix, hBase, hSize, hLen', hArchive,
    hDst, hTail, hLimit, hTwo, hRelated⟩

private theorem defaultGuestStableCells {w m : ℕ}
    (literalBound : ℕ) (caseInfo : ActiveEmbedding m) (guest : List Instr)
    (hLiteral : ∀ a ∈ guest.flatMap instructionAddresses, a.natAbs ≤ literalBound)
    (before after : ℤ → BitVec w)
    (hPres : let reg := (defaultGeometricBoxDriverRegisters literalBound caseInfo).output
      ∀ j : ℤ, j < -31 → j ≠ reg.remaining → j ≠ reg.pointer → j ≠ reg.accumulator.1 →
        j ≠ reg.accumulator.2 → j ∉ flattenedRegisterPairs (List.ofFn reg.coordinates) →
        (∀ a ∈ guest.flatMap instructionAddresses, j ≠ guestLiteralCell a) → after j = before j) :
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    (∀ index < 64 + 2 * m, index ≠ 26 → after (driverSpillRegister literalBound index) = before (driverSpillRegister literalBound index)) ∧
      after reg.remainingBoxes = before reg.remainingBoxes := by
  let d := caseInfo.1.val.val
  let outReg := (defaultGeometricBoxDriverRegisters literalBound caseInfo).output
  let spill := driverSpillRegister literalBound
  let g := geometricLocalRegister m literalBound
  have hG {i j : ℕ} (h : i ≠ j) : g i ≠ g j := fun he => h (geometricLocalRegister_injective _ _ he)
  have hDistinct (n : ℕ) (hn : n < 64 + 2 * m) (k : ℕ) : spill n ≠ g k := by
    intro h
    have he : n = 64 + 2 * m + k := driverSpillRegister_injective literalBound h
    omega
  have hOutputIndex {j : ℤ} (hj : j ∈ flattenedRegisterPairs (List.ofFn outReg.coordinates)) :
      ∃ k ≥ 16, j = g k := by
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hj
    obtain ⟨i : Fin d, rfl⟩ := List.mem_ofFn.1 hp
    change j ∈ [g (16 + 3 * m + 2 * i.val), g (16 + 3 * m + 2 * i.val + 1)] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h
    · exact ⟨_, by omega, h⟩
    · exact ⟨_, by omega, h⟩
  have hSafe (i : ℕ) (a : ℤ) (ha : a ∈ guest.flatMap instructionAddresses) : spill i ≠ guestLiteralCell a :=
    driverSpillRegister_notLiteral (hLiteral a ha)
  constructor
  · intro i hi hp
    change after (spill i) = before (spill i)
    apply hPres _ (driverSpillRegister_deep _ _) (hDistinct i hi 6)
      (fun he => hp (driverSpillRegister_injective literalBound he))
      (hDistinct i hi 7) (hDistinct i hi 8) _ (hSafe i)
    intro h
    obtain ⟨k, _, hk⟩ := hOutputIndex h
    exact hDistinct i hi k hk
  · change after (g 0) = before (g 0)
    apply hPres _ (driverSpillRegister_deep _ _) (hG (by decide)) ((hDistinct 26 (by omega) 0).symm)
      (hG (by decide)) (hG (by decide)) _ (hSafe _)
    intro h
    obtain ⟨k, hk, eq⟩ := hOutputIndex h
    exact hG (by omega) eq

private structure CompleteDriverMemory {w m : ℕ} (literalBound : ℕ) (globalMemory : ℤ → BitVec w)
    (page base : ℕ) (input : List ℤ) (rows : List (Fin m → ℝ)) (memory : ℤ → BitVec w) : Prop where
  lower : DriverFrameMemory memory page base input rows
  frame : memory (defaultCompleteDriverRegisters m literalBound).frame = BitVec.ofNat w base
  cursor : memory (defaultCompleteDriverRegisters m literalBound).outputPointer =
    BitVec.ofInt w (outputRowStart m rows.length : ℤ)
  fixedWords : ∀ i < 64 + 2 * m, i ≠ 25 → i ≠ 26 →
    memory (driverSpillRegister literalBound i) = globalMemory (driverSpillRegister literalBound i)
  one : memory (-15) = BitVec.ofInt w 1
  jump : (memory (-16)).toInt < 0
  zero : memory (-28) = 0

private theorem CompleteDriverMemory.copyUnchanged {w m : ℕ} {literalBound page base : ℕ} {globalMemory memory next : ℤ → BitVec w}
    {input : List ℤ} {rows : List (Fin m → ℝ)} (h : CompleteDriverMemory literalBound globalMemory page base input rows memory)
    (hKeep : ∀ j : ℤ, j ∈ completeDriverFixedCells m literalBound ∨ 0 ≤ j ∨
      j = (defaultCompleteDriverRegisters m literalBound).frame ∨
      j = (defaultCompleteDriverRegisters m literalBound).outputPointer → next j = memory j) :
    CompleteDriverMemory literalBound globalMemory page base input rows next := by
  refine ⟨h.lower.copyAtSameFrame (fun j hj => hKeep j (Or.inr (Or.inl hj))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hKeep _ (Or.inr (Or.inr (Or.inl rfl)))).trans h.frame
  · exact (hKeep _ (Or.inr (Or.inr (Or.inr rfl)))).trans h.cursor
  · intro i hi hf hc
    exact (hKeep _ (Or.inl (Or.inl ⟨i, hi, hf, hc, rfl⟩))).trans (h.fixedWords i hi hf hc)
  · exact (hKeep _ (Or.inl (Or.inr (Or.inl rfl)))).trans h.one
  · rw [hKeep (-16) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))]
    exact h.jump
  · exact (hKeep _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))).trans h.zero

private theorem CompleteDriverMemory.afterGuest {w m page base literalBound : ℕ}
    {globalMemory memory next : ℤ → BitVec w} {input : List ℤ} {rows extra : List (Fin m → ℝ)}
    (h : CompleteDriverMemory literalBound globalMemory page base input rows memory)
    (hInput : page + input.length ≤ base) (hFit : outputRowStart m (rows.length + extra.length) ≤ page)
    (hPage : 0 < page) (hBase : page ≤ base)
    (hKeep : ∀ j : ℤ, 0 ≤ j → j < base → (j < (outputRowStart m rows.length : ℤ) ∨
      (outputRowStart m (rows.length + extra.length) : ℤ) ≤ j) → next j = memory j)
    (hWrite : ∀ i (hi : i < extra.length), outRatVec m next (rows.length + i) = extra[i])
    (hDeep : ∀ i < 64 + 2 * m, i ≠ 26 → next (driverSpillRegister literalBound i) = memory (driverSpillRegister literalBound i))
    (hCursor : next (defaultCompleteDriverRegisters m literalBound).outputPointer =
      BitVec.ofInt w (outputRowStart m (rows.length + extra.length) : ℤ))
    (hOne : next (-15) = BitVec.ofInt w 1) (hZero : next (-28) = 0) (hJump : (next (-16)).toInt < 0) :
    let frameReg := (defaultCompleteDriverRegisters m literalBound).frame
    let out j := if j = frameReg then BitVec.ofNat w (base - page) else next j
    CompleteDriverMemory literalBound globalMemory page (base - page) input (rows ++ extra) out := by
  let frameReg := (defaultCompleteDriverRegisters m literalBound).frame
  let out (j : ℤ) := if j = frameReg then BitVec.ofNat w (base - page) else next j
  have hAt : frameReg < -31 := driverSpillRegister_deep _ _
  have hOutside (j : ℤ) (hj : -31 ≤ j) : out j = next j := if_neg (by omega)
  have hRows := h.lower.advance hInput hFit hPage hBase hKeep hWrite
  refine ⟨hRows.copyAtSameFrame (fun j hj => hOutside j (by omega)), if_pos rfl, ?_, ?_,
    (hOutside _ (by decide)).trans hOne, ?_, (hOutside _ (by decide)).trans hZero⟩
  · rw [List.length_append]
    change (if driverSpillRegister literalBound 26 = frameReg then _ else next (driverSpillRegister literalBound 26)) = _
    rw [if_neg (by intro he; have hh : 26 = 25 := driverSpillRegister_injective literalBound he; omega)]
    exact hCursor
  · intro i hi hf hp
    have hNe : driverSpillRegister literalBound i ≠ frameReg := fun he => hf (driverSpillRegister_injective literalBound he)
    exact (if_neg hNe).trans ((hDeep i hi hp).trans (h.fixedWords i hi hf hp))
  · change (out (-16)).toInt < 0
    rwa [hOutside (-16) (by decide)]

private noncomputable def recordedGuestRows {m d v : ℕ} (embedding : Fin (d + 1) ↪ Fin m)
    (shift : RationalWords) (memory : ℤ → BitVec v) : List (Fin m → ℝ) :=
  List.ofFn fun i : Fin (outCount memory) => restoredWordProfile embedding shift (guestProfileWordPair memory i.val)

private theorem recordedGuestRows_length {m d v : ℕ} (embedding : Fin (d + 1) ↪ Fin m)
    (shift : RationalWords) (memory : ℤ → BitVec v) :
    (recordedGuestRows embedding shift memory).length = outCount memory := List.length_ofFn

private theorem recordedGuestRows_values {m d v : ℕ} (embedding : Fin (d + 1) ↪ Fin m)
    (shift : RationalWords) (memory : ℤ → BitVec v) :
    {x | x ∈ recordedGuestRows embedding shift memory} =
      {x | ∃ i < outCount memory, x = restoredWordProfile embedding shift (guestProfileWordPair memory i)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hx
    exact ⟨i.val, i.isLt, hi.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩

private theorem recordedGuestRows_matchRestore {m B R ℓ a v : ℕ} (hR : 0 < R)
    (J : List ℕ) (targets : Fin m → ℚ) (A : ℕ) (guest : ℤ → BitVec v)
    (c : AcceptedGeometricBox (consecutiveRatio R hR) ℓ a B J targets) :
    let d := c.val.1.val
    let projected := List.ofFn (fun i : Fin d => geometricKappaWords R (c.val.2.2 i.castSucc).val)
    let shift := profileShiftPair J.sum A (projected.foldl addRationalPair (0, 1))
    {x | x ∈ recordedGuestRows (geometricBoxEmbedding c) shift guest} = restoreGeometricBox A c '' outRatSet d guest := by
  intro d projected shift
  have hPos (Rword : RationalWords) (h : Rword ∈ projected) : 0 < Rword.2 := by
    obtain ⟨i : Fin d, rfl⟩ := List.mem_ofFn.1 h
    exact pow_pos hR _
  obtain ⟨hSum, hDen⟩ := addPlacedFractionsValue (0, 1) projected (by decide) hPos
  have hSum' : rationalWordsValue (projected.foldl addRationalPair (0, 1)) =
      ∑ i : Fin d, (rawBoxKappa (consecutiveRatio R hR) c.val i.castSucc : ℝ) := by
    rw [hSum]
    change rationalWordsValue (0, 1) + (List.map rationalWordsValue (List.ofFn _)).sum = _
    rw [List.map_ofFn, Fin.sum_ofFn, show rationalWordsValue (0, 1) = 0 by simp [rationalWordsValue], zero_add]
    exact Finset.sum_congr rfl (fun i _ => geometricKappaWords_value R hR _)
  have hShiftVal : rationalWordsValue shift = (J.sum : ℝ) + A *
      ∑ i : Fin d, (rawBoxKappa (consecutiveRatio R hR) c.val i.castSucc : ℝ) := by
    rw [profileShiftPair_value _ _ _ hDen, hSum']
  have hProfile (row : ℕ) : restoredWordProfile (geometricBoxEmbedding c) shift (guestProfileWordPair guest row) =
      restoreGeometricBox A c (outRatVec d guest row) := by
    unfold restoredWordProfile restoreGeometricBox
    rw [hShiftVal]
    change insertZeroCoordinates (geometricBoxEmbedding c) (Fin.snoc
      (fun i => rationalWordsValue (guestProfileWordPair guest row i)) _) = _
    rw [guestProfileWordPair_value]
    congr 3
    unfold geometricBoxError
    rw [← Finset.mul_sum]
    ring
    all_goals rfl
  rw [recordedGuestRows_values]
  ext y
  constructor
  · rintro ⟨row, h, rfl⟩
    exact ⟨outRatVec d guest row, ⟨row, h, rfl⟩, (hProfile row).symm⟩
  · rintro ⟨x, ⟨row, h, rfl⟩, rfl⟩
    exact ⟨row, h, (hProfile row).symm⟩

private theorem defaultGeometricSuffixSource {m : ℕ} (literalBound : ℕ) (caseInfo : ActiveEmbedding m) (j : ℤ)
    (hj : j ∈ (defaultGeometricBoxDriverRegisters literalBound caseInfo).inputSuffix) : j < -14 ∧ j ≠ -21 := by
  let d := caseInfo.1.val.val
  let spill := driverSpillRegister literalBound
  let g := geometricLocalRegister m literalBound
  have hDeep (i : ℕ) : spill i < -31 := driverSpillRegister_deep _ _
  have hG (i : ℕ) : g i < -31 := hDeep _
  have h : j < -31 := by
    change j ∈ (List.finRange d).flatMap (fun i =>
      [g (16 + 3 * i.castSucc.val + 1), g (16 + 3 * i.castSucc.val + 2)]) ++ [spill 6, spill 16] at hj
    rw [List.mem_append] at hj
    rcases hj with hj | hj
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact hG _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact hDeep _
  omega

private theorem defaultGeometricOutputSavedAddresses {m : ℕ} (literalBound : ℕ) (caseInfo : ActiveEmbedding m)
    (guest : List Instr) (hLiteral : ∀ a ∈ guest.flatMap instructionAddresses, a.natAbs ≤ literalBound) :
    let reg := (defaultGeometricBoxDriverRegisters literalBound caseInfo).output
    ∀ j ∈ [reg.pointer, reg.shift.1, reg.shift.2], ∀ a ∈ guest.flatMap instructionAddresses,
      j ≠ guestLiteralCell a := by
  intro reg j hj a ha
  change j ∈ ([driverSpillRegister literalBound 26, geometricLocalRegister m literalBound 9,
    geometricLocalRegister m literalBound 10] : List ℤ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact driverSpillRegister_notLiteral (hLiteral a ha)

private theorem completeDriverAfterFooter {w m : ℕ} (P : List Instr) (ω : Coins)
    (literalBound page base : ℕ) (caseInfo : ActiveEmbedding m) (rows : List (Fin m → ℝ)) (input : List ℤ)
    (globalMemory : ℤ → BitVec w) (s : ExecutionPoint w) (entry ordinal : ℕ)
    (hState : CompleteDriverMemory literalBound globalMemory page base input rows s.memory)
    (hCounter : s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofNat w ordinal)
    (hFooter : CodeAt P s.pc (decrementAndRepeatCode (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes entry)) :
    ∃ t, RunsThrough P ω 2 s t ∧ t.pc = entry ∧ t.coin = s.coin ∧
      CompleteDriverMemory literalBound globalMemory page base input rows t.memory ∧
      t.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofInt w ((ordinal : ℤ) - 1) := by
  let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
  let counter := reg.remainingBoxes
  have hDeep : counter < -31 := driverSpillRegister_deep _ _
  let t : ExecutionPoint w := ⟨entry, s.coin, fun j =>
    if j = counter then BitVec.ofInt w ((ordinal : ℤ) - 1) else s.memory j⟩
  have hRun : RunsThrough P ω 2 s t := throughDecrementAndRepeat P ω s counter entry (ordinal : ℤ)
    (by omega) (hCounter.trans (BitVec.ofInt_natCast _ _).symm) hState.one hState.jump hFooter
  refine ⟨t, hRun, rfl, rfl, hState.copyUnchanged ?_, if_pos rfl⟩
  intro j hj
  have hDifferent (i : ℕ) (hi : i < 64 + 2 * m) : driverSpillRegister literalBound i ≠ counter := by
    intro h
    have he : i = 64 + 2 * m + 0 := driverSpillRegister_injective literalBound h
    omega
  apply if_neg
  rcases hj with hj | hj | hj | hj
  · rcases hj with ⟨idx, hIdx, _, _, rfl⟩ | rfl | rfl | rfl
    · exact hDifferent idx hIdx
    all_goals omega
  · omega
  · change j = driverSpillRegister literalBound 25 at hj
    rw [hj]
    exact hDifferent 25 (by omega)
  · change j = driverSpillRegister literalBound 26 at hj
    rw [hj]
    exact hDifferent 26 (by omega)

private structure GeometricReplay (m : ℕ) where
  calls : ℕ
  rows : List (Fin m → ℝ)

private noncomputable def replayGeometricBox {α : Type} {m : ℕ} (accept : α → Prop)
    (emit : α → ℕ → List (Fin m → ℝ)) (state : GeometricReplay m) (box : α) : GeometricReplay m := by
  classical
  exact if accept box then ⟨state.calls + 1, state.rows ++ emit box state.calls⟩ else state

private noncomputable def passesBox {α : Type} (accept : α → Prop) (box : α) : Bool := by
  classical
  exact if accept box then true else false

private theorem replayGeometricBoxes_count {α : Type} {m : ℕ} (accept : α → Prop)
    (emit : α → ℕ → List (Fin m → ℝ)) (boxes : List α) (state : GeometricReplay m) :
    (boxes.foldl (replayGeometricBox accept emit) state).calls =
      state.calls + (boxes.filter (passesBox accept)).length := by
  classical
  induction boxes generalizing state with
  | nil => simp
  | cons box tail ih =>
    by_cases h : accept box
    · simp only [List.foldl_cons, ih, replayGeometricBox, if_pos h, List.filter_cons, passesBox,
        eq_self, if_true, List.length_cons]
      omega
    · simp only [List.foldl_cons, ih, replayGeometricBox, if_neg h, List.filter_cons, passesBox, Bool.false_eq_true, if_false]

private def remainingOrdinals (limit count : ℕ) (hCount : count ≤ limit) : List (Fin limit) :=
  ((List.finRange count).reverse).map (Fin.castLE hCount)

private noncomputable def acceptedBoxRank {α : Type} [DecidableEq α] (accept : α → Prop)
    (boxes : List α) (box : α) : ℕ :=
  ((boxes.take (boxes.idxOf box)).filter (passesBox accept)).length

private theorem acceptedBoxRank_cons {α : Type} [DecidableEq α] (accept : α → Prop) (box a : α) (boxes : List α)
    (hne : a ≠ box) :
    acceptedBoxRank accept (a :: boxes) box =
      (if passesBox accept a then 1 else 0) + acceptedBoxRank accept boxes box := by
  classical
  rw [acceptedBoxRank, List.idxOf_cons_ne _ hne, List.take_succ_cons]
  by_cases h : accept a
  · simp [passesBox, h, acceptedBoxRank, Nat.add_comm]
  · simp [passesBox, h, acceptedBoxRank]

private theorem replayGeometricBoxes_rows {α : Type} [DecidableEq α] {m : ℕ}
    (accept : α → Prop) (emit : α → ℕ → List (Fin m → ℝ)) (boxes : List α) (hBoxes : boxes.Nodup)
    (trace : GeometricReplay m) (x : Fin m → ℝ) :
    x ∈ (boxes.foldl (replayGeometricBox accept emit) trace).rows ↔
      x ∈ trace.rows ∨ ∃ box ∈ boxes, accept box ∧ x ∈ emit box (trace.calls + acceptedBoxRank accept boxes box) := by
  classical
  induction boxes generalizing trace with
  | nil => simp
  | cons a boxes ih =>
    obtain ⟨ha, hb⟩ := List.nodup_cons.1 hBoxes
    rw [List.foldl_cons, ih hb]
    have hSelf : acceptedBoxRank accept (a :: boxes) a = 0 := by simp [acceptedBoxRank]
    by_cases hGood : accept a
    · simp only [replayGeometricBox, if_pos hGood, List.mem_append]
      constructor
      · rintro ((h | h) | ⟨box, hBox, hG, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self, hGood, by simpa only [hSelf, Nat.add_zero] using h⟩
        · have hne : a ≠ box := fun he => ha (he.symm ▸ hBox)
          exact Or.inr ⟨box, List.mem_cons_of_mem _ hBox, hG, by
            rw [acceptedBoxRank_cons _ _ _ _ hne]
            simpa only [passesBox, if_pos hGood, eq_self, if_true, ← Nat.add_assoc] using hx⟩
      · rintro (h | ⟨box, hBox, hG, hx⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hBox with rfl | hBox
          · exact Or.inl (Or.inr (by simpa only [hSelf, Nat.add_zero] using hx))
          · have hne : a ≠ box := fun he => ha (he.symm ▸ hBox)
            rw [acceptedBoxRank_cons _ _ _ _ hne] at hx
            simp only [passesBox, if_pos hGood, eq_self, if_true, ← Nat.add_assoc] at hx
            exact Or.inr ⟨box, hBox, hG, hx⟩
    · simp only [replayGeometricBox, if_neg hGood]
      constructor
      · rintro (h | ⟨box, hBox, hG, hx⟩)
        · exact Or.inl h
        · have hne : a ≠ box := fun he => ha (he.symm ▸ hBox)
          exact Or.inr ⟨box, List.mem_cons_of_mem _ hBox, hG, by
            rw [acceptedBoxRank_cons _ _ _ _ hne]
            simpa only [passesBox, if_neg hGood, Bool.false_eq_true, if_false, Nat.zero_add] using hx⟩
      · rintro (h | ⟨box, hBox, hG, hx⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hBox with rfl | hBox
          · exact (hGood hG).elim
          · have hne : a ≠ box := fun he => ha (he.symm ▸ hBox)
            rw [acceptedBoxRank_cons _ _ _ _ hne] at hx
            simp only [passesBox, if_neg hGood, Bool.false_eq_true, if_false, Nat.zero_add] at hx
            exact Or.inr ⟨box, hBox, hG, hx⟩

private theorem remainingOrdinals_length (limit count : ℕ) (hCount : count ≤ limit) :
    (remainingOrdinals limit count hCount).length = count := by
  simp only [remainingOrdinals, List.length_map, List.length_reverse, List.length_finRange]

private theorem remainingOrdinals_step (limit count : ℕ) (hCount : count + 1 ≤ limit) :
    remainingOrdinals limit (count + 1) hCount =
      ⟨count, by omega⟩ :: remainingOrdinals limit count (by omega) := by
  rw [remainingOrdinals, List.finRange_succ_last]
  simp only [remainingOrdinals, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.map_cons, List.map_reverse, List.map_map]
  rfl

private theorem throughReplayedOrdinalLoop {m w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (entry exit : ℕ) (counter : ℤ) (bound limit : ℕ) (hLimit : limit ≤ 2 ^ (w - 1))
    (hGuard : P.getD entry Instr.halt = .bltz counter exit)
    (emit : GeometricReplay m → Fin limit → GeometricReplay m)
    (Rep : ℕ → GeometricReplay m → ℕ → (ℤ → BitVec w) → Prop)
    (hStep : ∀ (i : Fin limit) (trace : GeometricReplay m) coin memory,
      memory counter = BitVec.ofNat w i.val → Rep (i.val + 1) trace coin memory →
      ∃ used ≤ bound, ∃ t, RunsThrough P ω used ⟨entry + 1, coin, memory⟩ t ∧ t.pc = entry ∧
        t.memory counter = BitVec.ofInt w ((i.val : ℤ) - 1) ∧ Rep i.val (emit trace i) t.coin t.memory)
    (trace : GeometricReplay m) (coin : ℕ) (memory : ℤ → BitVec w)
    (hCounter : memory counter = BitVec.ofInt w ((limit : ℤ) - 1)) (hRep : Rep limit trace coin memory) :
    ∃ used ≤ (bound + 1) * limit + 1, ∃ coin' memory',
      RunsThrough P ω used ⟨entry, coin, memory⟩ ⟨exit, coin', memory'⟩ ∧
      Rep 0 ((List.finRange limit).reverse.foldl emit trace) coin' memory' := by
  let done := ((List.finRange limit).reverse).foldl emit trace
  let Inv (count : ℕ) (s : ExecutionPoint w) : Prop :=
    s.pc = entry ∧ s.memory counter = BitVec.ofInt w ((count : ℤ) - 1) ∧ ∃ current,
      Rep count current s.coin s.memory ∧ ∃ hCount : count ≤ limit,
      (remainingOrdinals limit count hCount).foldl emit current = done
  have hStart : Inv limit ⟨entry, coin, memory⟩ := by
    refine ⟨rfl, hCounter, trace, hRep, le_rfl, ?_⟩
    have hSame : remainingOrdinals limit limit le_rfl = (List.finRange limit).reverse := by
      unfold remainingOrdinals
      have h : Fin.castLE (le_rfl : limit ≤ limit) = id := by funext i; ext; rfl
      rw [h, List.map_id]
    rw [hSame]
  have hAdvance (count : ℕ) (s : ExecutionPoint w) (hs : Inv (count + 1) s) :
      ∃ used ≤ bound, ∃ t, RunsThrough P ω used ⟨entry + 1, s.coin, s.memory⟩ t ∧ Inv count t := by
    rcases hs with ⟨_, hCounter', current, hRep', hCount, hDone⟩
    let i : Fin limit := ⟨count, by omega⟩
    have hValue : s.memory counter = BitVec.ofNat w i.val := by
      rw [hCounter', ← BitVec.ofInt_natCast]
      congr 1
      change ((count + 1 : ℕ) : ℤ) - 1 = (count : ℤ)
      omega
    obtain ⟨used, hUsed, t, hRun, hPc, hWord, hInv⟩ := hStep i current s.coin s.memory hValue hRep'
    refine ⟨used, hUsed, t, hRun, hPc, hWord, emit current i, hInv, by omega, ?_⟩
    rw [remainingOrdinals_step, List.foldl_cons] at hDone
    exact hDone
  obtain ⟨used, hUsed, t, ht, hRun⟩ := throughInvariantCountedLoop hw P ω entry exit counter bound Inv hGuard limit hLimit
    (fun _ _ h => h.1) (fun _ _ h => h.2.1) hAdvance _ hStart
  obtain ⟨_, _, current, hValid, _, hFold⟩ := ht
  have hEq : current = done := hFold
  refine ⟨used, hUsed, t.coin, t.memory, hRun, ?_⟩
  change Rep 0 done t.coin t.memory
  rw [← hEq]
  exact hValid

private noncomputable def embeddingOrdinalBoxes {m B : ℕ} (hB : 0 < B) (e : ActiveEmbedding m) :
    List (RawGeometricBoxChoice m B) :=
  (List.finRange (B ^ (e.1.val.val + 1))).reverse.map (rawGeometricBoxOfOrdinal hB e)

private theorem throughReplayedEmbeddings {m w B : ℕ} (hB : 0 < B) (ω : Coins) (literalBound : ℕ)
    (guest : ActiveEmbedding m → List Instr) (bound : ActiveEmbedding m → ℕ)
    (emit : GeometricReplay m → RawGeometricBoxChoice m B → GeometricReplay m)
    (Rep : ℕ → GeometricReplay m → ℕ → (ℤ → BitVec w) → Prop)
    (hWords : ∀ remaining trace coin memory, Rep remaining trace coin memory →
      memory (defaultCompleteDriverRegisters m literalBound).radix = BitVec.ofNat w B ∧
        memory (-15) = BitVec.ofInt w 1)
    (hKeep : ∀ (e : ActiveEmbedding m) remaining trace coin memory next, Rep remaining trace coin memory →
      (∀ j : ℤ, j ≠ (defaultGeometricBoxDriverRegisters literalBound e).remainingBoxes → next j = memory j) →
      Rep remaining trace coin next)
    (hEmbedded : ∀ (front rear : List Instr) (exit : ℕ) (e : ActiveEmbedding m) remaining trace coin memory,
      let reg := defaultGeometricBoxDriverRegisters literalBound e
      let P := front ++ geometricBoxLoopCode front.length exit (guest e) e.2 reg ++ rear
      memory reg.remainingBoxes = BitVec.ofInt w ((B ^ (e.1.val.val + 1) : ℕ) - (1 : ℤ)) →
      Rep ((embeddingOrdinalBoxes hB e).length + remaining) trace coin memory →
      ∃ used ≤ bound e, ∃ newCoin newMemory,
        RunsThrough P ω used ⟨front.length, coin, memory⟩ ⟨exit, newCoin, newMemory⟩ ∧
          Rep remaining ((embeddingOrdinalBoxes hB e).foldl emit trace) newCoin newMemory)
    (front rear : List Instr) (embeddings : List (ActiveEmbedding m)) (state : GeometricReplay m)
    (coin : ℕ) (memory : ℤ → BitVec w)
    (hState : Rep (embeddings.flatMap (embeddingOrdinalBoxes hB)).length state coin memory) :
    let regs := defaultGeometricBoxDriverRegisters (m := m) literalBound
    let body := runGeometricEmbeddingCodes guest regs front.length embeddings
    let P := front ++ body ++ rear
    ∃ used ≤ (embeddings.map fun e => e.1.val.val + 3 + bound e).sum, ∃ endCoin endMemory,
      RunsThrough P ω used ⟨front.length, coin, memory⟩ ⟨front.length + body.length, endCoin, endMemory⟩ ∧
      Rep 0 ((embeddings.flatMap (embeddingOrdinalBoxes hB)).foldl emit state) endCoin endMemory := by
  induction embeddings generalizing front state coin memory with
  | nil =>
    refine ⟨0, by simp, coin, memory, ?_, hState⟩
    simp [RunsThrough, runGeometricEmbeddingCodes]
  | cons e rest ih =>
    let regs := defaultGeometricBoxDriverRegisters (m := m) literalBound
    let reg := regs e
    let init := initializeEmbeddingCountCode reg
    let beforeLoop := front ++ init
    let loop := beforeLoop.length
    let exit := loop + (geometricBoxLoopCode loop 0 (guest e) e.2 reg).length
    let thisLoop := geometricBoxLoopCode loop exit (guest e) e.2 reg
    let tail := runGeometricEmbeddingCodes guest regs exit rest
    let P := front ++ (init ++ thisLoop ++ tail) ++ rear
    let s : ExecutionPoint w := ⟨front.length, coin, memory⟩
    have hBody : runGeometricEmbeddingCodes guest regs front.length (e :: rest) = init ++ thisLoop ++ tail := by
      simp only [runGeometricEmbeddingCodes, thisLoop, tail, beforeLoop, exit, loop, init, reg, List.length_append]
    have hInit : CodeAt P s.pc init := by
      simpa only [P, s, List.append_assoc] using codeAtMiddle front init (thisLoop ++ tail ++ rear)
    have hDifferent : reg.remainingBoxes ≠ reg.radix := by
      intro h
      have he : 64 + 2 * m + 0 = 13 := driverSpillRegister_injective literalBound h
      omega
    have hNotOne : reg.remainingBoxes ≠ -15 := by
      have h : reg.remainingBoxes < -31 := driverSpillRegister_deep _ _
      omega
    obtain ⟨b, hStart, hPc, hCoin, hCounter, hBkeep⟩ := throughInitializeEmbeddingCount P ω s reg B hDifferent hNotOne
      (hWords _ state coin memory hState).1 (hWords _ state coin memory hState).2 hInit
    have hPc' : b.pc = loop := by rw [hPc]; exact List.length_append.symm
    let remaining := (rest.flatMap (embeddingOrdinalBoxes hB)).length
    have hBrep : Rep ((embeddingOrdinalBoxes hB e).length + remaining) state b.coin b.memory := by
      have hBcoin : b.coin = coin := hCoin
      rw [hBcoin]
      apply hKeep e _ state coin memory b.memory _ hBkeep
      simpa only [List.flatMap_cons, List.length_append, remaining] using hState
    obtain ⟨used₁, hUsed₁, coin₁, mem₁, hRun₁, hRep₁⟩ := hEmbedded beforeLoop (tail ++ rear) exit e
      remaining state b.coin b.memory hCounter hBrep
    have hP : beforeLoop ++ thisLoop ++ (tail ++ rear) = P := by simp only [P, beforeLoop, List.append_assoc]
    have hEta : (⟨loop, b.coin, b.memory⟩ : ExecutionPoint w) = b := by rw [← hPc']
    change RunsThrough (beforeLoop ++ thisLoop ++ (tail ++ rear)) ω used₁ ⟨loop, b.coin, b.memory⟩ _ at hRun₁
    rw [hP, hEta] at hRun₁
    let afterLoop := beforeLoop ++ thisLoop
    have hAfter : afterLoop.length = exit := by
      change (beforeLoop ++ thisLoop).length = _
      rw [List.length_append]
      change loop + (geometricBoxLoopCode loop exit (guest e) e.2 reg).length = _
      rw [geometricBoxLoopCode_length_eq loop exit loop 0 (guest e) e.2 reg]
    obtain ⟨used₂, hUsed₂, coin₂, mem₂, hRun₂, hRep₂⟩ := ih afterLoop
      ((embeddingOrdinalBoxes hB e).foldl emit state) coin₁ mem₁ hRep₁
    change RunsThrough (afterLoop ++ runGeometricEmbeddingCodes guest regs afterLoop.length rest ++ rear)
      ω used₂ ⟨afterLoop.length, coin₁, mem₁⟩
      ⟨afterLoop.length + (runGeometricEmbeddingCodes guest regs afterLoop.length rest).length, coin₂, mem₂⟩ at hRun₂
    have hP' : afterLoop ++ tail ++ rear = P := by simp only [afterLoop, P, beforeLoop, List.append_assoc]
    rw [hAfter, ← show tail = runGeometricEmbeddingCodes guest regs exit rest by rfl, hP'] at hRun₂
    have hFinish : exit + tail.length = front.length + (runGeometricEmbeddingCodes guest regs front.length (e :: rest)).length := by
      rw [hBody, ← hAfter]
      simp only [afterLoop, beforeLoop, List.length_append]
      omega
    have hRep₂' : Rep 0 (((e :: rest).flatMap (embeddingOrdinalBoxes hB)).foldl emit state) coin₂ mem₂ := by
      simpa only [List.flatMap_cons, List.foldl_append] using hRep₂
    refine ⟨e.1.val.val + 3 + used₁ + used₂, ?_, coin₂, mem₂, ?_, hRep₂'⟩
    · change _ ≤ e.1.val.val + 3 + bound e + (rest.map fun e => e.1.val.val + 3 + bound e).sum
      omega
    · change RunsThrough (front ++ runGeometricEmbeddingCodes guest regs front.length (e :: rest) ++ rear) ω _ s
        ⟨front.length + (runGeometricEmbeddingCodes guest regs front.length (e :: rest)).length, coin₂, mem₂⟩
      have hFinish' : exit + tail.length = front.length + (init ++ thisLoop ++ tail).length := hBody ▸ hFinish
      rw [hBody, ← hFinish']
      exact (hStart.trans hRun₁).trans hRun₂

private theorem throughDefaultBoxDispatch {m w B R ℓ a : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound accepted footer entry : ℕ) (caseInfo : ActiveEmbedding m)
    (hB : 0 < B) (hR : 0 < R) (hRatio : 1 < consecutiveRatio R hR) (hBFit : B ≤ 2 ^ (w - 1))
    (ordinal : Fin (B ^ (caseInfo.1.val.val + 1))) (hOrdFit : ordinal.val < 2 ^ w)
    (J : List ℕ) (targets : Fin m → ℚ) (hTarget : ∀ j, targets j ≤ a * 4 ^ ℓ) (targetWords : Fin m → RationalWords)
    (hTargetValue : ∀ j, rationalWordsValue (targetWords j) = (targets j : ℝ))
    (page base : ℕ) (globalMemory : ℤ → BitVec w) (input : List ℤ) (oldState : GeometricReplay m)
    (hState : CompleteDriverMemory literalBound globalMemory page base input oldState.rows s.memory)
    (hTargets : ∀ j, fractionRegisterValues globalMemory ((defaultCompleteDriverRegisters m literalBound).targets j) (targetWords j))
    (hTotal : fractionRegisterValues globalMemory ((defaultCompleteDriverRegisters m literalBound).total,
      (defaultCompleteDriverRegisters m literalBound).one) (J.sum, 1))
    (hScale : globalMemory (defaultCompleteDriverRegisters m literalBound).accuracyDenominator = BitVec.ofNat w (2 ^ ℓ))
    (hCounter : s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofNat w ordinal.val)
    (hRadix : globalMemory (defaultCompleteDriverRegisters m literalBound).radix = BitVec.ofNat w B)
    (hNum : globalMemory (defaultCompleteDriverRegisters m literalBound).ratio.1 = BitVec.ofNat w (1 + R))
    (hDen : globalMemory (defaultCompleteDriverRegisters m literalBound).ratio.2 = BitVec.ofNat w R)
    (hTargetFit : ∀ i, validFractionComparison w (2 ^ ℓ)
      (targetWords (caseInfo.2 i), geometricKappaWords R (digitsOfOrdinal hB ordinal i).val))
    (hTotalFit : validFractionComparison w (2 ^ ℓ) ((J.sum, 1), (List.ofFn (fun i =>
      geometricKappaWords R (digitsOfOrdinal hB ordinal i).val)).foldl addRationalPair (0, 1)))
    (emit : RawGeometricBoxChoice m B → ℕ → List (Fin m → ℝ)) (fuel acceptBound : ℕ) :
    let d := caseInfo.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    let box := rawGeometricBoxOfOrdinal hB caseInfo ordinal
    let good := geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets
    let next := replayGeometricBox good emit oldState box
    let Test := decodeGeometricBoxCode s.pc reg ++ verifyGeometricBoxCode footer reg.checks
    CodeAt P s.pc Test →
    accepted = s.pc + (decodeGeometricBoxCode s.pc reg).length + (verifyGeometricBoxCode 0 reg.checks).length →
    CodeAt P footer (decrementAndRepeatCode reg.remainingBoxes entry) →
    (good box → ∀ t, t.pc = accepted →
      CompleteDriverMemory literalBound globalMemory page base input oldState.rows t.memory →
      t.memory reg.remainingBoxes = BitVec.ofNat w ordinal.val →
      (∀ i : Fin (d + 1), fractionRegisterValues t.memory
        (coordinateFractionRegisters (defaultGeometricCoordinates m literalBound d i))
        (geometricKappaWords R (digitsOfOrdinal hB ordinal i).val)) →
      t.coin = s.coin →
      ∃ used ≤ acceptBound, ∃ u, RunsThrough P ω used t u ∧ u.pc = entry ∧ u.coin = t.coin + fuel ∧
        CompleteDriverMemory literalBound globalMemory page (base - page) input
          (oldState.rows ++ emit box oldState.calls) u.memory ∧
        u.memory reg.remainingBoxes = BitVec.ofInt w ((ordinal.val : ℤ) - 1)) →
    ∃ used ≤ (5 * B + 9) * (d + 1) + 5 + (verifyGeometricBoxCode 0 reg.checks).length + (acceptBound + 2), ∃ t,
      RunsThrough P ω used s t ∧ t.pc = entry ∧ t.coin = s.coin + (next.calls - oldState.calls) * fuel ∧
      CompleteDriverMemory literalBound globalMemory page (base - (next.calls - oldState.calls) * page) input next.rows t.memory ∧
      t.memory reg.remainingBoxes = BitVec.ofInt w ((ordinal.val : ℤ) - 1) := by
  classical
  intro d reg box good next Test hCode hAccepted hFooter hDo
  let global := defaultCompleteDriverRegisters m literalBound
  have hGet (i : ℕ) (hi : i < 64 + 2 * m) (hf : i ≠ 25) (hp : i ≠ 26) :=
    hState.fixedWords i hi hf hp
  have hReadTargets (i : Fin m) : fractionRegisterValues s.memory (global.targets i) (targetWords i) := by
    have hi := i.isLt
    exact ⟨(hGet (64 + 2 * i.val) (by omega) (by omega) (by omega)).trans (hTargets i).1,
      (hGet (64 + 2 * i.val + 1) (by omega) (by omega) (by omega)).trans (hTargets i).2⟩
  have hReadTotal : fractionRegisterValues s.memory (global.total, global.one) (J.sum, 1) :=
    ⟨(hGet 3 (by omega) (by decide) (by decide)).trans hTotal.1,
      (hGet 6 (by omega) (by decide) (by decide)).trans hTotal.2⟩
  obtain ⟨used, hUsed, t, hRun, hCoin, hPass, hReject, hDigits, hKeep⟩ :=
    throughDefaultBoxTests hw P ω s literalBound footer caseInfo hB hR hRatio hBFit ordinal hOrdFit J targets hTarget
      targetWords hTargetValue hReadTargets hReadTotal ((hGet 19 (by omega) (by decide) (by decide)).trans hScale)
      hCounter ((hGet 13 (by omega) (by decide) (by decide)).trans hRadix)
      ((hGet 7 (by omega) (by decide) (by decide)).trans hNum) ((hGet 8 (by omega) (by decide) (by decide)).trans hDen)
      hState.one hState.zero hState.jump hTargetFit hTotalFit hCode
  have hT : CompleteDriverMemory literalBound globalMemory page base input oldState.rows t.memory := by
    apply hState.copyUnchanged
    intro j hj
    apply hKeep j
    rcases hj with hj | hj | hj | hj
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hj)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hj)))
  have hC : t.memory reg.remainingBoxes = BitVec.ofNat w ordinal.val :=
    (hKeep _ (Or.inr (Or.inr (Or.inl rfl)))).trans hCounter
  by_cases h : good box
  · have hTpc : t.pc = accepted := by
      rw [hAccepted]
      simpa only [Nat.add_assoc] using hPass h
    obtain ⟨more, hMore, u, hRun', hU, hUcoin, hUstate, hUcounter⟩ := hDo h t hTpc hT hC hDigits hCoin
    have hNext : next = ⟨oldState.calls + 1, oldState.rows ++ emit box oldState.calls⟩ := by
      simp only [next, replayGeometricBox, if_pos h]
    refine ⟨used + more, ?_, u, hRun.trans hRun', hU, ?_, ?_, hUcounter⟩
    · exact (Nat.add_le_add hUsed hMore).trans (Nat.add_le_add_left (Nat.le_add_right acceptBound 2) _)
    · simpa only [hNext, Nat.add_sub_cancel_left, Nat.one_mul, hCoin] using hUcoin
    · simpa only [hNext, Nat.add_sub_cancel_left, Nat.one_mul] using hUstate
  · have hTpc : t.pc = footer := hReject h
    obtain ⟨u, hRun', hU, hUcoin, hUstate, hUcounter⟩ :=
      completeDriverAfterFooter P ω literalBound page base caseInfo oldState.rows input globalMemory t entry ordinal.val
        hT hC (by rwa [hTpc])
    have hNext : next = oldState := by simp only [next, replayGeometricBox, if_neg h]
    refine ⟨used + 2, ?_, u, hRun.trans hRun', hU, ?_, ?_, hUcounter⟩
    · exact Nat.add_le_add hUsed (Nat.le_add_left 2 acceptBound)
    · simpa only [hNext, Nat.sub_self, Nat.zero_mul, Nat.add_zero, hCoin] using hUcoin
    · simpa only [hNext, Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hUstate

private theorem throughDefaultAcceptedBox {m v w R : ℕ} (hv : 0 < v) (hvw : v < w) (hR : 0 < R)
    (literalBound : ℕ) (caseInfo : ActiveEmbedding m) (guest front rear : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (globalMemory : ℤ → BitVec w) (input : List ℤ) (rows : List (Fin m → ℝ))
    (digit : Fin (caseInfo.1.val.val + 1) → ℕ) (total error base fuel p ordinal exponent entry returned processed : ℕ)
    (final : ℤ → BitVec v)
    (hLiteral : ∀ a ∈ guest.flatMap instructionAddresses, a.natAbs ≤ literalBound)
    (hDigits : ∀ i : Fin (caseInfo.1.val.val + 1), let u := defaultGeometricCoordinates m literalBound caseInfo.1.val.val i
      fractionRegisterValues s.memory (coordinateFractionRegisters u) (geometricKappaWords R (digit i)))
    (hTotal : globalMemory (defaultCompleteDriverRegisters m literalBound).total = BitVec.ofNat w total)
    (hError : globalMemory (defaultCompleteDriverRegisters m literalBound).error = BitVec.ofNat w error)
    (hPage : globalMemory (defaultCompleteDriverRegisters m literalBound).page = BitVec.ofNat w (2 ^ v))
    (hLen : globalMemory (defaultCompleteDriverRegisters m literalBound).prefixLength = BitVec.ofNat w input.length)
    (hFuelWord : globalMemory (defaultCompleteDriverRegisters m literalBound).fuel = BitVec.ofNat w fuel)
    (hLiteralOne : globalMemory (defaultCompleteDriverRegisters m literalBound).one = BitVec.ofInt w 1)
    (hBudget : globalMemory (defaultCompleteDriverRegisters m literalBound).budgetDenominator = BitVec.ofNat w (2 ^ p))
    (hCounter : s.memory (defaultGeometricBoxDriverRegisters literalBound caseInfo).remainingBoxes = BitVec.ofNat w ordinal)
    (hState : CompleteDriverMemory literalBound globalMemory (2 ^ v) base input rows s.memory) :
    let d := caseInfo.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound caseInfo
    let ret := front.length + 16 * (guest.length + 1)
    let P := front ++ guestProgramCode front.length ret guest ++ rear
    let setup := prepareGeometricCallCode reg
    let prepare := materializeGuestCallCode (s.pc + setup.length) reg.inputSuffix (guest.flatMap instructionAddresses)
    let shift := profileShiftPair total error
      ((List.ofFn (fun i : Fin d => geometricKappaWords R (digit i.castSucc))).foldl addRationalPair (0, 1))
    let suffix := ratVecWords (fun i : Fin d => (consecutiveRatio R hR) ^ digit i.castSucc) ++ ratWords (dyadicBudgetRational p)
    let extra := recordedGuestRows caseInfo.2 shift final
    CodeAt P s.pc (setup ++ prepare) →
    s.pc + setup.length + prepare.length = front.length →
    CodeAt P ret (coinPaddingAfterGuestCode ret returned) →
    CodeAt P returned (appendGuestOutputCode returned processed caseInfo.2 reg.output) →
    P.getD processed Instr.halt = .sub reg.frameBase reg.frameBase reg.pageSize →
    CodeAt P (processed + 1) (decrementAndRepeatCode reg.remainingBoxes entry) →
    base + 2 ^ v ≤ 2 ^ (w - 1) → 2 * 2 ^ v ≤ base → 2 ^ v + input.length ≤ base →
    (input ++ suffix).length ≤ 2 ^ (v - 1) → (∀ a ∈ input ++ suffix, 0 ≤ a ∧ a < (2 : ℤ) ^ v) →
    exec guest (fun i => ω (i + s.coin)) fuel 0 0 (loadWords v (input ++ suffix)) = some final →
    Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v → fuel ≤ 2 ^ (w - 1) →
    2 * (outCount final * d) + 2 ≤ 2 ^ (v - 1) →
    outputRowStart m (rows.length + outCount final) ≤ 2 ^ v →
    exponent + v * d ≤ w - 1 → (shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent) → 0 < shift.2 →
    ∃ used ≤ 15 + 10 * d + (7 * input.length + 4 + 2 * suffix.length + (prepareGuestFrameCode (guest.flatMap instructionAddresses)).length +
      20 * fuel + 3 + ((5 + 24 * d + 4 * m) * outCount final + 4)) + 3, ∃ t,
      RunsThrough P ω used s t ∧ t.pc = entry ∧ t.coin = s.coin + fuel ∧
      CompleteDriverMemory literalBound globalMemory (2 ^ v) (base - 2 ^ v) input (rows ++ extra) t.memory ∧
      t.memory reg.remainingBoxes = BitVec.ofInt w ((ordinal : ℤ) - 1) := by
  intro d reg ret P setup prepare shift suffix extra hCode hEnter hPadding hAppend hMove hFooter hBoundary hFreshBase
    hInput hCapacity hWords hRun hGuestWidth hFuel hGuestSize hRowSize hArith hShiftSize hShiftDen
  let global := defaultCompleteDriverRegisters m literalBound
  let page : ℕ := 2 ^ v
  obtain ⟨hSetup, hPrepare⟩ := hCode.split
  have hFixed (i : ℕ) (hi : i < 64 + 2 * m) (hf : i ≠ 25) (hp : i ≠ 26) :=
    hState.fixedWords i hi hf hp
  have hMemPage : s.memory global.page = BitVec.ofNat w page :=
    (hFixed 18 (by omega) (by decide) (by decide)).trans hPage
  obtain ⟨t, hPrepRun, hPc, hCoin, hShift, hSuffix, hFrameWord, hPageWord, hCopyLen, hCopySrc, hCopyDst,
    hTail, hLimit, hTwo, hKeep⟩ := defaultPrepareGeometricCall P ω s literalBound caseInfo hR digit total error base v input.length fuel p
      hDigits ((hFixed 3 (by omega) (by decide) (by decide)).trans hTotal)
      ((hFixed 23 (by omega) (by decide) (by decide)).trans hError) hState.frame hMemPage
      ((hFixed 2 (by omega) (by decide) (by decide)).trans hLen) ((hFixed 24 (by omega) (by decide) (by decide)).trans hFuelWord)
      ((hFixed 6 (by omega) (by decide) (by decide)).trans hLiteralOne)
      ((hFixed 16 (by omega) (by decide) (by decide)).trans hBudget) hState.one hState.zero hSetup
  have hPc' : t.pc = s.pc + setup.length := hPc
  have hT : CompleteDriverMemory literalBound globalMemory page base input rows t.memory := by
    apply hState.copyUnchanged
    intro j hj
    apply hKeep j
    rcases hj with hj | hj | hj | hj
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hj)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hj)))
  have hPrepare' : CodeAt P t.pc (materializeGuestCallCode t.pc reg.inputSuffix (guest.flatMap instructionAddresses)) := by
    rwa [hPc']
  have hCounter' : t.memory reg.remainingBoxes = BitVec.ofNat w ordinal :=
    (hKeep _ (Or.inr (Or.inr (Or.inl rfl)))).trans hCounter
  have hSuffixLength : reg.inputSuffix.length = suffix.length := by
    have h := congrArg List.length hSuffix
    simpa only [List.length_map] using h
  have hSuffixWords (i : ℕ) (hi : i < reg.inputSuffix.length) :
      t.memory (reg.inputSuffix.getD i 0) = BitVec.ofInt w (suffix.getD i 0) := by
    have hS : i < suffix.length := by omega
    have hiL : i < (reg.inputSuffix.map t.memory).length := by simpa only [List.length_map] using hi
    have hiR : i < (suffix.map (BitVec.ofInt w)).length := by simpa only [List.length_map] using hS
    have h := congrArg (fun xs : List (BitVec w) => xs.getD i 0) hSuffix
    change (reg.inputSuffix.map t.memory).getD i 0 = (suffix.map (BitVec.ofInt w)).getD i 0 at h
    rw [List.getD_eq_getElem _ _ hiL, List.getD_eq_getElem _ _ hiR] at h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hS]
    simpa only [List.getElem_map] using h
  have hNonzeroPage : 0 < page := by positivity
  have hFresh (i : ℕ) (hi : i < page) : t.memory ((base : ℤ) + i) = 0 := by
    apply hT.lower.unused <;> omega
  have hEnter' : t.pc + (materializeGuestCallCode t.pc reg.inputSuffix (guest.flatMap instructionAddresses)).length = front.length := by
    rwa [hPc']
  obtain ⟨used, hUsed, out, hGuest, hOutPointer, hRows, hLow, hOne, hZero, hJump, hDeep⟩ :=
    throughGeometricGuestAndAppend hv hvw caseInfo.1.property guest front rear ω t returned processed
      input suffix reg.inputSuffix reg.output caseInfo.2 rows.length fuel exponent shift final hPrepare' hEnter'
      hPadding hAppend hBoundary hInput hCapacity hWords hSuffixLength (defaultGeometricSuffixSource literalBound caseInfo)
      hT.lower.archived hSuffixWords hFresh hFrameWord hPageWord hCopySrc hCopyDst hCopyLen hTail hT.one hTwo hT.zero hT.jump
      (by rwa [hCoin]) hGuestWidth hFuel hLimit hGuestSize (hRowSize.trans (by omega)) hArith hShiftSize hShiftDen
      hT.cursor hShift.1 hShift.2 (defaultGeometricOutputSavedAddresses literalBound caseInfo guest hLiteral)
  obtain ⟨hSpill, hOutCounter⟩ := defaultGuestStableCells literalBound caseInfo guest hLiteral t.memory out hDeep
  have hExtra : extra.length = outCount final := recordedGuestRows_length caseInfo.2 shift final
  have hWrites (i : ℕ) (hi : i < extra.length) : outRatVec m out (rows.length + i) = extra[i] := by
    simpa only [extra, recordedGuestRows, List.getElem_ofFn] using hRows i (by rw [hExtra] at hi; exact hi)
  have hAfter := hT.afterGuest (extra := extra) hInput (by rwa [hExtra]) hNonzeroPage (by omega)
    (by rwa [hExtra]) hWrites hSpill (by rwa [hExtra]) hOne hZero hJump
  let after : ExecutionPoint w := ⟨processed, t.coin + fuel, out⟩
  let moved : ExecutionPoint w := ⟨processed + 1, t.coin + fuel, fun j =>
    if j = global.frame then BitVec.ofNat w (base - page) else out j⟩
  have hFrame : out reg.frameBase = BitVec.ofNat w base := (hSpill 25 (by omega) (by decide)).trans hT.frame
  have hPage' : out reg.pageSize = BitVec.ofNat w page :=
    (hSpill 18 (by omega) (by decide)).trans ((hT.fixedWords 18 (by omega) (by decide) (by decide)).trans hPage)
  have hMoveRun : RunsThrough P ω 1 after moved :=
    nextGuestFrameWord P ω after reg.frameBase reg.pageSize base page (by omega) hFrame hPage' hMove
  have hMovedCounter : moved.memory reg.remainingBoxes = BitVec.ofNat w ordinal := by
    have hNe : reg.remainingBoxes ≠ global.frame := by
      intro h
      have h' : 64 + 2 * m + 0 = 25 := driverSpillRegister_injective literalBound h
      omega
    change (if reg.remainingBoxes = global.frame then _ else out reg.remainingBoxes) = _
    rw [if_neg hNe]
    exact hOutCounter.trans hCounter'
  obtain ⟨u, hReturn, hUpc, hUcoin, hUstate, hUcounter⟩ := completeDriverAfterFooter P ω literalBound page (base - page)
    caseInfo (rows ++ extra) input globalMemory moved entry ordinal hAfter hMovedCounter hFooter
  refine ⟨15 + 10 * d + used + 1 + 2, ?_, u, (((hPrepRun.trans hGuest).trans hMoveRun).trans hReturn),
    hUpc, by rw [hUcoin]; change t.coin + fuel = _; rw [hCoin], hUstate, hUcounter⟩
  simpa only [Nat.add_assoc, show 1 + 2 = 3 by decide] using
    (Nat.add_le_add_right (Nat.add_le_add_left hUsed (15 + 10 * d)) 3)

private def driverJobWords (ℓ : ℕ) (J : List ℕ) : List ℤ :=
  (ℓ : ℤ) :: (J.length : ℤ) :: J.map (fun j => (j : ℤ))

private theorem driverJobWords_length (ℓ : ℕ) (J : List ℕ) : (driverJobWords ℓ J).length = J.length + 2 := by
  induction J with
  | nil => rfl
  | cons x xs ih => simp [driverJobWords, Nat.add_assoc] at ih ⊢ <;> omega

private theorem completeInput_jobWords {m : ℕ} (ℓ : ℕ) (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ) :
    completeInput ℓ J targets q = driverJobWords ℓ J ++ (ratVecWords targets ++ ratWords q) := by
  simp only [completeInput, driverJobWords, List.cons_append, List.append_assoc]

private theorem partialInput_jobWords {d : ℕ} (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ) :
    partialInput ℓ J κ q = driverJobWords ℓ J ++ (ratVecWords κ ++ ratWords q) := by
  simp only [partialInput, driverJobWords, List.cons_append, List.append_assoc]

private structure CompleteDriverPinnedWords {m w : ℕ} (literalBound ℓ B R p v A fuel : ℕ)
    (J : List ℕ) (words : Fin m → RationalWords) (memory : ℤ → BitVec w) : Prop where
  targets : ∀ j, fractionRegisterValues memory ((defaultCompleteDriverRegisters m literalBound).targets j) (words j)
  total : fractionRegisterValues memory ((defaultCompleteDriverRegisters m literalBound).total,
    (defaultCompleteDriverRegisters m literalBound).one) (J.sum, 1)
  length : memory (defaultCompleteDriverRegisters m literalBound).prefixLength = BitVec.ofNat w (driverJobWords ℓ J).length
  accuracy : memory (defaultCompleteDriverRegisters m literalBound).accuracyDenominator = BitVec.ofNat w (2 ^ ℓ)
  radix : memory (defaultCompleteDriverRegisters m literalBound).radix = BitVec.ofNat w B
  ratioNum : memory (defaultCompleteDriverRegisters m literalBound).ratio.1 = BitVec.ofNat w (1 + R)
  ratioDen : memory (defaultCompleteDriverRegisters m literalBound).ratio.2 = BitVec.ofNat w R
  budget : memory (defaultCompleteDriverRegisters m literalBound).budgetDenominator = BitVec.ofNat w (2 ^ p)
  page : memory (defaultCompleteDriverRegisters m literalBound).page = BitVec.ofNat w (2 ^ v)
  error : memory (defaultCompleteDriverRegisters m literalBound).error = BitVec.ofNat w A
  fuelWord : memory (defaultCompleteDriverRegisters m literalBound).fuel = BitVec.ofNat w fuel
  stride : memory (defaultCompleteDriverRegisters m literalBound).stride = BitVec.ofNat w (2 * m)

private structure CompleteReplayInvariant {m w : ℕ} (literalBound capacity page fuel rowBound : ℕ)
    (globalMemory : ℤ → BitVec w) (input : List ℤ) (remaining : ℕ) (trace : GeometricReplay m)
    (coin : ℕ) (memory : ℤ → BitVec w) : Prop where
  hasSpace : trace.calls + remaining ≤ capacity
  rowsBound : trace.rows.length ≤ m + trace.calls * rowBound
  usedCoins : coin = trace.calls * fuel
  state : CompleteDriverMemory literalBound globalMemory page ((capacity + 1 - trace.calls) * page) input trace.rows memory

private theorem CompleteReplayInvariant.initializeCounter {m w : ℕ} {literalBound capacity page fuel rowBound : ℕ}
    {globalMemory memory next : ℤ → BitVec w} {input : List ℤ} {remaining coin : ℕ} {trace : GeometricReplay m}
    (e : ActiveEmbedding m) (h : CompleteReplayInvariant literalBound capacity page fuel rowBound globalMemory
      input remaining trace coin memory)
    (hKeep : ∀ j : ℤ, j ≠ (defaultGeometricBoxDriverRegisters literalBound e).remainingBoxes → next j = memory j) :
    CompleteReplayInvariant literalBound capacity page fuel rowBound globalMemory input remaining trace coin next := by
  refine ⟨h.hasSpace, h.rowsBound, h.usedCoins, h.state.copyUnchanged ?_⟩
  intro j hj
  apply hKeep j
  let counter := geometricLocalRegister m literalBound 0
  have hC : counter < -31 := driverSpillRegister_deep _ _
  have hDistinct (i : ℕ) (hi : i < 64 + 2 * m) : driverSpillRegister literalBound i ≠ counter := by
    intro h'
    have hEq : i = 64 + 2 * m + 0 := driverSpillRegister_injective literalBound h'
    omega
  change j ≠ counter
  rcases hj with hj | hj | hj | hj
  · rcases hj with ⟨idx, hIdx, _, _, rfl⟩ | rfl | rfl | rfl
    · exact hDistinct idx hIdx
    all_goals omega
  · omega
  · change j = driverSpillRegister literalBound 25 at hj
    rw [hj]
    exact hDistinct 25 (by omega)
  · change j = driverSpillRegister literalBound 26 at hj
    rw [hj]
    exact hDistinct 26 (by omega)

private theorem throughDefaultGeometricEmbedding {m w v B R ℓ a : ℕ} (hv : 0 < v) (hvw : v < w)
    (outerFront outerRear guest : List Instr) (exit literalBound : ℕ) (e : ActiveEmbedding m) (ω : Coins)
    (hB : 0 < B) (hR : 0 < R) (hRatio : 1 < consecutiveRatio R hR)
    (hBFit : B ≤ 2 ^ (w - 1)) (hCount : B ^ (e.1.val.val + 1) ≤ 2 ^ (w - 1))
    (J : List ℕ) (targets : Fin m → ℚ) (hTarget : ∀ i, targets i ≤ a * 4 ^ ℓ) (targetWords : Fin m → RationalWords)
    (hTargetValue : ∀ i, rationalWordsValue (targetWords i) = (targets i : ℝ))
    (N p A fuel rowBound exponent acceptBound remaining : ℕ) (globalMemory : ℤ → BitVec w)
    (hPinned : CompleteDriverPinnedWords literalBound ℓ B R p v A fuel J targetWords globalMemory)
    (hAllFrames : (N + 2) * 2 ^ v ≤ 2 ^ (w - 1))
    (hInput : (driverJobWords ℓ J).length ≤ 2 ^ v)
    (hAllRows : outputRowStart m (m + N * rowBound) ≤ 2 ^ v)
    (hLiteral : ∀ a ∈ guest.flatMap instructionAddresses, a.natAbs ≤ literalBound)
    (hGuestWidth : Nat.log2 (maxWord (guest.flatMap instructionAddresses)) + 2 ≤ v)
    (hFuel : fuel ≤ 2 ^ (w - 1)) (hArith : exponent + v * e.1.val.val ≤ w - 1)
    (emit : RawGeometricBoxChoice m B → ℕ → List (Fin m → ℝ)) :
    let d := e.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound e
    let entry := outerFront.length
    let P := outerFront ++ geometricBoxLoopCode entry exit guest e.2 reg ++ outerRear
    let Rep := CompleteReplayInvariant (m := m) literalBound N (2 ^ v) fuel rowBound globalMemory (driverJobWords ℓ J)
    let good := geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets
    (∀ i : Fin (B ^ (d + 1)), (∀ j, validFractionComparison w (2 ^ ℓ)
      (targetWords (e.2 j), geometricKappaWords R (digitsOfOrdinal hB i j).val)) ∧
      validFractionComparison w (2 ^ ℓ) ((J.sum, 1), (List.ofFn (fun j =>
        geometricKappaWords R (digitsOfOrdinal hB i j).val)).foldl addRationalPair (0, 1))) →
    (∀ (i : Fin (B ^ (d + 1))) (rank : ℕ), good (rawGeometricBoxOfOrdinal hB e i) →
      let digit := digitsOfOrdinal hB i
      let suffix := ratVecWords (fun j : Fin d => consecutiveRatio R hR ^ (digit j.castSucc).val) ++ ratWords (dyadicBudgetRational p)
      let input := driverJobWords ℓ J ++ suffix
      let shift := profileShiftPair J.sum A
        ((List.ofFn (fun j : Fin d => geometricKappaWords R (digit j.castSucc).val)).foldl addRationalPair (0, 1))
      ∃ final : ℤ → BitVec v,
        exec guest (fun k => ω (k + rank * fuel)) fuel 0 0 (loadWords v input) = some final ∧
        input.length ≤ 2 ^ (v - 1) ∧ (∀ j ∈ input, 0 ≤ j ∧ j < (2 : ℤ) ^ v) ∧
        outCount final ≤ rowBound ∧ 2 * (outCount final * d) + 2 ≤ 2 ^ (v - 1) ∧
        shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent ∧ 0 < shift.2 ∧
        emit (rawGeometricBoxOfOrdinal hB e i) rank = recordedGuestRows e.2 shift final ∧
        15 + 10 * d + (7 * (driverJobWords ℓ J).length + 4 + 2 * suffix.length +
          (prepareGuestFrameCode (guest.flatMap instructionAddresses)).length +
          20 * fuel + 3 + ((5 + 24 * d + 4 * m) * outCount final + 4)) + 3 ≤ acceptBound) →
    ∀ (trace : GeometricReplay m) coin memory,
      memory reg.remainingBoxes = BitVec.ofInt w ((B ^ (d + 1) : ℕ) - (1 : ℤ)) →
      Rep (B ^ (d + 1) + remaining) trace coin memory →
      ∃ used ≤ ((5 * B + 9) * (d + 1) + 5 + (verifyGeometricBoxCode 0 reg.checks).length + (acceptBound + 2) + 1) *
            B ^ (d + 1) + 1, ∃ endCoin endMemory,
        RunsThrough P ω used ⟨entry, coin, memory⟩ ⟨exit, endCoin, endMemory⟩ ∧
        Rep remaining ((embeddingOrdinalBoxes hB e).foldl (replayGeometricBox good emit) trace) endCoin endMemory := by
  classical
  intro d reg entry P Rep good hCompare hCall trace coin memory hCounter hTrace
  let decode := decodeGeometricBoxCode (entry + 1) reg
  let afterDecode := entry + 1 + decode.length
  let accepted := afterDecode + (verifyGeometricBoxCode 0 reg.checks).length
  let setup := prepareGeometricCallCode reg
  let afterSetup := accepted + setup.length
  let prepare := materializeGuestCallCode afterSetup reg.inputSuffix (guest.flatMap instructionAddresses)
  let guestStart := afterSetup + prepare.length
  let ret := guestStart + 16 * (guest.length + 1)
  let returned := ret + (coinPaddingAfterGuestCode ret 0).length
  let processed := returned + (appendGuestOutputCode returned 0 e.2 reg.output).length
  let footer := processed + 1
  let blocks := geometricBoxLoopSections entry exit guest e.2 reg
  let front := outerFront ++ (blocks.take 5).flatten
  let rear := (blocks.drop 6).flatten ++ outerRear
  let entryReturn := front.length + 16 * (guest.length + 1)
  have hProgram : P = front ++ guestProgramCode front.length entryReturn guest ++ rear :=
    geometricBoxLoopGuestSplit outerFront outerRear guest exit e.2 reg
  obtain ⟨hGuard, hDecode, hTest, hSetup, hPrepare, hFront, hPad, hAppend, hMove, hFooter⟩ :=
    geometricBoxLoopAddresses outerFront outerRear guest exit e.2 reg
  have hReturn : entryReturn = ret := by change front.length + 16 * (guest.length + 1) = _; rw [hFront]
  let bound := (5 * B + 9) * (d + 1) + 5 + (verifyGeometricBoxCode 0 reg.checks).length + (acceptBound + 2)
  let limit := B ^ (d + 1)
  let Input := driverJobWords ℓ J
  let page : ℕ := 2 ^ v
  let step (trace : GeometricReplay m) (i : Fin limit) := replayGeometricBox good emit trace (rawGeometricBoxOfOrdinal hB e i)
  have hStep (i : Fin limit) (trace : GeometricReplay m) (coin : ℕ) (mem : ℤ → BitVec w)
      (hCounter : mem reg.remainingBoxes = BitVec.ofNat w i.val) (hInv : Rep (i.val + 1 + remaining) trace coin mem) :
      ∃ used ≤ bound, ∃ t, RunsThrough P ω used ⟨entry + 1, coin, mem⟩ t ∧ t.pc = entry ∧
        t.memory reg.remainingBoxes = BitVec.ofInt w ((i.val : ℤ) - 1) ∧ Rep (i.val + remaining) (step trace i) t.coin t.memory := by
    let base := (N + 1 - trace.calls) * page
    let s : ExecutionPoint w := ⟨entry + 1, coin, mem⟩
    let cbox := rawGeometricBoxOfOrdinal hB e i
    have hLT : trace.calls < N := by have h := hInv.hasSpace; omega
    have hSafe : base + page ≤ 2 ^ (w - 1) := by
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right page (Nat.sub_le (N + 1) trace.calls)) page).trans
        (by rw [← Nat.succ_mul]; exact hAllFrames)
    have hBase : 2 * page ≤ base := Nat.mul_le_mul_right page (by omega)
    have hPrefix : page + Input.length ≤ base := by change Input.length ≤ page at hInput; omega
    have hOrd : i.val < 2 ^ w := i.isLt.trans_le (hCount.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hCode : CodeAt P s.pc (decodeGeometricBoxCode s.pc reg ++ verifyGeometricBoxCode footer reg.checks) :=
      CodeAt.append hDecode hTest
    have hDo (hGood : good cbox) (t : ExecutionPoint w) (ht : t.pc = accepted)
        (hT : CompleteDriverMemory literalBound globalMemory page base Input trace.rows t.memory)
        (hWord : t.memory reg.remainingBoxes = BitVec.ofNat w i.val)
        (hDigits : ∀ j : Fin (d + 1),
          fractionRegisterValues t.memory (coordinateFractionRegisters (defaultGeometricCoordinates m literalBound d j))
            (geometricKappaWords R (digitsOfOrdinal hB i j).val)) (hCoin : t.coin = s.coin) :
        ∃ used ≤ acceptBound, ∃ u, RunsThrough P ω used t u ∧ u.pc = entry ∧ u.coin = t.coin + fuel ∧
          CompleteDriverMemory literalBound globalMemory page (base - page) Input (trace.rows ++ emit cbox trace.calls) u.memory ∧
          u.memory reg.remainingBoxes = BitVec.ofInt w ((i.val : ℤ) - 1) := by
      obtain ⟨final, hRun, hCapacity, hWords, hRow, hGuestSize, hShift₀, hShift₁, hShiftPos, hEmits, hTime⟩ :=
        hCall i trace.calls hGood
      have hUsedRows : trace.rows.length + outCount final ≤ m + N * rowBound := by
        have ha := hInv.rowsBound
        have hb := Nat.mul_le_mul_right rowBound (show trace.calls + 1 ≤ N by omega)
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      have hRowSpace := ((outputRowStart_mono m) hUsedRows).trans hAllRows
      have hOne := hPinned.total.2
      rw [← BitVec.ofInt_natCast] at hOne
      have hCode' : CodeAt (front ++ guestProgramCode front.length entryReturn guest ++ rear) t.pc
          (setup ++ materializeGuestCallCode (t.pc + setup.length) reg.inputSuffix (guest.flatMap instructionAddresses)) := by
        rw [← hProgram, ht]
        exact CodeAt.append hSetup hPrepare
      have hPad' : CodeAt (front ++ guestProgramCode front.length entryReturn guest ++ rear) entryReturn
          (coinPaddingAfterGuestCode entryReturn returned) := by rw [← hProgram, hReturn]; exact hPad
      have hAppend' : CodeAt (front ++ guestProgramCode front.length entryReturn guest ++ rear) returned
          (appendGuestOutputCode returned processed e.2 reg.output) := by rw [← hProgram]; exact hAppend
      have hMove' : (front ++ guestProgramCode front.length entryReturn guest ++ rear).getD processed Instr.halt =
          .sub reg.frameBase reg.frameBase reg.pageSize := by rw [← hProgram]; exact hMove
      have hFooter' : CodeAt (front ++ guestProgramCode front.length entryReturn guest ++ rear) (processed + 1)
          (decrementAndRepeatCode reg.remainingBoxes entry) := by rw [← hProgram]; exact hFooter
      obtain ⟨used, hUsed, u, hExec, hPc, hUcoin, hUstate, hUcounter⟩ :=
        throughDefaultAcceptedBox hv hvw hR literalBound e guest front rear ω t globalMemory Input trace.rows
          (fun j => (digitsOfOrdinal hB i j).val) J.sum A base fuel p i.val exponent entry returned processed final
          hLiteral hDigits hPinned.total.1 hPinned.error hPinned.page hPinned.length hPinned.fuelWord hOne
          hPinned.budget hWord hT hCode' (by rw [ht]; exact hFront.symm)
          hPad' hAppend' hMove' hFooter' hSafe hBase hPrefix hCapacity hWords
          (by rw [hCoin]; change exec guest (fun k => ω (k + coin)) _ _ _ _ = _; rw [hInv.usedCoins]; exact hRun)
          hGuestWidth hFuel hGuestSize hRowSpace hArith ⟨hShift₀, hShift₁⟩ hShiftPos
      rw [hEmits]
      exact ⟨used, hUsed.trans hTime, u, by rw [hProgram]; exact hExec, hPc, hUcoin, hUstate, hUcounter⟩
    obtain ⟨used, hUsed, t, hRun, hPc, hCoin, hState, hFollowing⟩ := throughDefaultBoxDispatch (by omega) P ω s
      literalBound accepted footer entry e hB hR hRatio hBFit i hOrd J targets hTarget targetWords hTargetValue
      page base globalMemory Input trace hInv.state hPinned.targets hPinned.total hPinned.accuracy hCounter
      hPinned.radix hPinned.ratioNum hPinned.ratioDen (hCompare i).1 (hCompare i).2 emit fuel acceptBound hCode rfl hFooter hDo
    refine ⟨used, hUsed, t, hRun, hPc, hFollowing, ?_⟩
    have hRows := hInv.rowsBound
    have hCalls := hInv.hasSpace
    have hCoinBase := hInv.usedCoins
    have hBaseEq : base = (N + 1 - trace.calls) * page := rfl
    change t.coin = coin + ((step trace i).calls - trace.calls) * fuel at hCoin
    change CompleteDriverMemory literalBound globalMemory page (base - ((step trace i).calls - trace.calls) * page)
      Input (step trace i).rows t.memory at hState
    by_cases hGood : good cbox
    · have hStep : step trace i = ⟨trace.calls + 1, trace.rows ++ emit cbox trace.calls⟩ := by
        exact if_pos hGood
      rw [hStep] at hCoin hState ⊢
      have hDelta : trace.calls + 1 - trace.calls = 1 := by omega
      have hCoin' : t.coin = (trace.calls + 1) * fuel := by
        simpa only [hDelta, Nat.one_mul, hCoinBase, Nat.add_mul] using hCoin
      have hAddr : base - page = (N + 1 - (trace.calls + 1)) * page := by
        calc
          base - page = base - 1 * page := by rw [Nat.one_mul]
          _ = (N + 1 - (trace.calls + 1)) * page := by rw [hBaseEq, ← Nat.sub_mul, Nat.sub_sub]
      have hRows' : (trace.rows ++ emit cbox trace.calls).length ≤ m + (trace.calls + 1) * rowBound := by
        obtain ⟨final, _, _, _, hRow, _, _, _, _, hEmit, _⟩ := hCall i trace.calls hGood
        rw [List.length_append, hEmit, recordedGuestRows_length, Nat.add_mul, Nat.one_mul]
        omega
      have hState' : CompleteDriverMemory literalBound globalMemory page (base - page) Input
            (trace.rows ++ emit cbox trace.calls) t.memory := by
        simpa only [hDelta, Nat.one_mul] using hState
      refine ⟨by change trace.calls + 1 + (i.val + remaining) ≤ N; omega, hRows', hCoin', ?_⟩
      change CompleteDriverMemory literalBound globalMemory page ((N + 1 - (trace.calls + 1)) * page)
        Input (trace.rows ++ emit cbox trace.calls) t.memory
      rw [← hAddr]
      exact hState'
    · have hStep : step trace i = trace := if_neg hGood
      rw [hStep] at hCoin hState ⊢
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hCoin hState
      exact ⟨by omega, hRows, hCoin.trans hCoinBase, hState⟩
  obtain ⟨used, hUsed, coin', mem', hRun, hRep⟩ :=
    throughReplayedOrdinalLoop (by omega) P ω entry exit reg.remainingBoxes bound limit hCount hGuard step
      (fun n => Rep (n + remaining)) hStep trace coin memory hCounter hTrace
  have hRowsFold : (List.finRange limit).reverse.foldl step trace =
      (embeddingOrdinalBoxes hB e).foldl (replayGeometricBox good emit) trace := by
    simp only [embeddingOrdinalBoxes, List.foldl_map, step, Function.comp_def]
    all_goals rfl
  rw [Nat.zero_add, hRowsFold] at hRep
  exact ⟨used, hUsed, coin', mem', hRun, hRep⟩

private theorem finishCompleteReplay {m w : ℕ} (hm : 0 < m) (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (literalBound capacity page fuel rowBound : ℕ) (globalMemory : ℤ → BitVec w) (input : List ℤ)
    (trace : GeometricReplay m) (hTrace : CompleteReplayInvariant literalBound capacity page fuel rowBound globalMemory
      input 0 trace s.coin s.memory)
    (hRows : outputRowStart m (m + capacity * rowBound) ≤ page) (hPage : page < 2 ^ w)
    (hStride : globalMemory (defaultCompleteDriverRegisters m literalBound).stride = BitVec.ofNat w (2 * m)) :
    let reg := defaultCompleteDriverRegisters m literalBound
    CodeAt P s.pc (finishProfileOutputCode reg.outputPointer reg.stride) →
    ∃ out, exec P ω 3 s.pc s.coin s.memory = some out ∧ outCount out ≤ m + capacity * rowBound ∧
      outRatSet m out = {x | x ∈ trace.rows} := by
  intro reg hCode
  have hCapacity : trace.calls ≤ capacity := by simpa only [Nat.add_zero] using hTrace.hasSpace
  have hLength := hTrace.rowsBound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCapacity) m)
  have hWidth : outputRowStart m trace.rows.length < 2 ^ w :=
    (((outputRowStart_mono m) hLength).trans hRows).trans_lt hPage
  have hStrideFits : 2 * m < 2 ^ w := by
    have hWidth' : 2 * m ≤ outputRowStart m (m + capacity * rowBound) := by
      have h := (outputRowStart_mono m) (show 1 ≤ m + capacity * rowBound by omega)
      change 1 + 2 * (1 * m) ≤ _ at h
      omega
    exact (hWidth'.trans hRows).trans_lt hPage
  have hS : s.memory reg.stride = BitVec.ofNat w (2 * m) :=
    (hTrace.state.fixedWords 27 (by omega) (by decide) (by decide)).trans hStride
  obtain ⟨hExec, hCount, hDecoded⟩ := finishProfileOutput P ω s reg.outputPointer reg.stride hm
    (by have hd : reg.stride < -31 := driverSpillRegister_deep _ _; omega)
    hWidth hStrideFits hTrace.state.cursor hS hTrace.state.one hCode
  let out (j : ℤ) := if j = 0 then BitVec.ofNat w trace.rows.length else s.memory j
  refine ⟨out, hExec, ?_, ?_⟩
  · have hc : outCount out = trace.rows.length := hCount
    rwa [hc]
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [show outCount out = trace.rows.length from hCount] at hr
    rw [hDecoded, hTrace.state.lower.decoded r hr]
    exact List.getElem_mem hr
  · intro hx
    obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.1 hx
    exact ⟨r, by rw [show outCount out = trace.rows.length from hCount]; exact hr,
      by rw [show outRatVec m out r = outRatVec m s.memory r from hDecoded r, hTrace.state.lower.decoded r hr]; exact he.symm⟩

private theorem throughComputeRadixCapacity {m w : ℕ} (P : List Instr) (ω : Coins) (s : ExecutionPoint w)
    (literalBound ℓ D : ℕ)
    (hExponent : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyExponent = BitVec.ofNat w ℓ)
    (hFactor : s.memory (defaultCompleteDriverRegisters m literalBound).radixFactor = BitVec.ofNat w D)
    (hBoxFactor : s.memory (defaultCompleteDriverRegisters m literalBound).capacityFactor = BitVec.ofNat w (m * m ^ m))
    (hOne : s.memory (-15) = BitVec.ofNat w 1)
    (hCode : CodeAt P s.pc (completeRadixCapacityCode (defaultCompleteDriverRegisters m literalBound))) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let B := D * (ℓ + 1) + 1
    ∃ t, RunsThrough P ω (m + 5) s t ∧ t.pc = s.pc + (completeRadixCapacityCode reg).length ∧ t.coin = s.coin ∧
      t.memory reg.radix = BitVec.ofNat w B ∧ t.memory reg.capacity = BitVec.ofNat w (m * (m ^ m * B ^ m)) ∧
      ∀ j : ℤ, j ≠ reg.firstProduct → j ≠ reg.radix → j ≠ reg.capacity → t.memory j = s.memory j := by
  let reg := defaultCompleteDriverRegisters m literalBound
  let B := D * (ℓ + 1) + 1
  let arithmetic : List NaturalArithmeticInstruction :=
    [.add reg.firstProduct reg.accuracyExponent (-15), .multiply reg.radix reg.radixFactor reg.firstProduct,
      .add reg.radix reg.radix (-15)]
  let power := powerByFixedExponentCode reg.capacity reg.radix m
  let scale := [Instr.mul reg.capacity reg.capacity reg.capacityFactor]
  obtain ⟨hPrefix, hTail⟩ := (show CodeAt P s.pc (arithmetic.map NaturalArithmeticInstruction.compile ++ (power ++ scale))
    from hCode).split
  obtain ⟨hPower, hScale⟩ := hTail.split
  let inputs := [(reg.accuracyExponent, ℓ), (reg.radixFactor, D), (reg.capacityFactor, m * m ^ m), ((-15 : ℤ), 1)]
  have hInputs (p : ℤ × ℕ) (hp : p ∈ inputs) : s.memory p.1 = BitVec.ofNat w p.2 := by
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hExponent
    · exact hFactor
    · exact hBoxFactor
    · exact hOne
  let source := naturalMemoryUnderWords s.memory inputs
  let mid : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    BitVec.ofNat w (arithmetic.foldl NaturalArithmeticInstruction.interpret source j)⟩
  have hRun : RunsThrough P ω 3 s mid :=
    throughNaturalArithmetic P ω s arithmetic source (naturalMemoryUnderWords_sound _ _ hInputs) hPrefix
  have hinj {a b : ℕ} : driverSpillRegister literalBound a = driverSpillRegister literalBound b ↔ a = b :=
    (driverSpillRegister_injective literalBound).eq_iff
  have hDeep (n : ℕ) : driverSpillRegister literalBound n ≠ -15 := by
    have h := driverSpillRegister_deep literalBound n
    omega
  have hB : mid.memory reg.radix = BitVec.ofNat w B := by
    simp [mid, arithmetic, source, inputs, reg, B, NaturalArithmeticInstruction.interpret, naturalMemoryUnderWords,
      defaultCompleteDriverRegisters, hinj, hDeep, Ne.symm (hDeep 0), Ne.symm (hDeep 9), Ne.symm (hDeep 10), Ne.symm (hDeep 20),
      Ne.symm (hDeep 13)]
  have hKeep (j : ℤ) (h0 : j ≠ reg.firstProduct) (h1 : j ≠ reg.radix) : mid.memory j = s.memory j := by
    simp only [mid, arithmetic, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret, if_neg h0, if_neg h1]
    exact (naturalMemoryUnderWords_sound _ _ hInputs j).symm
  have hPower' : CodeAt P mid.pc power := hPower
  have hDistinct : reg.capacity ≠ reg.radix := by simp [reg, defaultCompleteDriverRegisters, hinj]
  obtain ⟨a, hPowRun, hAPc, hACoin, hPowVal, hAKeep⟩ :=
    throughPowerByFixedExponent P ω mid reg.capacity reg.radix hDistinct m B hB hPower'
  have hMul : P.getD a.pc Instr.halt = .mul reg.capacity reg.capacity reg.capacityFactor := by
    rw [hAPc]
    have hx : P.getD (s.pc + (arithmetic.map NaturalArithmeticInstruction.compile).length + power.length) Instr.halt =
        .mul reg.capacity reg.capacity reg.capacityFactor := by
      simpa only [scale, Nat.add_zero, List.getD_cons_zero] using hScale 0 Nat.zero_lt_one
    convert hx using 2
    simp only [mid, arithmetic, power, powerByFixedExponentCode, List.length_cons, List.length_nil,
      List.length_map, List.length_replicate]
    omega
  have hFact : a.memory reg.capacityFactor = BitVec.ofNat w (m * m ^ m) := by
    rw [hAKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]),
      hKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj]), hBoxFactor]
  let t : ExecutionPoint w := ⟨a.pc + 1, a.coin, fun j => if j = reg.capacity
    then BitVec.ofNat w (B ^ m * (m * m ^ m)) else a.memory j⟩
  have hEnd : RunsThrough P ω 1 a t := throughMachineStep (by
    simp only [machineStep, hMul, hPowVal, hFact, BitVec.ofNat_mul_ofNat, t])
  refine ⟨t, ?_, ?_, hACoin, ?_, ?_, ?_⟩
  · rw [show m + 5 = 3 + (1 + m) + 1 by omega]
    exact (hRun.trans hPowRun).trans hEnd
  · simp only [t, hAPc, mid, completeRadixCapacityCode, powerByFixedExponentCode, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil, Nat.zero_add]
    omega
  · change (if reg.radix = reg.capacity then _ else a.memory reg.radix) = BitVec.ofNat w B
    rw [if_neg hDistinct.symm]
    exact (hAKeep _ hDistinct.symm).trans hB
  · change (if reg.capacity = reg.capacity then _ else a.memory reg.capacity) = _
    rw [if_pos rfl]
    congr 1
    ring
  · intro j hj0 hj1 hj2
    change (if j = reg.capacity then _ else a.memory j) = s.memory j
    rw [if_neg hj2]
    exact (hAKeep j hj2).trans (hKeep j hj0 hj1)

private theorem throughCalculateDriverPrecisions {m w : ℕ} (hw : 2 ≤ w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound ℓ p n widthFactor : ℕ)
    (hAccuracy : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyExponent = BitVec.ofNat w ℓ)
    (hBudget : s.memory (defaultCompleteDriverRegisters m literalBound).budgetExponent = BitVec.ofNat w p)
    (hWidthFactor : s.memory (defaultCompleteDriverRegisters m literalBound).widthFactor = BitVec.ofNat w widthFactor)
    (hJobs : s.memory (defaultCompleteDriverRegisters m literalBound).jobs = BitVec.ofNat w n)
    (hVFit : (ℓ + p + 1) * widthFactor ≤ 2 ^ (w - 1)) (hℓFit : ℓ ≤ 2 ^ (w - 1))
    (hNFit : n + 2 ≤ 2 ^ (w - 1))
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (calculateDriverPrecisionsCode s.pc (defaultCompleteDriverRegisters m literalBound))) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let v := (ℓ + p + 1) * widthFactor
    ∃ t, RunsThrough P ω (14 + 4 * v + 4 * ℓ + 5 * Nat.log2 (n + 2)) s t ∧ t.pc = s.pc + 23 ∧ t.coin = s.coin ∧
      t.memory reg.guestWidth = BitVec.ofNat w v ∧ t.memory reg.page = BitVec.ofNat w (2 ^ v) ∧
      t.memory reg.accuracyDenominator = BitVec.ofNat w (2 ^ ℓ) ∧
      t.memory (-26) = BitVec.ofNat w (Nat.log2 (n + 2) + 1) ∧
      ∀ j : ℤ, j ≠ reg.guestWidth → j ≠ reg.page → j ≠ reg.accuracyDenominator →
        j ≠ -17 → j ≠ -24 → j ≠ -25 → j ≠ -26 → t.memory j = s.memory j := by
  let reg := defaultCompleteDriverRegisters m literalBound
  let v := (ℓ + p + 1) * widthFactor
  let arithmetic : List NaturalArithmeticInstruction :=
    [.add reg.guestWidth reg.accuracyExponent reg.budgetExponent, .add reg.guestWidth reg.guestWidth (-15),
      .multiply reg.guestWidth reg.guestWidth reg.widthFactor]
  let page := powerOfTwoFromRegisterCode (s.pc + 3) reg.page reg.guestWidth
  let eps := powerOfTwoFromRegisterCode (s.pc + 9) reg.accuracyDenominator reg.accuracyExponent
  let logInit : List NaturalArithmeticInstruction := [.add (-17) (-15) (-15), .add (-24) reg.jobs (-17), .one (-26)]
  let logLoop := floorLogWordCode (s.pc + 18) (s.pc + 23)
  obtain ⟨hFirst, hTail⟩ := (show CodeAt P s.pc (arithmetic.map NaturalArithmeticInstruction.compile ++
    (page ++ (eps ++ (logInit.map NaturalArithmeticInstruction.compile ++ logLoop)))) from hCode).split
  obtain ⟨hPage, hTail'⟩ := hTail.split
  obtain ⟨hEps, hTail''⟩ := hTail'.split
  obtain ⟨hLogInit, hLogLoop⟩ := hTail''.split
  have hW : 0 < w := by omega
  have hinj {a b : ℕ} : driverSpillRegister literalBound a = driverSpillRegister literalBound b ↔ a = b :=
    (driverSpillRegister_injective literalBound).eq_iff
  have hDeep (idx : ℕ) (j : ℤ) (hj : -31 ≤ j) : driverSpillRegister literalBound idx ≠ j := by
    have h := driverSpillRegister_deep literalBound idx
    omega
  have hDeepOne (idx : ℕ) : driverSpillRegister literalBound idx ≠ -15 := hDeep idx (-15) (by decide)
  have hOneDeep (idx : ℕ) : (-15 : ℤ) ≠ driverSpillRegister literalBound idx := (hDeepOne idx).symm
  have hOne' : s.memory (-15) = BitVec.ofNat w 1 := by rw [← BitVec.ofInt_natCast w 1]; exact hOne
  let input := [(reg.accuracyExponent, ℓ), (reg.budgetExponent, p), (reg.widthFactor, widthFactor), ((-15 : ℤ), 1)]
  have hInput (q : ℤ × ℕ) (hq : q ∈ input) : s.memory q.1 = BitVec.ofNat w q.2 := by
    simp only [input, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hAccuracy
    · exact hBudget
    · exact hWidthFactor
    · exact hOne'
  let initial := naturalMemoryUnderWords s.memory input
  let a : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    BitVec.ofNat w (arithmetic.foldl NaturalArithmeticInstruction.interpret initial j)⟩
  have hFirstRun : RunsThrough P ω 3 s a :=
    throughNaturalArithmetic P ω s arithmetic initial (naturalMemoryUnderWords_sound _ _ hInput) hFirst
  have hV : a.memory reg.guestWidth = BitVec.ofNat w v := by
    simp [a, arithmetic, reg, v, initial, input, NaturalArithmeticInstruction.interpret, naturalMemoryUnderWords,
      defaultCompleteDriverRegisters, hinj, hDeepOne, hOneDeep]
  have hA (j : ℤ) (hj : j ≠ reg.guestWidth) : a.memory j = s.memory j := by
    simp only [a, arithmetic, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret, if_neg hj]
    exact (naturalMemoryUnderWords_sound _ _ hInput j).symm
  obtain ⟨b, hPageRun, hBPc, hBCoin, hPageRes, hB⟩ := throughPowerOfTwoFromRegister hW P ω a reg.page reg.guestWidth
    v (driverSpillRegister_deep _ _) hV hVFit
    ((hA _ (by exact (hDeep 17 (-15) (by decide)).symm)).trans hOne)
    (by change (a.memory (-16)).toInt < 0; rwa [hA _ (by exact (hDeep 17 (-16) (by decide)).symm)]) hPage
  have hbPC : b.pc = s.pc + 9 := hBPc
  have hEps' : CodeAt P b.pc (powerOfTwoFromRegisterCode b.pc reg.accuracyDenominator reg.accuracyExponent) := by
    rw [hbPC]
    exact hEps
  have hBKeep (j : ℤ) (h0 : j ≠ reg.page) (h1 : j ≠ -17) (h2 : j ≠ reg.guestWidth) : b.memory j = s.memory j :=
    (hB j h0 h1).trans (hA j h2)
  obtain ⟨c, hEpsRun, hCPc, hCCoin, hEpsRes, hC⟩ := throughPowerOfTwoFromRegister hW P ω b
    reg.accuracyDenominator reg.accuracyExponent ℓ (driverSpillRegister_deep _ _)
    ((hBKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (hDeep _ _ (by decide))
      (by simp [reg, defaultCompleteDriverRegisters, hinj])).trans hAccuracy) hℓFit
    ((hBKeep _ (hDeep _ _ (by decide)).symm (by decide) (hDeep _ _ (by decide)).symm).trans hOne)
    (by rwa [hBKeep _ (hDeep _ _ (by decide)).symm (by decide) (hDeep _ _ (by decide)).symm]) hEps'
  have hcPC : c.pc = s.pc + 15 := hCPc.trans (congrArg (· + 6) hbPC)
  have hCKeep (j : ℤ) (h0 : j ≠ reg.accuracyDenominator) (h1 : j ≠ reg.page) (h2 : j ≠ -17)
      (h3 : j ≠ reg.guestWidth) : c.memory j = s.memory j := (hC j h0 h2).trans (hBKeep j h1 h2 h3)
  let logWords := [(reg.jobs, n), ((-15 : ℤ), 1)]
  have hLogWords (q : ℤ × ℕ) (hq : q ∈ logWords) : c.memory q.1 = BitVec.ofNat w q.2 := by
    simp only [logWords, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (hCKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj])
        (hDeep _ _ (by decide)) (by simp [reg, defaultCompleteDriverRegisters, hinj])).trans hJobs
    · exact (hCKeep _ (hDeep _ _ (by decide)).symm (hDeep _ _ (by decide)).symm (by decide)
        (hDeep _ _ (by decide)).symm).trans hOne'
  let logInitial := naturalMemoryUnderWords c.memory logWords
  let beforeLog : ExecutionPoint w := ⟨c.pc + 3, c.coin, fun j =>
    BitVec.ofNat w (logInit.foldl NaturalArithmeticInstruction.interpret logInitial j)⟩
  have hLogInit' : CodeAt P c.pc (logInit.map NaturalArithmeticInstruction.compile) := by rw [hcPC]; exact hLogInit
  have hBeforeLog : RunsThrough P ω 3 c beforeLog :=
    throughNaturalArithmetic P ω c logInit logInitial (naturalMemoryUnderWords_sound _ _ hLogWords) hLogInit'
  have hBeforeKeep (j : ℤ) (h17 : j ≠ -17) (h24 : j ≠ -24) (h26 : j ≠ -26) : beforeLog.memory j = c.memory j := by
    simp only [beforeLog, logInit, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret,
      if_neg h26, if_neg h24, if_neg h17]
    exact (naturalMemoryUnderWords_sound _ _ hLogWords j).symm
  have hLog₁ : beforeLog.memory (-17) = BitVec.ofNat w 2 := by
    simp [beforeLog, logInit, logInitial, logWords, naturalMemoryUnderWords, NaturalArithmeticInstruction.interpret, reg,
      defaultCompleteDriverRegisters, (hDeep 1 (-15) (by decide)).symm]
  have hLog₂ : beforeLog.memory (-24) = BitVec.ofNat w (n + 2) := by
    simp [beforeLog, logInit, logInitial, logWords, naturalMemoryUnderWords, NaturalArithmeticInstruction.interpret, reg,
      defaultCompleteDriverRegisters, hDeep 1 (-17) (by decide), hOneDeep]
  have hLog₃ : beforeLog.memory (-26) = BitVec.ofNat w 1 := by simp [beforeLog, logInit, NaturalArithmeticInstruction.interpret]
  have hLogLoop' : CodeAt P (s.pc + 18) (floorLogWordCode (s.pc + 18) (s.pc + 23)) := hLogLoop
  have hLogPC : beforeLog.pc = s.pc + 18 := congrArg (· + 3) hcPC
  obtain ⟨out, hLogRun, hResult, hLogKeep⟩ := throughFloorLogWord hw P ω (s.pc + 18) (s.pc + 23)
    beforeLog.coin (n + 2) 1 beforeLog.memory hLogLoop' hNFit hLog₂ hLog₃
    ((hBeforeKeep _ (by decide) (by decide) (by decide)).trans
      ((hCKeep _ (hDeep _ _ (by decide)).symm (hDeep _ _ (by decide)).symm (by decide)
        (hDeep _ _ (by decide)).symm).trans hOne')) hLog₁
    (by rw [hBeforeKeep _ (by decide) (by decide) (by decide),
      hCKeep _ (hDeep _ _ (by decide)).symm (hDeep _ _ (by decide)).symm (by decide) (hDeep _ _ (by decide)).symm]; exact hJump)
  have hLogRun' : RunsThrough P ω (5 * Nat.log2 (n + 2) + 2) beforeLog
      ⟨s.pc + 23, beforeLog.coin, out⟩ := by
    have hEq : (⟨s.pc + 18, beforeLog.coin, beforeLog.memory⟩ : ExecutionPoint w) = beforeLog := by
      rw [← hLogPC]
    rw [hEq] at hLogRun
    exact hLogRun
  have hRestore (j : ℤ) (h17 : j ≠ -17) (h24 : j ≠ -24) (h25 : j ≠ -25) (h26 : j ≠ -26) : out j = c.memory j :=
    (hLogKeep j h24 h25 h26).trans (hBeforeKeep j h17 h24 h26)
  refine ⟨⟨s.pc + 23, beforeLog.coin, out⟩, ?_, rfl, hCCoin.trans hBCoin, ?_, ?_, ?_,
    by simpa only [Nat.add_comm 1 (Nat.log2 (n + 2))] using hResult, ?_⟩
  · rw [show 14 + 4 * v + 4 * ℓ + 5 * Nat.log2 (n + 2) =
      3 + (4 * v + 3) + (4 * ℓ + 3) + 3 + (5 * Nat.log2 (n + 2) + 2) by omega]
    exact ((((hFirstRun.trans hPageRun).trans hEpsRun).trans hBeforeLog).trans hLogRun')
  · change out reg.guestWidth = _
    rw [hRestore (reg.guestWidth) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)),
      hC (reg.guestWidth) (by simp [reg, defaultCompleteDriverRegisters, hinj]) (hDeep _ _ (by decide)),
      hB (reg.guestWidth) (by simp [reg, defaultCompleteDriverRegisters, hinj]) (hDeep _ _ (by decide))]
    exact hV
  · change out reg.page = _
    rw [hRestore (reg.page) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)),
      hC (reg.page) (by simp [reg, defaultCompleteDriverRegisters, hinj]) (hDeep _ _ (by decide))]
    exact hPageRes
  · change out reg.accuracyDenominator = _
    rw [hRestore (reg.accuracyDenominator) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide)) (hDeep _ _ (by decide))]
    exact hEpsRes
  · intro j h0 h1 h2 h17 h24 h25 h26
    exact (hRestore j h17 h24 h25 h26).trans (hCKeep j h2 h1 h17 h0)

private theorem throughInitializeDriverClocks {m w : ℕ} (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound ℓ p n C c : ℕ)
    (hAccuracy : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyExponent = BitVec.ofNat w ℓ)
    (hBudget : s.memory (defaultCompleteDriverRegisters m literalBound).budgetExponent = BitVec.ofNat w p)
    (hJobs : s.memory (defaultCompleteDriverRegisters m literalBound).jobs = BitVec.ofNat w n)
    (hAccuracyPower : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyDenominator = BitVec.ofNat w (2 ^ ℓ))
    (hTimeFactor : s.memory (defaultCompleteDriverRegisters m literalBound).timeFactor = BitVec.ofNat w C)
    (hLog : s.memory (-26) = BitVec.ofNat w (Nat.log2 (n + 2) + 1))
    (hOne : s.memory (-15) = BitVec.ofNat w 1)
    (hCode : CodeAt P s.pc (initializeDriverClocksCode c (defaultCompleteDriverRegisters m literalBound))) :
    let reg := defaultCompleteDriverRegisters m literalBound
    ∃ t, RunsThrough P ω (10 + c + (m - 1)) s t ∧
      t.pc = s.pc + (initializeDriverClocksCode c reg).length ∧ t.coin = s.coin ∧
      t.memory reg.error = BitVec.ofNat w (C * integerPolylog n ℓ p c) ∧
      t.memory reg.fuel = BitVec.ofNat w (partialIntegerClock n (m - 1) ℓ p C c) ∧
      ∀ j : ℤ, j ≠ reg.firstProduct → j ≠ reg.secondProduct → j ≠ reg.logProduct → j ≠ reg.error →
        j ≠ reg.fuel → t.memory j = s.memory j := by
  let reg := defaultCompleteDriverRegisters m literalBound
  let L := (Nat.log2 (n + 2) + 1) * (ℓ + 1) * (p + 1)
  let A := C * integerPolylog n ℓ p c
  let Q := (2 ^ ℓ) ^ (m - 1)
  let initialCode : List NaturalArithmeticInstruction := [.add reg.firstProduct reg.accuracyExponent (-15),
    .add reg.secondProduct reg.budgetExponent (-15), .multiply reg.logProduct reg.firstProduct reg.secondProduct,
    .multiply reg.logProduct reg.logProduct (-26)]
  let errorCode := powerByFixedExponentCode reg.error reg.logProduct c
  let scaleCode := [Instr.mul reg.error reg.error reg.timeFactor]
  let powerCode := powerByFixedExponentCode reg.firstProduct reg.accuracyDenominator (m - 1)
  let finalCode : List NaturalArithmeticInstruction := [.add reg.firstProduct reg.firstProduct reg.jobs,
    .multiply reg.fuel reg.firstProduct reg.error, .add reg.fuel reg.fuel (-15)]
  obtain ⟨hInit, hRest⟩ := (show CodeAt P s.pc (initialCode.map NaturalArithmeticInstruction.compile ++
    (errorCode ++ (scaleCode ++ (powerCode ++ finalCode.map NaturalArithmeticInstruction.compile)))) from hCode).split
  obtain ⟨hError, hRest'⟩ := hRest.split
  obtain ⟨hScale, hRest''⟩ := hRest'.split
  obtain ⟨hPower, hFinal⟩ := hRest''.split
  have hinj {a b : ℕ} : driverSpillRegister literalBound a = driverSpillRegister literalBound b ↔ a = b :=
    (driverSpillRegister_injective literalBound).eq_iff
  have hDeep (idx : ℕ) (j : ℤ) (hj : -31 ≤ j) : driverSpillRegister literalBound idx ≠ j := by
    have h := driverSpillRegister_deep literalBound idx
    omega
  have hDeepOne (idx : ℕ) : driverSpillRegister literalBound idx ≠ -15 := hDeep idx (-15) (by decide)
  have hOneDeep (idx : ℕ) : (-15 : ℤ) ≠ driverSpillRegister literalBound idx := (hDeepOne idx).symm
  have hDeepLog (idx : ℕ) : driverSpillRegister literalBound idx ≠ -26 := hDeep idx (-26) (by decide)
  have hLogDeep (idx : ℕ) : (-26 : ℤ) ≠ driverSpillRegister literalBound idx := (hDeepLog idx).symm
  let words := [(reg.accuracyExponent, ℓ), (reg.budgetExponent, p), ((-15 : ℤ), 1), ((-26 : ℤ), Nat.log2 (n + 2) + 1)]
  have hWords (item : ℤ × ℕ) (hi : item ∈ words) : s.memory item.1 = BitVec.ofNat w item.2 := by
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hAccuracy
    · exact hBudget
    · exact hOne
    · exact hLog
  let model := naturalMemoryUnderWords s.memory words
  let first : ExecutionPoint w := ⟨s.pc + 4, s.coin, fun j =>
    BitVec.ofNat w (initialCode.foldl NaturalArithmeticInstruction.interpret model j)⟩
  have hFirst : RunsThrough P ω 4 s first :=
    throughNaturalArithmetic P ω s initialCode model (naturalMemoryUnderWords_sound _ _ hWords) hInit
  have hLogProduct : first.memory reg.logProduct = BitVec.ofNat w L := by
    simp only [first, initialCode, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret]
    simp [reg, model, words, naturalMemoryUnderWords, defaultCompleteDriverRegisters, hinj, hDeepOne, hOneDeep,
      hDeepLog, hLogDeep, L, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hKeepFirst (j : ℤ) (h0 : j ≠ reg.firstProduct) (h1 : j ≠ reg.secondProduct) (h2 : j ≠ reg.logProduct) :
      first.memory j = s.memory j := by
    simp only [first, initialCode, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret,
      if_neg h0, if_neg h1, if_neg h2]
    exact (naturalMemoryUnderWords_sound _ _ hWords j).symm
  obtain ⟨a, hErrorRun, hAPc, hACoin, hAPower, hAKeep⟩ := throughPowerByFixedExponent P ω first
    reg.error reg.logProduct (by simp [reg, defaultCompleteDriverRegisters, hinj]) c L hLogProduct hError
  have hp : P.getD a.pc Instr.halt = .mul reg.error reg.error reg.timeFactor := by
    rw [hAPc]
    have hx : P.getD (s.pc + (initialCode.map NaturalArithmeticInstruction.compile).length + errorCode.length) Instr.halt =
        .mul reg.error reg.error reg.timeFactor := by
      simpa only [scaleCode, Nat.add_zero, List.getD_cons_zero] using hScale 0 Nat.zero_lt_one
    convert hx using 2
    simp only [first, initialCode, List.length_map, List.length_cons, List.length_nil, errorCode,
      powerByFixedExponentCode, List.length_replicate]
    omega
  have hC : a.memory reg.timeFactor = BitVec.ofNat w C := by
    rw [hAKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]),
      hKeepFirst _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj])
        (by simp [reg, defaultCompleteDriverRegisters, hinj]), hTimeFactor]
  let b : ExecutionPoint w := ⟨a.pc + 1, a.coin, fun j =>
    if j = reg.error then BitVec.ofNat w A else a.memory j⟩
  have hBRun : RunsThrough P ω 1 a b := throughMachineStep (by
    have hAProd : L ^ c * C = A := by simp only [A, integerPolylog, L, Nat.mul_comm]
    simp only [machineStep, hp, hAPower, hC, BitVec.ofNat_mul_ofNat, hAProd, b])
  have hBKeep (j : ℤ) (hj : j ≠ reg.error) : b.memory j = first.memory j := by
    simp only [b, if_neg hj]
    exact hAKeep j hj
  have hPower' : CodeAt P b.pc powerCode := by
    have hp' : b.pc = s.pc + (initialCode.map NaturalArithmeticInstruction.compile).length + errorCode.length +
        scaleCode.length := by
      change a.pc + 1 = _
      rw [hAPc]
      simp only [first, initialCode, List.length_map, List.length_cons, List.length_nil, errorCode,
        powerByFixedExponentCode, List.length_replicate, scaleCode]
      omega
    rwa [hp']
  have hEps : b.memory reg.accuracyDenominator = BitVec.ofNat w (2 ^ ℓ) := by
    rw [hBKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]),
      hKeepFirst _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj])
        (by simp [reg, defaultCompleteDriverRegisters, hinj]), hAccuracyPower]
  obtain ⟨d, hPowerRun, hDPc, hDCoin, hDPow, hDKeep⟩ := throughPowerByFixedExponent P ω b reg.firstProduct
    reg.accuracyDenominator (by simp [reg, defaultCompleteDriverRegisters, hinj]) (m - 1) (2 ^ ℓ) hEps hPower'
  have hDError : d.memory reg.error = BitVec.ofNat w A := by
    rw [hDKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj])]
    simp only [b, if_true]
  let finalValues := [(reg.firstProduct, Q), (reg.jobs, n), (reg.error, A), ((-15 : ℤ), 1)]
  have hDStable (j : ℤ) (h0 : j ≠ reg.firstProduct) (h1 : j ≠ reg.secondProduct)
      (h2 : j ≠ reg.logProduct) (h3 : j ≠ reg.error) : d.memory j = s.memory j :=
    (hDKeep j h0).trans ((hBKeep j h3).trans (hKeepFirst j h0 h1 h2))
  have hFinalWords (item : ℤ × ℕ) (hi : item ∈ finalValues) : d.memory item.1 = BitVec.ofNat w item.2 := by
    simp only [finalValues, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hDPow
    · rw [hDStable _ (by simp [reg, defaultCompleteDriverRegisters, hinj])
        (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj])
        (by simp [reg, defaultCompleteDriverRegisters, hinj]), hJobs]
    · exact hDError
    · rw [hDStable _ (hOneDeep 20) (hOneDeep 21) (hOneDeep 22) (hOneDeep 23), hOne]
  let modelFinal := naturalMemoryUnderWords d.memory finalValues
  let t : ExecutionPoint w := ⟨d.pc + 3, d.coin, fun j =>
    BitVec.ofNat w (finalCode.foldl NaturalArithmeticInstruction.interpret modelFinal j)⟩
  have hFinal' : CodeAt P d.pc (finalCode.map NaturalArithmeticInstruction.compile) := by
    have hp' : d.pc = s.pc + (initialCode.map NaturalArithmeticInstruction.compile).length + errorCode.length +
        scaleCode.length + powerCode.length := by
      rw [hDPc]
      change a.pc + 1 + 1 + (m - 1) = _
      rw [hAPc]
      simp only [first, initialCode, powerCode, powerByFixedExponentCode, errorCode, scaleCode, List.length_cons,
        List.length_nil, List.length_map, List.length_replicate]
      omega
    rwa [hp']
  have hFinalRun : RunsThrough P ω 3 d t :=
    throughNaturalArithmetic P ω d finalCode modelFinal (naturalMemoryUnderWords_sound _ _ hFinalWords) hFinal'
  have hTKeep (j : ℤ) (h0 : j ≠ reg.firstProduct) (h1 : j ≠ reg.fuel) : t.memory j = d.memory j := by
    simp only [t, finalCode, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret, if_neg h0, if_neg h1]
    exact (naturalMemoryUnderWords_sound _ _ hFinalWords j).symm
  refine ⟨t, ?_, ?_, hDCoin.trans hACoin, ?_, ?_, ?_⟩
  · rw [show 10 + c + (m - 1) = 4 + (1 + c) + 1 + (1 + (m - 1)) + 3 by omega]
    exact ((((hFirst.trans hErrorRun).trans hBRun).trans hPowerRun).trans hFinalRun)
  · simp only [t, hDPc, b, hAPc, first, initializeDriverClocksCode, powerByFixedExponentCode, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, Nat.zero_add]
    omega
  · exact (hTKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj]) (by simp [reg, defaultCompleteDriverRegisters, hinj])).trans hDError
  · simp [t, finalCode, modelFinal, finalValues, naturalMemoryUnderWords, NaturalArithmeticInstruction.interpret, reg,
      defaultCompleteDriverRegisters, hinj, hDeepOne, hOneDeep]
    congr 1
    simp only [A, Q, partialIntegerClock]
    ring
  · intro j h0 h1 h2 h3 h4
    exact (hTKeep j h0 h4).trans (hDStable j h0 h1 h2 h3)

private theorem throughInitializeFramesAndBaseline {m w ℓ : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (s : ExecutionPoint w) (literalBound page capacity : ℕ) (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hPrefix : J.length + 2 ≤ page) (hArchive : page + J.length + 2 ≤ 2 ^ (w - 1))
    (hSpace : outputRowStart m m ≤ page) (hInputLength : (completeInput ℓ J targets q).length ≤ 2 * page)
    (hMach : m < 2 ^ w) (hSum : J.sum < 2 ^ w)
    (hLen : s.memory (defaultCompleteDriverRegisters m literalBound).prefixLength = BitVec.ofNat w (J.length + 2))
    (hPage : s.memory (defaultCompleteDriverRegisters m literalBound).page = BitVec.ofNat w page)
    (hCapacity : s.memory (defaultCompleteDriverRegisters m literalBound).capacity = BitVec.ofNat w capacity)
    (hTotal : s.memory (-31) = BitVec.ofNat w J.sum) (hZero : s.memory (-28) = 0)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hCode : CodeAt P s.pc (initializeFramesAndBaselineCode s.pc (defaultCompleteDriverRegisters m literalBound))) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let body := initializeFramesAndBaselineCode s.pc reg
    ∃ steps ≤ 7 * (J.length + 2) + outputRowStart m m + m + 12 + 2 * m * m, ∃ t,
      RunsThrough P ω steps s t ∧ t.pc = s.pc + body.length ∧ t.coin = s.coin ∧
      t.memory reg.frame = BitVec.ofNat w ((capacity + 1) * page) ∧
      t.memory reg.outputPointer = BitVec.ofNat w (outputRowStart m m) ∧
      outCount t.memory = m ∧ outRatSet m t.memory = Set.range (singleMachineProfile J : Fin m → _) ∧
      (∀ i < J.length + 2, t.memory ((page : ℤ) + i) = loadWords w (completeInput ℓ J targets q) (i : ℤ)) ∧
      (∀ j : ℤ, (2 * page : ℕ) ≤ j → t.memory j = 0) ∧
      (∀ j : ℤ, (j < -31 ∨ j = -15 ∨ j = -16 ∨ j = -28) → j ≠ reg.frame →
        j ≠ reg.outputPointer → t.memory j = s.memory j) := by
  let reg := defaultCompleteDriverRegisters m literalBound
  let init := archiveCompleteInputSetupCode reg
  let archive := copyStoredArrayCode (s.pc + 3) (s.pc + 13)
  let frames : List NaturalArithmeticInstruction := [.add reg.frame reg.capacity (-15), .multiply reg.frame reg.frame reg.page]
  let seed := writeLiteralCode reg.outputPointer (-15) (outputRowStart m m)
  let baseline := initializeBaselineOutputCode m
  let cells : List ℤ := [-18, -19, -20]
  obtain ⟨hInit, hTail⟩ := (show CodeAt P s.pc (init ++ (archive ++ (frames.map NaturalArithmeticInstruction.compile ++
    (seed ++ baseline)))) from hCode).split
  obtain ⟨hArchiveCode, hTail'⟩ := hTail.split
  obtain ⟨hFrames, hTail''⟩ := hTail'.split
  obtain ⟨hSeed, hBaseline⟩ := hTail''.split
  have hinj {a b : ℕ} : driverSpillRegister literalBound a = driverSpillRegister literalBound b ↔ a = b :=
    (driverSpillRegister_injective literalBound).eq_iff
  have hDeep (i : ℕ) (j : ℤ) (hj : -31 ≤ j) : driverSpillRegister literalBound i ≠ j := by
    have h := driverSpillRegister_deep literalBound i
    omega
  have hLeft : reg.prefixLength ∉ cells := by
    simp [reg, defaultCompleteDriverRegisters, cells, hDeep _ (-18) (by decide), hDeep _ (-19) (by decide), hDeep _ (-20) (by decide)]
  have hRight : reg.page ∉ cells := by
    simp [reg, defaultCompleteDriverRegisters, cells, hDeep _ (-18) (by decide), hDeep _ (-19) (by decide), hDeep _ (-20) (by decide)]
  have hSafe (j : ℤ) (_ : j ∈ cells) : archiveCompleteInputSource reg j ∉ cells := by
    unfold archiveCompleteInputSource
    split_ifs
    · exact hLeft
    · decide
    · exact hRight
  let a : ExecutionPoint w := ⟨s.pc + 3, s.coin, fun j =>
    if j ∈ cells then s.memory (archiveCompleteInputSource reg j) else s.memory j⟩
  have hInitRun : RunsThrough P ω 3 s a :=
    throughDirectCopies P ω s (-28) (archiveCompleteInputSource reg) cells hZero (by decide) hSafe hInit
  have ha₀ : a.memory (-19) = BitVec.ofInt w 0 := by simp [a, cells, archiveCompleteInputSource, hZero]
  have ha₁ : a.memory (-20) = BitVec.ofInt w (page : ℤ) := by
    change s.memory reg.page = _
    exact hPage.trans (BitVec.ofInt_natCast w page).symm
  have ha₂ : a.memory (-18) = BitVec.ofInt w ((J.length + 2 : ℕ) : ℤ) := by
    change s.memory reg.prefixLength = _
    exact hLen.trans (BitVec.ofInt_natCast w (J.length + 2)).symm
  have hAKeep (j : ℤ) (hj : j ∉ cells) : a.memory j = s.memory j := by simp only [a, if_neg hj]
  have hAHigh (j : ℤ) (hj : 0 ≤ j) : a.memory j = s.memory j := hAKeep j (by
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false]; omega)
  obtain ⟨copy, hCopy, hCopyPos, hCopyNeg⟩ := throughCopyStoredArray hw P ω a (s.pc + 13) 0 page (J.length + 2)
    hArchiveCode (by omega) (by omega) (Or.inl (by omega)) ha₀ ha₁ ha₂
    ((hAKeep _ (by decide)).trans hOne) ((hAKeep _ (by decide)).trans hZero)
    (by rw [hAKeep _ (by decide)]; exact hJump)
  let b : ExecutionPoint w := ⟨s.pc + 13, s.coin, copy⟩
  have hBDeep (j : ℤ) (hj : j < -31) : b.memory j = s.memory j := by
    change copy j = _
    rw [hCopyNeg j (by omega) (Or.inl (by omega)), hAKeep j (by
      simp only [cells, List.mem_cons, List.not_mem_nil, or_false]; omega)]
  have hBScratch (j : ℤ) (hj : j < -14) (hCells : j ∉ cells) : b.memory j = s.memory j :=
    (hCopyNeg j (by omega) (Or.inl hj)).trans (hAKeep _ hCells)
  have hOne' : s.memory (-15) = BitVec.ofNat w 1 := by rw [← BitVec.ofInt_natCast w 1]; exact hOne
  let words := [(reg.capacity, capacity), (reg.page, page), ((-15 : ℤ), 1)]
  have hWords (p : ℤ × ℕ) (hp : p ∈ words) : b.memory p.1 = BitVec.ofNat w p.2 := by
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hBDeep _ (driverSpillRegister_deep _ _)).trans hCapacity
    · exact (hBDeep _ (driverSpillRegister_deep _ _)).trans hPage
    · exact (hBScratch _ (by decide) (by decide)).trans hOne'
  let frameModel := naturalMemoryUnderWords b.memory words
  let c : ExecutionPoint w := ⟨b.pc + 2, b.coin, fun j =>
    BitVec.ofNat w (frames.foldl NaturalArithmeticInstruction.interpret frameModel j)⟩
  have hFrameRun : RunsThrough P ω 2 b c :=
    throughNaturalArithmetic P ω b frames frameModel (naturalMemoryUnderWords_sound _ _ hWords) hFrames
  have hcFrame : c.memory reg.frame = BitVec.ofNat w ((capacity + 1) * page) := by
    simp [c, frames, frameModel, words, reg, naturalMemoryUnderWords, NaturalArithmeticInstruction.interpret,
      defaultCompleteDriverRegisters, hinj, hDeep _ (-15) (by decide), (hDeep 14 (-15) (by decide)).symm,
      (hDeep 18 (-15) (by decide)).symm]
  have hcKeep (j : ℤ) (hj : j ≠ reg.frame) : c.memory j = b.memory j := by
    simp only [c, frames, List.foldl_cons, List.foldl_nil, NaturalArithmeticInstruction.interpret, if_neg hj]
    exact (naturalMemoryUnderWords_sound _ _ hWords j).symm
  have hcOne : c.memory (-15) = BitVec.ofInt w 1 :=
    (hcKeep _ (hDeep 25 (-15) (by decide)).symm).trans ((hBScratch _ (by decide) (by decide)).trans hOne)
  obtain ⟨d, hSeedRun, hDPc, hDCoin, hPtr, hDKeep⟩ := throughWriteLiteral P ω c reg.outputPointer (-15)
    (outputRowStart m m) (hDeep 26 (-15) (by decide)) hcOne hSeed
  have hBaseline' : CodeAt P d.pc baseline := by
    rw [hDPc]
    exact hBaseline
  have hDScratch (j : ℤ) (hj : j < -14) (hCells : j ∉ cells) (hPtr : j ≠ reg.outputPointer) (hFrame : j ≠ reg.frame) :
      d.memory j = s.memory j := (hDKeep j hPtr).trans ((hcKeep j hFrame).trans (hBScratch j hj hCells))
  obtain ⟨t, hWrite, hTPc, hTCoin, hCount, hOut, hTKeep⟩ := throughInitializeBaselineOutput hw P ω d J hMach hSum
    ((hDScratch _ (by decide) (by decide) (hDeep 26 (-31) (by decide)).symm (hDeep 25 (-31) (by decide)).symm).trans hTotal)
    ((hDScratch _ (by decide) (by decide) (hDeep 26 (-28) (by decide)).symm (hDeep 25 (-28) (by decide)).symm).trans hZero)
    ((hDScratch _ (by decide) (by decide) (hDeep 26 (-15) (by decide)).symm (hDeep 25 (-15) (by decide)).symm).trans hOne)
    hBaseline'
  have hSeedLen : seed.length = outputRowStart m m + 1 := by
    simp only [seed, writeLiteralCode, repeatUnitShiftCode, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.zero_add, Int.natAbs_natCast, Nat.add_comm]
  have hTDeep (j : ℤ) (hj : j < -31) : t.memory j = d.memory j :=
    hTKeep j (by omega) (fun h => by have hpos := (baselineOutputAddressMembership.1 h).1; omega)
  have hPosKeep (j : ℤ) (hj : (page : ℤ) ≤ j) : t.memory j = b.memory j := by
    have hlo : (0 : ℤ) ≤ j := (Int.natCast_nonneg _).trans hj
    have hSpace' : (outputRowStart m m : ℤ) ≤ page := by exact_mod_cast hSpace
    have hOut : j ∉ baselineOutputAddresses m := fun h => by
      have he := (baselineOutputAddressMembership.1 h).2
      have hEq : 1 + 2 * m * m = outputRowStart m m := by simp only [outputRowStart]; ring
      rw [hEq] at he
      omega
    have hDest : j ≠ reg.outputPointer := by
      have h : reg.outputPointer < -31 := driverSpillRegister_deep literalBound 26
      omega
    have hFrame : j ≠ reg.frame := by
      have h : reg.frame < -31 := driverSpillRegister_deep literalBound 25
      omega
    rw [hTKeep _ (by omega) hOut, hDKeep _ hDest, hcKeep _ hFrame]
  refine ⟨3 + (7 * (J.length + 2) + 4) + 2 + seed.length + (m + 2 + 2 * m * m), ?_, t,
    ((((hInitRun.trans hCopy).trans hFrameRun).trans hSeedRun).trans hWrite),
    ?_, hTCoin.trans (hDCoin.trans rfl), ?_, ?_, hCount, hOut, ?_, ?_, ?_⟩
  · rw [hSeedLen]
    omega
  · change t.pc = s.pc + (init ++ (archive ++ (frames.map NaturalArithmeticInstruction.compile ++ (seed ++ baseline)))).length
    have hInitLen : init.length = 3 := rfl
    have hArchiveLen : archive.length = 10 := rfl
    have hFramesLen : (frames.map NaturalArithmeticInstruction.compile).length = 2 := rfl
    rw [hTPc, hDPc]
    change s.pc + 13 + 2 + seed.length + baseline.length = _
    simp only [List.length_append, hInitLen, hArchiveLen, hFramesLen]
    omega
  · change t.memory reg.frame = _
    rw [hTDeep reg.frame (driverSpillRegister_deep _ _), hDKeep _ (by simp [reg, defaultCompleteDriverRegisters, hinj])]
    exact hcFrame
  · change t.memory reg.outputPointer = _
    rw [hTDeep reg.outputPointer (driverSpillRegister_deep _ _), hPtr, BitVec.ofInt_natCast]
  · intro i hi
    have hj : 0 ≤ (page : ℤ) + i := by positivity
    rw [hPosKeep _ (by omega)]
    change copy ((page : ℤ) + i) = _
    rw [hCopyPos _ hj, if_pos (by omega : (page : ℤ) ≤ (page : ℤ) + i ∧
      (page : ℤ) + i < (page : ℤ) + (J.length + 2 : ℕ))]
    simp only [Nat.cast_zero, zero_add, add_sub_cancel_left]
    rw [hAHigh _ (by positivity), hInput _ (by positivity)]
  · intro j hj
    have hlo : 0 ≤ j := by omega
    rw [hPosKeep _ (by omega)]
    change copy j = 0
    rw [hCopyPos _ hlo, if_neg (by omega : ¬ ((page : ℤ) ≤ j ∧ j < (page : ℤ) + (J.length + 2 : ℕ))),
      hAHigh _ hlo, hInput _ hlo, loadWords, if_neg (not_lt_of_ge hlo)]
    rw [List.getD_eq_default _ _ (by omega)]
    rfl
  · intro j hj hf hp
    have hNonneg : j ∉ baselineOutputAddresses m := fun h => by
      have h' := (baselineOutputAddressMembership.1 h).1
      omega
    rw [hTKeep j (by omega) hNonneg, hDKeep j hp, hcKeep j hf]
    exact hBScratch j (by omega) (by simp only [cells, List.mem_cons, List.not_mem_nil, or_false]; omega)

private theorem throughCompleteFixedInitialization {w m ℓ : ℕ} (hw : 0 < w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (literalBound D C factor : ℕ)
    (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ) (hq : 0 < q)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hTotal : s.memory (-31) = BitVec.ofNat w J.sum) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hTwo : s.memory (-17) = BitVec.ofInt w 2) (hZero : s.memory (-28) = 0)
    (hFit : J.length + 2 + (2 * m + 2) ≤ 2 ^ (w - 1)) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let constants := completeInitializationConstants D C factor reg
    let capture := captureCompleteInputScalarsCode reg
    let read := readCompleteMetadataCode (completeDriverMetadataCells reg)
    let store := storeCompleteConstantsCode constants
    let radix := completeRadixCapacityCode reg
    let B := D * (ℓ + 1) + 1
    CodeAt P s.pc (capture ++ (read ++ (store ++ radix))) →
    ∃ t, RunsThrough P ω (4 + (1 + 2 * (2 * m + 2)) + store.length + (m + 5)) s t ∧
      t.pc = s.pc + capture.length + read.length + store.length + radix.length ∧ t.coin = s.coin ∧
      t.memory reg.accuracyExponent = BitVec.ofNat w ℓ ∧
      t.memory reg.jobs = BitVec.ofNat w J.length ∧ t.memory reg.total = BitVec.ofNat w J.sum ∧
      t.memory reg.prefixLength = BitVec.ofNat w (J.length + 2) ∧
      fractionRegisterValues t.memory reg.failure (q.num.natAbs, q.den) ∧
      (∀ i : Fin m, t.memory (reg.targets i).1 = BitVec.ofInt w (targets i).num ∧
        t.memory (reg.targets i).2 = BitVec.ofNat w (targets i).den) ∧
      (∀ p ∈ constants, t.memory p.1 = BitVec.ofNat w p.2) ∧
      t.memory reg.radix = BitVec.ofNat w B ∧ t.memory reg.capacity = BitVec.ofNat w (m * (m ^ m * B ^ m)) ∧
      (∀ j : ℤ, -31 ≤ j → j ≠ -18 → t.memory j = s.memory j) := by
  intro reg constants capture read store radix B hCode
  let spill := driverSpillRegister literalBound
  let dest := completeDriverMetadataCells reg
  let scalars := [reg.accuracyExponent, reg.jobs, reg.total, reg.prefixLength]
  have hDeep (i : ℕ) : spill i < -31 := driverSpillRegister_deep _ _
  have hInj {i j : ℕ} : driverSpillRegister literalBound i = driverSpillRegister literalBound j ↔ i = j :=
    (driverSpillRegister_injective _).eq_iff
  have hScalarDeep (j : ℤ) (hj : j ∈ scalars) : j < -31 := by
    change j ∈ ([spill 0, spill 1, spill 3, spill 2] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact hDeep _
  have hScalarDistinct : scalars.Nodup := by
    simp [scalars, reg, defaultCompleteDriverRegisters, hInj, List.nodup_cons]
  obtain ⟨hCapture, hTail⟩ := hCode.split
  obtain ⟨hRead, hTail'⟩ := hTail.split
  obtain ⟨hStore, hRadix⟩ := hTail'.split
  obtain ⟨x, hXrun, hXpc, hXcoin, hXℓ, hXn, hXT, hXprefix, hXkeep⟩ :=
    throughCaptureCompleteInputScalars P ω s reg J targets q hScalarDeep hScalarDistinct hInput hTotal hTwo hZero hCapture
  have hCapLen : capture.length = 4 := rfl
  have hXkeep' (j : ℤ) (hj : -31 ≤ j) : x.memory j = s.memory j :=
    hXkeep j (fun h => by have hh := hScalarDeep j h; omega)
  have hRead' : CodeAt P x.pc read := by rwa [hXpc, ← hCapLen]
  obtain ⟨y, hYrun, hYpc, hYcoin, hTargets, hQnum, hQden, hYkeep⟩ :=
    defaultCompleteMetadataRead hw P ω x literalBound J targets q
      (fun j hj => (hXkeep' j (by omega)).trans (hInput j hj)) hFit
      ((hXkeep' _ (by decide)).trans hOne) ((hXkeep' _ (by decide)).trans hTwo) hRead'
  obtain ⟨_, _, hMetaDeep⟩ := defaultCompleteMetadataShape m literalBound
  have hMetaOutside (j : ℤ) (hj : -31 ≤ j) : j ∉ dest := fun h => by have hh := (hMetaDeep j h).1; omega
  have hYLow (j : ℤ) (hj : -31 ≤ j) (hr : j ≠ -18) : y.memory j = s.memory j :=
    (hYkeep j hr (hMetaOutside j hj)).trans (hXkeep' j hj)
  have hYScalars (i : ℕ) (hi : i ≤ 3) : y.memory (spill i) = x.memory (spill i) := by
    apply hYkeep _ (by have h := hDeep i; omega)
    intro h
    obtain ⟨_, j, he, hJ⟩ := hMetaDeep (spill i) h
    have hx : i = j := hInj.1 he
    omega
  have hStore' : CodeAt P y.pc store := by rwa [hYpc, hXpc, ← hCapLen]
  have hConstIndices (j : ℤ) (hj : j ∈ constants.map Prod.fst) : ∃ idx, j = spill idx ∧ (6 ≤ idx ∧ idx ≤ 12 ∨ idx = 27) := by
    change j ∈ ([spill 6, spill 7, spill 8, spill 9, spill 10, spill 11, spill 12, spill 27] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, rfl, by decide⟩
    · exact ⟨7, rfl, by decide⟩
    · exact ⟨8, rfl, by decide⟩
    · exact ⟨9, rfl, by decide⟩
    · exact ⟨10, rfl, by decide⟩
    · exact ⟨11, rfl, by decide⟩
    · exact ⟨12, rfl, by decide⟩
    · exact ⟨27, rfl, by decide⟩
  have hConstDistinct : (constants.map Prod.fst).Nodup := by
    simp [constants, completeInitializationConstants, reg, defaultCompleteDriverRegisters, hInj, List.nodup_cons]
  have hConstDeep (j : ℤ) (hj : j ∈ constants.map Prod.fst) : j < -31 := by
    obtain ⟨idx, rfl, _⟩ := hConstIndices j hj
    exact hDeep _
  have hConstOutside (j : ℤ) (hj : -31 ≤ j) : j ∉ constants.map Prod.fst := fun h => by have hh := hConstDeep j h; omega
  obtain ⟨z, hZrun, hZpc, hZcoin, hConsts, hZkeep⟩ :=
    throughStoreCompleteConstants P ω y constants hConstDistinct
      (fun p hp h => hConstOutside (-15) (by decide) (h ▸ List.mem_map.2 ⟨p, hp, rfl⟩))
      ((hYLow _ (by decide) (by decide)).trans hOne) hStore'
  have hZLow (j : ℤ) (hj : -31 ≤ j) (hr : j ≠ -18) : z.memory j = s.memory j :=
    (hZkeep j (hConstOutside j hj)).trans (hYLow j hj hr)
  have hZOther (i : ℕ) (hi : i < 6 ∨ 64 ≤ i) : z.memory (spill i) = y.memory (spill i) := by
    apply hZkeep
    intro h
    obtain ⟨j, he, hj⟩ := hConstIndices _ h
    have hx : i = j := hInj.1 he
    omega
  have hZℓ : z.memory reg.accuracyExponent = BitVec.ofNat w ℓ :=
    (hZOther 0 (by omega)).trans ((hYScalars 0 (by decide)).trans hXℓ)
  have hRadix' : CodeAt P z.pc radix := by rwa [hZpc, hYpc, hXpc, ← hCapLen]
  obtain ⟨t, hTrun, hTpc, hTcoin, hB, hCapacity, hTkeep⟩ :=
    throughComputeRadixCapacity P ω z literalBound ℓ D hZℓ
      (hConsts (reg.radixFactor, D) (by simp [constants, completeInitializationConstants]))
      (hConsts (reg.capacityFactor, m * m ^ m) (by simp [constants, completeInitializationConstants]))
      ((hZLow _ (by decide) (by decide)).trans hOne) hRadix'
  have hTStorage (i : ℕ) (hi : i < 6 ∨ 64 ≤ i) : t.memory (spill i) = y.memory (spill i) := by
    refine (hTkeep _ ?_ ?_ ?_).trans (hZOther i hi)
    all_goals intro h; have h' := hInj.1 h; omega
  refine ⟨t, (((hXrun.trans hYrun).trans hZrun).trans hTrun), ?_,
    hTcoin.trans (hZcoin.trans (hYcoin.trans hXcoin)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB, hCapacity, ?_⟩
  · rw [hTpc, hZpc, hYpc, hXpc, hCapLen]
  · exact (hTStorage 0 (by omega)).trans ((hYScalars 0 (by decide)).trans hXℓ)
  · exact (hTStorage 1 (by omega)).trans ((hYScalars 1 (by decide)).trans hXn)
  · exact (hTStorage 3 (by omega)).trans ((hYScalars 3 (by decide)).trans hXT)
  · exact (hTStorage 2 (by omega)).trans ((hYScalars 2 (by decide)).trans hXprefix)
  · refine ⟨(hTStorage 4 (by omega)).trans ?_, (hTStorage 5 (by omega)).trans hQden⟩
    change y.memory reg.failure.1 = BitVec.ofNat w q.num.natAbs
    rw [hQnum]
    have hNum : 0 ≤ q.num := Rat.num_nonneg.2 hq.le
    exact (congrArg (BitVec.ofInt w) (Int.natAbs_of_nonneg hNum).symm).trans (BitVec.ofInt_natCast w q.num.natAbs)
  · intro i
    exact ⟨(hTStorage (64 + 2 * i.val) (by omega)).trans (hTargets i).1,
      (hTStorage (64 + 2 * i.val + 1) (by omega)).trans (hTargets i).2⟩
  · intro p hp
    obtain ⟨i, hi, hIndex⟩ := hConstIndices p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact (hTkeep _ (by rw [hi]; intro h; have he := hInj.1 h; omega)
      (by rw [hi]; intro h; have he := hInj.1 h; omega)
      (by rw [hi]; intro h; have he := hInj.1 h; omega)).trans (hConsts p hp)
  · intro j hj hnot
    have hNe (i : ℕ) : j ≠ spill i := by have he := hDeep i; omega
    exact (hTkeep j (hNe 20) (hNe 13) (hNe 14)).trans (hZLow j hj hnot)

private theorem throughCalculateNonemptyDriverParameters {m w : ℕ} (hw : 2 ≤ w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (literalBound ℓ n num den N p factor C c : ℕ)
    (hN : s.memory (defaultCompleteDriverRegisters m literalBound).capacity = BitVec.ofNat w N)
    (hQ : fractionRegisterValues s.memory (defaultCompleteDriverRegisters m literalBound).failure (num, den))
    (hAcc : s.memory (defaultCompleteDriverRegisters m literalBound).accuracyExponent = BitVec.ofNat w ℓ)
    (hJobs : s.memory (defaultCompleteDriverRegisters m literalBound).jobs = BitVec.ofNat w n)
    (hFactor : s.memory (defaultCompleteDriverRegisters m literalBound).widthFactor = BitVec.ofNat w factor)
    (hC : s.memory (defaultCompleteDriverRegisters m literalBound).timeFactor = BitVec.ofNat w C)
    (hOne : s.memory (-15) = BitVec.ofInt w 1) (hJump : (s.memory (-16)).toInt < 0)
    (hZero : s.memory (-28) = 0)
    (hBefore : ∀ j < p, num * 2 ^ j ≤ den * N) (hAfter : den * N < num * 2 ^ p)
    (hMax : num * 2 ^ p ≤ 2 * (den * N)) (hFitsBudget : 2 * (den * N) < 2 ^ (w - 1))
    (hFitsN : n + 2 < 2 ^ (w - 1))
    (hFitsV : (ℓ + p + 1) * factor ≤ 2 ^ (w - 1)) (hFitsℓ : ℓ ≤ 2 ^ (w - 1)) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let v := (ℓ + p + 1) * factor
    let budget := chooseDyadicCallBudgetCode s.pc reg.failure.1 reg.failure.2 reg.capacity (reg.budgetExponent, reg.budgetDenominator)
    let precisions := calculateDriverPrecisionsCode (s.pc + budget.length) reg
    let clocks := initializeDriverClocksCode c reg
    CodeAt P s.pc (budget ++ (precisions ++ clocks)) →
    ∃ t, RunsThrough P ω (6 * p + 8 + (14 + 4 * v + 4 * ℓ + 5 * Nat.log2 (n + 2)) +
      (10 + c + (m - 1))) s t ∧ t.pc = s.pc + budget.length + precisions.length + clocks.length ∧ t.coin = s.coin ∧
      t.memory reg.budgetExponent = BitVec.ofNat w p ∧ t.memory reg.budgetDenominator = BitVec.ofNat w (2 ^ p) ∧
      t.memory reg.guestWidth = BitVec.ofNat w v ∧ t.memory reg.page = BitVec.ofNat w (2 ^ v) ∧
      t.memory reg.accuracyDenominator = BitVec.ofNat w (2 ^ ℓ) ∧
      t.memory reg.error = BitVec.ofNat w (C * integerPolylog n ℓ p c) ∧
      t.memory reg.fuel = BitVec.ofNat w (partialIntegerClock n (m - 1) ℓ p C c) ∧
      (∀ j : ℤ, (0 ≤ j ∨ j = -31 ∨ j = -28 ∨ j = -16 ∨ j = -15) → t.memory j = s.memory j) ∧
      (∀ i : ℕ, i ≤ 14 ∨ 25 ≤ i → t.memory (driverSpillRegister literalBound i) = s.memory (driverSpillRegister literalBound i)) := by
  intro reg v budget precisions clocks hCode
  let spill := driverSpillRegister literalBound
  have hDeep (i : ℕ) : spill i < -31 := driverSpillRegister_deep _ _
  have hInj {i j : ℕ} : spill i = spill j ↔ i = j := (driverSpillRegister_injective _).eq_iff
  obtain ⟨hBudget, hTail⟩ := hCode.split
  obtain ⟨hPrecisions, hClocks⟩ := hTail.split
  have hBudgetDeep (j : ℤ) (hj : j ∈ [reg.failure.1, reg.failure.2, reg.capacity, reg.budgetExponent, reg.budgetDenominator]) :
      j < -31 := by
    change j ∈ ([spill 4, spill 5, spill 14, spill 15, spill 16] : List ℤ) at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hDeep _
  obtain ⟨x, hXrun, hXpc, hXcoin, hP, hDen, hXkeep⟩ :=
    throughChooseDyadicCallBudget (by omega) P ω s reg.failure.1 reg.failure.2 reg.capacity (reg.budgetExponent, reg.budgetDenominator)
      num den N p hBudgetDeep (by change spill 15 ≠ spill 16; simp [hInj]) hFitsBudget hBefore hAfter hMax
      hQ.1 hQ.2 hN hZero hOne hJump hBudget
  have hBLen : budget.length = 13 := rfl
  have hXfixed (i : ℕ) (hi : i ≤ 14 ∨ 25 ≤ i) : x.memory (spill i) = s.memory (spill i) := by
    apply hXkeep _ (Or.inl (by have h := hDeep i; omega))
    · change spill i ≠ spill 15; simp only [ne_eq, hInj]; omega
    · change spill i ≠ spill 16; simp only [ne_eq, hInj]; omega
  have hXlow (j : ℤ) (hj : 0 ≤ j ∨ j = -31 ∨ j = -28 ∨ j = -16 ∨ j = -15) : x.memory j = s.memory j := by
    have h₀ : spill 15 < -31 := hDeep _
    have h₁ : spill 16 < -31 := hDeep _
    exact hXkeep j (by omega) (by change j ≠ spill 15; omega) (by change j ≠ spill 16; omega)
  have hPrecisions' : CodeAt P x.pc (calculateDriverPrecisionsCode x.pc reg) := by
    rw [hXpc, ← hBLen]
    exact hPrecisions
  obtain ⟨y, hYrun, hYpc, hYcoin, hWidth, hPage, hEps, hLog, hYkeep⟩ :=
    throughCalculateDriverPrecisions hw P ω x literalBound ℓ p n factor
      ((hXfixed 0 (by omega)).trans hAcc) hP ((hXfixed 11 (by omega)).trans hFactor) ((hXfixed 1 (by omega)).trans hJobs)
      hFitsV hFitsℓ hFitsN.le ((hXlow _ (by simp)).trans hOne)
      (by rw [hXlow (-16) (by simp)]; exact hJump) hPrecisions'
  have hPrecLen : precisions.length = 23 := rfl
  have hYkeepIndex (i : ℕ) (h₀ : i ≠ 17) (h₁ : i ≠ 18) (h₂ : i ≠ 19) :
      y.memory (spill i) = x.memory (spill i) := by
    have hd := hDeep i
    apply hYkeep
    · change spill i ≠ spill 17; simp only [ne_eq, hInj]; exact h₀
    · change spill i ≠ spill 18; simp only [ne_eq, hInj]; exact h₁
    · change spill i ≠ spill 19; simp only [ne_eq, hInj]; exact h₂
    all_goals omega
  have hYlow (j : ℤ) (hj : 0 ≤ j ∨ j = -31 ∨ j = -28 ∨ j = -16 ∨ j = -15) : y.memory j = s.memory j := by
    have h₀ : spill 17 < -31 := hDeep _
    have h₁ : spill 18 < -31 := hDeep _
    have h₂ : spill 19 < -31 := hDeep _
    refine (hYkeep j (by change j ≠ spill 17; omega) (by change j ≠ spill 18; omega)
      (by change j ≠ spill 19; omega) (by omega) (by omega) (by omega) (by omega)).trans (hXlow j hj)
  have hClocks' : CodeAt P y.pc clocks := by
    rw [hYpc, hXpc, ← hBLen, ← hPrecLen]
    exact hClocks
  obtain ⟨t, hTrun, hTpc, hTcoin, hError, hFuel, hTkeep⟩ :=
    throughInitializeDriverClocks P ω y literalBound ℓ p n C c
      ((hYkeepIndex 0 (by decide) (by decide) (by decide)).trans ((hXfixed 0 (by omega)).trans hAcc))
      ((hYkeepIndex 15 (by decide) (by decide) (by decide)).trans hP)
      ((hYkeepIndex 1 (by decide) (by decide) (by decide)).trans ((hXfixed 1 (by omega)).trans hJobs))
      hEps
      ((hYkeepIndex 12 (by decide) (by decide) (by decide)).trans ((hXfixed 12 (by omega)).trans hC))
      hLog ((hYlow _ (by simp)).trans hOne) hClocks'
  have hTstage (i : ℕ) (hi : i ≤ 19 ∨ 25 ≤ i) : t.memory (spill i) = y.memory (spill i) := by
    apply hTkeep
    · change spill i ≠ spill 20; simp only [ne_eq, hInj]; omega
    · change spill i ≠ spill 21; simp only [ne_eq, hInj]; omega
    · change spill i ≠ spill 22; simp only [ne_eq, hInj]; omega
    · change spill i ≠ spill 23; simp only [ne_eq, hInj]; omega
    · change spill i ≠ spill 24; simp only [ne_eq, hInj]; omega
  refine ⟨t, (hXrun.trans hYrun).trans hTrun, ?_, hTcoin.trans (hYcoin.trans hXcoin),
    (hTstage 15 (by omega)).trans ((hYkeepIndex 15 (by decide) (by decide) (by decide)).trans hP),
    (hTstage 16 (by omega)).trans ((hYkeepIndex 16 (by decide) (by decide) (by decide)).trans hDen),
    (hTstage 17 (by omega)).trans hWidth, (hTstage 18 (by omega)).trans hPage, (hTstage 19 (by omega)).trans hEps,
    hError, hFuel, ?_, ?_⟩
  · rw [hTpc, hYpc, hXpc, hBLen, hPrecLen]
  · intro j hj
    have hNe (i : ℕ) : j ≠ spill i := by have h := hDeep i; omega
    exact (hTkeep j (hNe 20) (hNe 21) (hNe 22) (hNe 23) (hNe 24)).trans (hYlow j hj)
  · intro i hi
    exact (hTstage i (by omega)).trans ((hYkeepIndex i (by omega) (by omega) (by omega)).trans (hXfixed i hi))

private structure CompleteStartupBounds (m w ℓ p v N n total num den : ℕ) (inputLength : ℕ) : Prop where
  metadata : n + 2 + (2 * m + 2) ≤ 2 ^ (w - 1)
  dyadicBefore : ∀ j < p, num * 2 ^ j ≤ den * N
  dyadicAfter : den * N < num * 2 ^ p
  dyadicMax : num * 2 ^ p ≤ 2 * (den * N)
  dyadicFit : 2 * (den * N) < 2 ^ (w - 1)
  widthWord : v ≤ 2 ^ (w - 1)
  accuracyWord : ℓ ≤ 2 ^ (w - 1)
  archiveSize : n + 2 ≤ 2 ^ v
  archiveAddress : 2 ^ v + n + 2 ≤ 2 ^ (w - 1)
  rowSize : outputRowStart m m ≤ 2 ^ v
  initialInputSize : inputLength ≤ 2 * 2 ^ v
  machineWord : m < 2 ^ w
  totalWord : total < 2 ^ w

private def completeStartupOverhead {m : ℕ} (D C c factor ℓ p n literalBound : ℕ) : ℕ :=
  4 + (1 + 2 * (2 * m + 2)) + (storeCompleteConstantsCode
    (completeInitializationConstants D C factor (defaultCompleteDriverRegisters m literalBound))).length + (m + 5) +
  (6 * p + 8 + (14 + 4 * ((ℓ + p + 1) * factor) + 4 * ℓ + 5 * Nat.log2 (n + 2)) + (10 + c + (m - 1))) +
  (7 * (n + 2) + outputRowStart m m + m + 12 + 2 * m * m)

private theorem throughInitializeCompleteNonempty {m w ℓ : ℕ} (hm : 0 < m) (hw : 2 ≤ w)
    (P : List Instr) (ω : Coins) (s : ExecutionPoint w) (literalBound D C c factor p : ℕ)
    (J : List ℕ) (targets : Fin m → ℚ) (q : ℚ) (hq : 0 < q) (htarget : ∀ i, 0 ≤ targets i)
    (hInput : ∀ j : ℤ, 0 ≤ j → s.memory j = loadWords w (completeInput ℓ J targets q) j)
    (hTotal : s.memory (-31) = BitVec.ofNat w J.sum) (hOne : s.memory (-15) = BitVec.ofInt w 1)
    (hTwo : s.memory (-17) = BitVec.ofInt w 2) (hZero : s.memory (-28) = 0) (hJump : (s.memory (-16)).toInt < 0) :
    let reg := defaultCompleteDriverRegisters m literalBound
    let B := D * (ℓ + 1) + 1
    let N := m * (m ^ m * B ^ m)
    let v := (ℓ + p + 1) * factor
    let R := 2 * m - 2
    let A := C * integerPolylog J.length ℓ p c
    let fuel := partialIntegerClock J.length (m - 1) ℓ p C c
    let body := initializeCompleteNonemptyCode s.pc D C c factor reg
    let targetWords (i : Fin m) : RationalWords := ((targets i).num.natAbs, (targets i).den)
    CompleteStartupBounds m w ℓ p v N J.length J.sum q.num.natAbs q.den (completeInput ℓ J targets q).length →
    CodeAt P s.pc body →
    ∃ used ≤ completeStartupOverhead (m := m) D C c factor ℓ p J.length literalBound, ∃ t,
      RunsThrough P ω used s t ∧ t.pc = s.pc + body.length ∧ t.coin = s.coin ∧
      CompleteDriverPinnedWords literalBound ℓ B R p v A fuel J targetWords t.memory ∧
      ∃ baselineRows : List (Fin m → ℝ), baselineRows.length = m ∧
        {x | x ∈ baselineRows} = Set.range (singleMachineProfile J : Fin m → _) ∧
        CompleteDriverMemory literalBound t.memory (2 ^ v) ((N + 1) * 2 ^ v)
          (driverJobWords ℓ J) baselineRows t.memory := by
  intro reg B N v R A fuel body targetWords hFit hCode
  let constants := completeInitializationConstants D C factor reg
  let capture := captureCompleteInputScalarsCode reg
  let read := readCompleteMetadataCode (completeDriverMetadataCells reg)
  let store := storeCompleteConstantsCode constants
  let radix := completeRadixCapacityCode reg
  let fixed := capture ++ (read ++ (store ++ radix))
  let budgetEntry := s.pc + capture.length + read.length + store.length + radix.length
  let budget := chooseDyadicCallBudgetCode budgetEntry reg.failure.1 reg.failure.2 reg.capacity (reg.budgetExponent, reg.budgetDenominator)
  let precisions := calculateDriverPrecisionsCode (budgetEntry + budget.length) reg
  let clocks := initializeDriverClocksCode c reg
  let numeric := budget ++ (precisions ++ clocks)
  let frameEntry := budgetEntry + budget.length + precisions.length + clocks.length
  let frames := initializeFramesAndBaselineCode frameEntry reg
  have hBlocks : body = fixed ++ (numeric ++ frames) := by
    simp only [body, initializeCompleteNonemptyCode, fixed, numeric, capture, read, store, radix,
      budget, budgetEntry, precisions, frames, frameEntry, clocks, constants, List.append_assoc]
  rw [hBlocks] at hCode
  obtain ⟨hFixed, hTail⟩ := hCode.split
  obtain ⟨hVariable, hFrames⟩ := hTail.split
  obtain ⟨x, hXrun, hXpc, hXcoin, hℓ, hNJobs, hT, hLen, hQ, hTargets, hConst, hB, hN, hXkeep⟩ :=
    throughCompleteFixedInitialization (by omega) P ω s literalBound D C factor J targets q hq
      hInput hTotal hOne hTwo hZero hFit.metadata hFixed
  have hFixedEnd : s.pc + fixed.length = budgetEntry := by
    simp only [fixed, budgetEntry, List.length_append]; omega
  have hXpc' : x.pc = budgetEntry := hXpc
  have hVar : CodeAt P x.pc (chooseDyadicCallBudgetCode x.pc reg.failure.1 reg.failure.2 reg.capacity
        (reg.budgetExponent, reg.budgetDenominator) ++
      (calculateDriverPrecisionsCode (x.pc +
          (chooseDyadicCallBudgetCode x.pc reg.failure.1 reg.failure.2 reg.capacity (reg.budgetExponent, reg.budgetDenominator)).length)
        reg ++ clocks)) := by
    rw [hXpc']
    change CodeAt P budgetEntry numeric
    rw [← hFixedEnd]
    exact hVariable
  obtain ⟨y, hYrun, hYpc, hYcoin, hP, hBudget, hWidth, hPage, hEps, hError, hFuel, hYLow, hYKeep⟩ :=
    throughCalculateNonemptyDriverParameters hw P ω x literalBound ℓ J.length q.num.natAbs q.den N p factor C c
      hN hQ hℓ hNJobs (hConst (reg.widthFactor, factor) (by simp [constants, completeInitializationConstants, reg]))
      (hConst (reg.timeFactor, C) (by simp [constants, completeInitializationConstants, reg]))
      ((hXkeep _ (by decide) (by decide)).trans hOne) (by rw [hXkeep (-16) (by decide) (by decide)]; exact hJump)
      ((hXkeep _ (by decide) (by decide)).trans hZero) hFit.dyadicBefore hFit.dyadicAfter hFit.dyadicMax hFit.dyadicFit
      (by have h := hFit.metadata; omega) hFit.widthWord hFit.accuracyWord hVar
  have hYpc' : y.pc = frameEntry := by
    rw [hYpc, hXpc']
  have hYInput (j : ℤ) (hj : 0 ≤ j) : y.memory j = loadWords w (completeInput ℓ J targets q) j :=
    (hYLow j (Or.inl hj)).trans ((hXkeep j (by omega) (by omega)).trans (hInput j hj))
  have hYTotal : y.memory (-31) = BitVec.ofNat w J.sum :=
    (hYLow _ (by simp)).trans ((hXkeep _ (by decide) (by decide)).trans hTotal)
  have hYOne : y.memory (-15) = BitVec.ofInt w 1 :=
    (hYLow _ (by simp)).trans ((hXkeep _ (by decide) (by decide)).trans hOne)
  have hYZero : y.memory (-28) = 0 :=
    (hYLow _ (by simp)).trans ((hXkeep _ (by decide) (by decide)).trans hZero)
  have hYJump : (y.memory (-16)).toInt < 0 := by
    rw [hYLow (-16) (by simp), hXkeep (-16) (by decide) (by decide)]
    exact hJump
  have hFrameLen : s.pc + fixed.length + numeric.length = frameEntry := by
    rw [hFixedEnd]
    simp only [numeric, frameEntry, List.length_append]
    omega
  have hFrameCode : CodeAt P y.pc (initializeFramesAndBaselineCode y.pc reg) := by
    rw [hYpc']
    change CodeAt P frameEntry frames
    rw [← hFrameLen]
    exact hFrames
  obtain ⟨frameSteps, hFrameSteps, t, hFrameRun, hTPc, hTCoin, hFrame, hPtr, hOutCount, hOutSet, hArchive, hUnused, hKeep⟩ :=
    throughInitializeFramesAndBaseline (by omega) P ω y literalBound (2 ^ v) N J targets q hYInput hFit.archiveSize
      (by have h := hFit.archiveAddress; omega) hFit.rowSize hFit.initialInputSize hFit.machineWord hFit.totalWord
      ((hYKeep 2 (by omega)).trans hLen) hPage ((hYKeep 14 (by omega)).trans hN)
      hYTotal hYZero hYOne hYJump hFrameCode
  let baselineRows := List.ofFn fun i : Fin m => outRatVec m t.memory i.val
  have hBaseLen : baselineRows.length = m := List.length_ofFn
  have hBaseRows : {x | x ∈ baselineRows} = Set.range (singleMachineProfile J : Fin m → _) := by
    rw [← hOutSet]
    ext x
    constructor
    · intro hx
      obtain ⟨i : Fin m, hi⟩ := List.mem_ofFn.1 hx
      exact ⟨i.val, by rw [hOutCount]; exact i.isLt, hi.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact List.mem_ofFn.2 ⟨⟨i, by rw [hOutCount] at hi; exact hi⟩, rfl⟩
  let spill := driverSpillRegister literalBound
  have hTKeep (i : ℕ) (hFrame : i ≠ 25) (hCursor : i ≠ 26) : t.memory (spill i) = y.memory (spill i) :=
    hKeep _ (Or.inl (driverSpillRegister_deep _ _)) (fun h => hFrame (driverSpillRegister_injective _ h))
      (fun h => hCursor (driverSpillRegister_injective _ h))
  have hStable (i : ℕ) (hi : i ≤ 14 ∨ 27 ≤ i) : t.memory (spill i) = x.memory (spill i) :=
    (hTKeep i (by omega) (by omega)).trans (hYKeep i (by omega))
  have hLow (j : ℤ) (hj : j = -15 ∨ j = -16 ∨ j = -28) : t.memory j = y.memory j := by
    have hNe (i : ℕ) : j ≠ spill i := by have h := driverSpillRegister_deep literalBound i; change j ≠ driverSpillRegister literalBound i; omega
    exact hKeep j (by omega) (hNe 25) (hNe 26)
  have hPin : CompleteDriverPinnedWords literalBound ℓ B R p v A fuel J targetWords t.memory := by
    constructor
    · intro i
      have hNonneg := Rat.num_nonneg.2 (htarget i)
      refine ⟨(hStable (64 + 2 * i.val) (by omega)).trans ?_,
        (hStable (64 + 2 * i.val + 1) (by omega)).trans (hTargets i).2⟩
      change x.memory (reg.targets i).1 = BitVec.ofNat w (targetWords i).1
      rw [(hTargets i).1, ← Int.natAbs_of_nonneg hNonneg, BitVec.ofInt_natCast]
    · exact ⟨(hStable 3 (by omega)).trans hT,
        (hStable 6 (by omega)).trans (hConst (reg.one, 1) (by simp [constants, completeInitializationConstants, reg]))⟩
    · rw [driverJobWords_length]
      exact (hStable 2 (by omega)).trans hLen
    · exact (hTKeep 19 (by decide) (by decide)).trans hEps
    · exact (hStable 13 (by omega)).trans hB
    · have hR : 2 * m - 1 = 1 + R := by dsimp [R]; omega
      exact (hStable 7 (by omega)).trans ((hConst (reg.ratio.1, 2 * m - 1)
        (by simp [constants, completeInitializationConstants, reg])).trans (congrArg (BitVec.ofNat w) hR))
    · exact (hStable 8 (by omega)).trans (hConst (reg.ratio.2, 2 * m - 2) (by simp [constants, completeInitializationConstants, reg]))
    · exact (hTKeep 16 (by decide) (by decide)).trans hBudget
    · exact (hTKeep 18 (by decide) (by decide)).trans hPage
    · exact (hTKeep 23 (by decide) (by decide)).trans hError
    · exact (hTKeep 24 (by decide) (by decide)).trans hFuel
    · exact (hStable 27 (by omega)).trans (hConst (reg.stride, 2 * m) (by simp [constants, completeInitializationConstants, reg]))
  refine ⟨_, ?_, t, ((hXrun.trans hYrun).trans hFrameRun), ?_,
    hTCoin.trans (hYcoin.trans hXcoin), hPin, baselineRows, hBaseLen, hBaseRows, ?_⟩
  · unfold completeStartupOverhead
    exact Nat.add_le_add_left hFrameSteps _
  · rw [hTPc, hYpc', hBlocks]
    change frameEntry + frames.length = s.pc + (fixed ++ (numeric ++ frames)).length
    rw [← hFrameLen]
    simp only [List.length_append]
    omega
  · refine ⟨⟨?_, fun j hj _ => hUnused j hj, ?_⟩, hFrame, ?_, fun _ _ _ _ => rfl,
      (hLow (-15) (by simp)).trans hYOne, ?_, (hLow (-28) (by simp)).trans hYZero⟩
    · intro i hi
      have hi' : i < J.length + 2 := by simpa only [driverJobWords_length] using hi
      rw [hArchive i hi', loadWords, if_neg (not_lt_of_ge (Int.natCast_nonneg i)), Int.toNat_natCast,
        completeInput_jobWords, List.getD_append _ _ _ _ hi]
    · intro i hi
      simp only [baselineRows, List.getElem_ofFn]
    · rw [hBaseLen]
      exact hPtr.trans (BitVec.ofInt_natCast _ _).symm
    · rw [hLow (-16) (by simp)]
      exact hYJump

private def completeEmbeddingWork {m : ℕ} (B literalBound : ℕ) (acceptBound : ActiveEmbedding m → ℕ)
    (e : ActiveEmbedding m) : ℕ :=
  let d := e.1.val.val
  let reg := defaultGeometricBoxDriverRegisters literalBound e
  ((5 * B + 9) * (d + 1) + 5 + (verifyGeometricBoxCode 0 reg.checks).length + (acceptBound e + 2) + 1) *
    B ^ (d + 1) + 1

private theorem runCompleteNonemptyReplay {m w ℓ a : ℕ} (hm : 1 < m) (hw : 2 ≤ w)
    (literalBound D C c factor p rowBound exponent : ℕ) (guest : ActiveEmbedding m → List Instr)
    (acceptBound : ActiveEmbedding m → ℕ) (J : List ℕ) (hNonempty : J ≠ [])
    (targets : Fin m → ℚ) (q : ℚ) (hq : 0 < q) (hTarget : ∀ j, 0 ≤ targets j ∧ targets j ≤ a * 4 ^ ℓ)
    (ω : Coins) :
    let B := D * (ℓ + 1) + 1
    let N := m * (m ^ m * B ^ m)
    let R := 2 * m - 2
    let v := (ℓ + p + 1) * factor
    let A := C * integerPolylog J.length ℓ p c
    let fuel := partialIntegerClock J.length (m - 1) ℓ p C c
    let reg := defaultCompleteDriverRegisters m literalBound
    let P := completeProfileDriverCode D C c factor reg guest (defaultGeometricBoxDriverRegisters literalBound)
    let words (t : Fin m) : RationalWords := ((targets t).num.natAbs, (targets t).den)
    let steps := 9 + 6 * J.length + completeStartupOverhead (m := m) D C c factor ℓ p J.length literalBound +
      ((activeEmbeddings m).map fun e => e.1.val.val + 3 + completeEmbeddingWork B literalBound acceptBound e).sum + 3
    ∀ (hB : 1 < B) (hR : 0 < R), 1 < consecutiveRatio R hR →
    0 < v → v < w → fuel ≤ 2 ^ (w - 1) →
    CompleteStartupBounds m w ℓ p v N J.length J.sum q.num.natAbs q.den (completeInput ℓ J targets q).length →
    (N + 2) * 2 ^ v ≤ 2 ^ (w - 1) →
    outputRowStart m (m + N * rowBound) ≤ 2 ^ v →
    (∀ e : ActiveEmbedding m, exponent + v * e.1.val.val ≤ w - 1) →
    (∀ e, Nat.log2 (maxWord ((guest e).flatMap instructionAddresses)) + 2 ≤ v) →
    (∀ e a, a ∈ (guest e).flatMap instructionAddresses → a.natAbs ≤ literalBound) →
    (∀ j, rationalWordsValue (words j) = (targets j : ℝ)) →
    ∀ emit : RawGeometricBoxChoice m B → ℕ → List (Fin m → ℝ),
    let good := geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets
    (∀ (e : ActiveEmbedding m) (i : Fin (B ^ (e.1.val.val + 1))), let digit := digitsOfOrdinal (by omega : 0 < B) i
      (∀ j, validFractionComparison w (2 ^ ℓ) (words (e.2 j), geometricKappaWords R (digit j).val)) ∧
      validFractionComparison w (2 ^ ℓ) ((J.sum, 1),
        (List.ofFn (fun j => geometricKappaWords R (digit j).val)).foldl addRationalPair (0, 1))) →
    (∀ (e : ActiveEmbedding m) (i : Fin (B ^ (e.1.val.val + 1))) (rank : ℕ),
      let d := e.1.val.val
      let box := rawGeometricBoxOfOrdinal (by omega : 0 < B) e i
      good box →
      let digit := digitsOfOrdinal (by omega : 0 < B) i
      let suffix := ratVecWords (fun j : Fin d => consecutiveRatio R hR ^ (digit j.castSucc).val) ++ ratWords (dyadicBudgetRational p)
      let input := driverJobWords ℓ J ++ suffix
      let shift := profileShiftPair J.sum A
        ((List.ofFn (fun j : Fin d => geometricKappaWords R (digit j.castSucc).val)).foldl addRationalPair (0, 1))
      ∃ final : ℤ → BitVec v,
        exec (guest e) (fun k => ω (k + rank * fuel)) fuel 0 0 (loadWords v input) = some final ∧
        input.length ≤ 2 ^ (v - 1) ∧ (∀ j ∈ input, 0 ≤ j ∧ j < (2 : ℤ) ^ v) ∧
        outCount final ≤ rowBound ∧ 2 * (outCount final * d) + 2 ≤ 2 ^ (v - 1) ∧
        shift.1 < 2 ^ exponent ∧ shift.2 < 2 ^ exponent ∧ 0 < shift.2 ∧
        emit box rank = recordedGuestRows e.2 shift final ∧
        15 + 10 * d + (7 * (driverJobWords ℓ J).length + 4 + 2 * suffix.length +
          (prepareGuestFrameCode ((guest e).flatMap instructionAddresses)).length +
          20 * fuel + 3 + ((5 + 24 * d + 4 * m) * outCount final + 4)) + 3 ≤ acceptBound e) →
    ∃ used ≤ steps, ∃ memory,
    ∃ basis : List (Fin m → ℝ), {x | x ∈ basis} = Set.range (singleMachineProfile J : Fin m → _) ∧
      exec P ω used 0 0 (loadWords w (completeInput ℓ J targets q)) = some memory ∧
      outCount memory ≤ m + N * rowBound ∧
      outRatSet m memory = {x | x ∈ ((geometricOrdinalTraversal (by omega : 0 < B)).foldl
        (replayGeometricBox good emit) ⟨0, basis⟩).rows} := by
  classical
  intro B N R v A fuel reg P words steps hB hR hRatio hv hvw hFuel hStartup hFrames hRows hArith hGuestWidth hLiteral
    hWordValue emit good hCompare hCall
  let regs := defaultGeometricBoxDriverRegisters (m := m) literalBound
  let init := initializeCompleteNonemptyCode 14 D C c factor reg
  let loops := runGeometricEmbeddingCodes guest regs (14 + init.length) (activeEmbeddings m)
  let finish := finishProfileOutputCode reg.outputPointer reg.stride
  let empty := 14 + init.length + loops.length + finish.length
  let before := completeTallyPrefix ++ [Instr.sub (-24) 1 (-15), Instr.bltz (-24) empty] ++ init
  let after := finish ++ initializeBaselineOutputCode m ++ [Instr.halt]
  let boundary := 14 + init.length
  have hBefore : before.length = boundary := by
    have hLen : completeTallyPrefix.length = 12 := rfl
    simp only [before, boundary, List.length_append, List.length_cons, List.length_nil, hLen]
  have hP : P = before ++ runGeometricEmbeddingCodes guest regs before.length (activeEmbeddings m) ++ after := by
    rw [hBefore]
    have hEntry : completeTallyPrefix.length + 2 = 14 := rfl
    simp only [P, completeProfileDriverCode, hEntry, before, boundary, init, empty, finish, loops, after, regs, List.append_assoc]
  have hAllN : N ≤ 2 ^ (w - 1) := by
    have ha : 0 < (2 : ℕ) ^ v := by positivity
    exact (Nat.le_add_right N 2).trans ((Nat.le_mul_of_pos_right _ ha).trans hFrames)
  have hBcap : B ≤ N := by
    have hPow : B ≤ B ^ m := by
      conv_lhs => rw [← pow_one B]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hConst : 0 < m * m ^ m := by positivity
    exact hPow.trans (by dsimp [N]; rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hConst)
  have hBpos : 0 < B := by omega
  have hFit : (J.length : ℤ) + 2 < 2 ^ (w - 1) := by
    exact_mod_cast (show J.length + 2 < 2 ^ (w - 1) by have h := hStartup.metadata; omega)
  obtain ⟨initial, hPrefix, hTotal, hOne, hTwo, hZero, hJump, hInput, hInitCode⟩ :=
    throughCompleteDriverNonemptyPrefix (ℓ := ℓ) (by omega) J hNonempty targets q hFit D C c factor reg guest regs ω
  let s : ExecutionPoint w := ⟨14, 0, initial⟩
  obtain ⟨used₀, hUsed₀, startup, hStartupRun, hStartupPC, hStartupCoin, hPinned, basis, hBasisLen, hBasis, hBasisMemory⟩ :=
    throughInitializeCompleteNonempty (by omega) hw P ω s literalBound D C c factor p J targets q hq
      (fun i => (hTarget i).1) hInput hTotal hOne hTwo hZero hJump hStartup hInitCode
  let Rep := CompleteReplayInvariant (m := m) literalBound N (2 ^ v) fuel rowBound startup.memory (driverJobWords ℓ J)
  let tables := activeEmbeddings m
  let executed := tables.flatMap (embeddingOrdinalBoxes hBpos)
  have hTraversal : geometricOrdinalTraversal (m := m) hBpos = executed := rfl
  have hBoundTables : executed.length ≤ N := by
    rw [← hTraversal]
    exact geometricOrdinalTraversal_length (by omega) hB
  have hInitial : Rep executed.length ⟨0, basis⟩ startup.coin startup.memory := by
    exact ⟨by simpa only [Nat.zero_add] using hBoundTables, by simp [hBasisLen],
      by change startup.coin = 0 * fuel; simpa only [Nat.zero_mul] using hStartupCoin, hBasisMemory⟩
  have hRead (r : ℕ) (state : GeometricReplay m) (coin : ℕ) (memory : ℤ → BitVec w)
      (hState : Rep r state coin memory) :
      memory reg.radix = BitVec.ofNat w B ∧ memory (-15) = BitVec.ofInt w 1 :=
    ⟨(hState.state.fixedWords 13 (by omega) (by decide) (by decide)).trans hPinned.radix, hState.state.one⟩
  have hEmbedded (front rear : List Instr) (exit : ℕ) (e : ActiveEmbedding m) (remaining : ℕ) (trace : GeometricReplay m)
      (coin : ℕ) (memory : ℤ → BitVec w) :
      let er := regs e
      let Q := front ++ geometricBoxLoopCode front.length exit (guest e) e.2 er ++ rear
      memory er.remainingBoxes = BitVec.ofInt w ((B ^ (e.1.val.val + 1) : ℕ) - (1 : ℤ)) →
      Rep ((embeddingOrdinalBoxes hBpos e).length + remaining) trace coin memory →
      ∃ used ≤ completeEmbeddingWork B literalBound acceptBound e, ∃ newCoin newMemory,
        RunsThrough Q ω used ⟨front.length, coin, memory⟩ ⟨exit, newCoin, newMemory⟩ ∧
        Rep remaining ((embeddingOrdinalBoxes hBpos e).foldl (replayGeometricBox good emit) trace) newCoin newMemory := by
    intro er Q hCounter hRep
    have hFit : B ^ (e.1.val.val + 1) ≤ 2 ^ (w - 1) := by
      have hLe : B ^ (e.1.val.val + 1) ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by have h := e.1.val.isLt; omega)
      have hConst : 0 < m * m ^ m := by positivity
      exact (hLe.trans (by dsimp [N]; rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hConst)).trans hAllN
    have hLen : (embeddingOrdinalBoxes hBpos e).length = B ^ (e.1.val.val + 1) := by
      simp only [embeddingOrdinalBoxes, List.length_map, List.length_reverse, List.length_finRange]
    rw [hLen] at hRep
    exact throughDefaultGeometricEmbedding hv hvw front rear (guest e) exit literalBound e ω hBpos hR hRatio
      (hBcap.trans hAllN) hFit J targets (fun j => (hTarget j).2) words hWordValue N p A fuel rowBound exponent
      (acceptBound e) remaining startup.memory hPinned hFrames (by rw [driverJobWords_length]; exact hStartup.archiveSize)
      hRows (hLiteral e) (hGuestWidth e) hFuel (hArith e) emit (hCompare e) (hCall e) trace coin memory hCounter hRep
  obtain ⟨used₁, hUsed₁, endCoin, endMemory, hLoopRun, hEnd⟩ := throughReplayedEmbeddings hBpos ω literalBound guest
    (completeEmbeddingWork B literalBound acceptBound) (replayGeometricBox good emit) Rep hRead
    (fun e _ _ _ _ _ h hk => h.initializeCounter e hk) hEmbedded before after tables ⟨0, basis⟩ startup.coin startup.memory hInitial
  have hS : (⟨before.length, startup.coin, startup.memory⟩ : ExecutionPoint w) = startup := by
    rw [hBefore, ← show startup.pc = boundary from hStartupPC]
  let endpoint := before.length + (runGeometricEmbeddingCodes guest regs before.length tables).length
  let t : ExecutionPoint w := ⟨endpoint, endCoin, endMemory⟩
  have hLoopRun' : RunsThrough P ω used₁ startup t := by
    rw [hP]
    rwa [← hS]
  have hFinish : CodeAt P t.pc finish := by
    rw [hP]
    simpa only [endpoint, t, after, List.length_append, List.append_assoc] using
      codeAtMiddle (before ++ runGeometricEmbeddingCodes guest regs before.length tables) finish (initializeBaselineOutputCode m ++ [.halt])
  let trace := executed.foldl (replayGeometricBox good emit) ⟨0, basis⟩
  obtain ⟨out, hExec, hCount, hOut⟩ := finishCompleteReplay (by omega) P ω t literalBound N (2 ^ v) fuel rowBound startup.memory
    (driverJobWords ℓ J) trace hEnd hRows (Nat.pow_lt_pow_right (by decide) hvw) hPinned.stride hFinish
  refine ⟨9 + 6 * J.length + used₀ + used₁ + 3, ?_, out, basis, hBasis, ?_, hCount, ?_⟩
  · change _ ≤ 9 + 6 * J.length + completeStartupOverhead (m := m) D C c factor ℓ p J.length literalBound +
      (tables.map fun e => e.1.val.val + 3 + completeEmbeddingWork B literalBound acceptBound e).sum + 3
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hUsed₀ _) hUsed₁) _
  · rw [(((hPrefix.trans hStartupRun).trans hLoopRun') 3)]
    exact hExec
  · rw [hOut]
    change {x | x ∈ trace.rows} = _
    rw [hTraversal]
private theorem jobsTotal_wordSize {a ℓ : ℕ} (J : List ℕ)
    (hJobs : JobsInRange ℓ J) (hLen : J.length ≤ a * 2 ^ ℓ) : J.sum < 2 ^ (a + 2 * ℓ + 2) := by
  have hSum : J.sum ≤ J.length * 2 ^ (ℓ + 1) := by
    induction J with
    | nil => simp
    | cons x xs ih =>
      have hX := (hJobs x List.mem_cons_self).2.le
      have hXS : JobsInRange ℓ xs := fun j hj => hJobs j (List.mem_cons_of_mem _ hj)
      have hY := ih hXS (by simp only [List.length_cons] at hLen; omega)
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hN : J.length ≤ 2 ^ (a + ℓ) := by
    rw [pow_add]
    exact hLen.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have h := hSum.trans (Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hN)
  rw [← pow_add] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem geometricKappaWordExponent {R D ℓ digit : ℕ} (hDigit : digit < D * (ℓ + 1) + 1) :
    let k := (R + 1) * D * (ℓ + 1) + 1
    (geometricKappaWords R digit).1 < 2 ^ k ∧ (geometricKappaWords R digit).2 < 2 ^ k := by
  let E := (R + 1) * D * (ℓ + 1)
  have hNumerator : (1 + R) ^ digit ≤ 2 ^ E := by
    calc
      _ ≤ (2 ^ (R + 1)) ^ digit :=
        Nat.pow_le_pow_left (by simpa only [Nat.add_comm 1 R] using (Nat.lt_two_pow_self (n := R + 1)).le) _
      _ = 2 ^ ((R + 1) * digit) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by
        have h := Nat.mul_le_mul_left (R + 1) (show digit ≤ D * (ℓ + 1) by omega)
        rwa [← Nat.mul_assoc] at h)
  have hDenominator := (Nat.pow_le_pow_left (show R ≤ 1 + R by omega) digit).trans hNumerator
  have hStrict : (2 : ℕ) ^ E < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨hNumerator.trans_lt hStrict, hDenominator.trans_lt hStrict⟩

private theorem geometricPackedArithmetic {m d w R D ℓ total A totalExp errorExp targetExp : ℕ}
    (hDim : d + 1 ≤ m) (hR : 0 < R) (digits : Fin (d + 1) → Fin (D * (ℓ + 1) + 1))
    (targets : Fin (d + 1) → RationalWords)
    (allTargets : ∀ i, (targets i).1 < 2 ^ targetExp ∧ (targets i).2 < 2 ^ targetExp ∧ 0 < (targets i).2)
    (hTotal : total < 2 ^ totalExp) (hError : A < 2 ^ errorExp) :
    let k := (R + 1) * D * (ℓ + 1) + 1
    let sumExp := 1 + (k + 1) * m
    let words (i : Fin (d + 1)) := geometricKappaWords R (digits i).val
    let ends := (List.ofFn words).foldl addRationalPair (0, 1)
    let projected := (List.ofFn (fun i : Fin d => words i.castSucc)).foldl addRationalPair (0, 1)
    let shift := profileShiftPair total A projected
    let shiftExp := max totalExp errorExp + sumExp + 1
    targetExp + ℓ + 1 + k ≤ w - 1 →
    totalExp + ℓ + 1 + sumExp ≤ w - 1 →
    (∀ i, validFractionComparison w (2 ^ ℓ) (targets i, words i)) ∧
      validFractionComparison w (2 ^ ℓ) ((total, 1), ends) ∧
      shift.1 < 2 ^ shiftExp ∧ shift.2 < 2 ^ shiftExp ∧ 0 < shift.2 := by
  intro k sumExp words ends projected shift shiftExp hCheckTarget hCheckTotal
  have hK (i : Fin (d + 1)) : (words i).1 < 2 ^ k ∧ (words i).2 < 2 ^ k :=
    geometricKappaWordExponent (digits i).isLt
  have hKpos (i : Fin (d + 1)) : 0 < (words i).2 := pow_pos hR _
  have hSum {b : ℕ} (hb : b ≤ m) (term : Fin b → RationalWords) (hs : ∀ i, term i ∈ Set.range words) :
      let sum := (List.ofFn term).foldl addRationalPair (0, 1)
      sum.1 < 2 ^ sumExp ∧ sum.2 < 2 ^ sumExp ∧ 0 < sum.2 := by
    have hMem (x : RationalWords) (hx : x ∈ List.ofFn term) : x ∈ Set.range words := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hs i
    have hFit := foldAddRationalPairBound (List.ofFn term) (0, 1) (a := 1) (b := k) (by decide)
      (fun x hx => by obtain ⟨i, rfl⟩ := hMem x hx; exact hK i)
    have hGrow : (2 : ℕ) ^ (1 + (k + 1) * (List.ofFn term).length) ≤ 2 ^ sumExp := by
      apply Nat.pow_le_pow_right (by decide)
      rw [List.length_ofFn]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
    exact ⟨hFit.1.trans_le hGrow, hFit.2.trans_le hGrow,
      (addPlacedFractionsValue (0, 1) _ (by decide) (fun x hx => by obtain ⟨i, rfl⟩ := hMem x hx; exact hKpos i)).2⟩
  have hAll := hSum hDim words (fun i => ⟨i, rfl⟩)
  have hProj := hSum (show d ≤ m by omega) (fun i : Fin d => words i.castSucc) (fun i => ⟨i.castSucc, rfl⟩)
  have hScale : (2 : ℕ) ^ ℓ < 2 ^ (ℓ + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hLift {x i j : ℕ} (hx : x < 2 ^ i) (hij : i ≤ j) : x < 2 ^ j :=
    hx.trans_le (Nat.pow_le_pow_right (by decide) hij)
  have hT' : total < 2 ^ (max totalExp errorExp) := hLift hTotal (le_max_left _ _)
  have hA' : A < 2 ^ (max totalExp errorExp) := hLift hError (le_max_right _ _)
  have hL := mul_lt_binaryBound hT' hProj.2.1
  have hS := mul_lt_binaryBound hA' hProj.1
  refine ⟨?_, ?_, ?_, ?_, hProj.2.2⟩
  · intro i
    have hM := mul_lt_binaryBound (allTargets i).1 (hK i).2
    have hN := mul_lt_binaryBound (mul_lt_binaryBound (hK i).1 hScale) (allTargets i).2.1
    exact ⟨hLift hM (by omega), hLift hN (by omega), (allTargets i).2.2, hKpos i⟩
  · have hM := mul_lt_binaryBound hTotal hAll.2.1
    have hN := mul_lt_binaryBound hAll.1 hScale
    refine ⟨hLift hM (by omega), ?_, Nat.zero_lt_one, hAll.2.2⟩
    rw [Nat.mul_one]
    exact hLift hN (by omega)
  · change total * projected.2 + A * projected.1 < 2 ^ (max totalExp errorExp + sumExp + 1)
    change total * projected.2 < 2 ^ (max totalExp errorExp + sumExp) at hL
    change A * projected.1 < 2 ^ (max totalExp errorExp + sumExp) at hS
    rw [pow_succ]
    omega
  · exact hLift hProj.2.1 (by dsimp [shiftExp]; omega)

private theorem hostWidthCoversAffineBits {n M p k f g w : ℕ}
    (hp : 2 ^ p ≤ (n + M + 2) ^ k)
    (hWidth : widthMin (k * f + g + 1) n M ≤ w) :
    f * p + g * (Nat.log2 (n + M + 2) + 1) ≤ w - 1 := by
  let L := Nat.log2 (n + M + 2) + 1
  have hL : 0 < L := by dsimp [L]; omega
  have hM : n + M + 2 ≤ 2 ^ L := Nat.lt_log2_self.le
  have hPow : 2 ^ p ≤ 2 ^ (L * k) := hp.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hM _)
  have hP : p ≤ L * k := (Nat.pow_le_pow_iff_right (by decide)).1 hPow
  have hTerm : f * p ≤ k * f * L := (Nat.mul_le_mul_left f hP).trans_eq (by ring)
  change (k * f + g + 1) * L ≤ w at hWidth
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hWidth
  change f * p + g * L ≤ w - 1
  omega

private theorem hostFitsNaturalFromBits {n M p k f g w x : ℕ}
    (hp : 2 ^ p ≤ (n + M + 2) ^ k)
    (hWidth : widthMin (k * f + g + 1) n M ≤ w)
    (hx : x < 2 ^ (f * p + g * (Nat.log2 (n + M + 2) + 1))) :
    x < 2 ^ (w - 1) :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (hostWidthCoversAffineBits hp hWidth))

private def driverClockCoefficient (m a C c : ℕ) : ℕ :=
  C + a + 3 + (a + 3) * c + (1 + (m - 1) + 2 * c) + c + 1

private theorem completeClockCoversInputAndAccuracy {m n ℓ p C c : ℕ} (hm : 1 < m) (hC : 0 < C) :
    n + 2 ^ ℓ + 1 ≤ partialIntegerClock n (m - 1) ℓ p C c := by
  have hPow : (2 : ℕ) ^ ℓ ≤ (2 ^ ℓ) ^ (m - 1) := by
    conv_lhs => rw [← pow_one (2 ^ ℓ : ℕ)]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have hP : 1 ≤ integerPolylog n ℓ p c := Nat.succ_le_of_lt (by unfold integerPolylog; positivity)
  unfold partialIntegerClock
  apply Nat.succ_le_succ
  exact (Nat.add_le_add_left hPow n).trans
    ((Nat.le_mul_of_pos_left _ hC).trans (Nat.le_mul_of_pos_right _ hP))

private theorem completeOutputBoundLeClock {n ℓ p d m C c C' c' : ℕ}
    (hd : d ≤ m - 1) (hC : C ≤ C') (hc : c ≤ c') :
    partialIntegerOutputBound n d ℓ p C c ≤ partialIntegerClock n (m - 1) ℓ p C' c' := by
  apply le_trans (b := partialIntegerClock n d ℓ p C c)
  · unfold partialIntegerClock partialIntegerOutputBound
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).trans (Nat.le_succ _)
  · exact partialIntegerClock_mono n ℓ p hd hC hc

private theorem completeInputWordLength {m : ℕ} (ℓ : ℕ) (J : List ℕ) (t : Fin m → ℚ) (q : ℚ) :
    (completeInput ℓ J t q).length = J.length + 2 + (2 * m + 2) := by
  have hRatLen : (ratVecWords t).length = 2 * m := by
    change ((List.finRange m).flatMap (fun i => [(t i).num, ((t i).den : ℤ)])).length = _
    simpa only [List.length_finRange] using (flattenPair_length (List.finRange m) (fun i => ((t i).num, ((t i).den : ℤ))))
  rw [completeInput_jobWords]
  simp only [List.length_append, hRatLen, driverJobWords_length, ratWords, List.length_cons, List.length_nil]

private theorem completeGuestRowAndInputSpace {m n ℓ p C c a H N factor : ℕ}
    (hm : 1 < m) (hC : 0 < C) (hN : 0 < N) (hLen : n ≤ a * 2 ^ ℓ)
    (hBoxes : N ≤ H * (ℓ + 1) ^ m)
    (hFactor : 4 * m + H + driverClockCoefficient m a C c + 5 ≤ factor) :
    let fuel := partialIntegerClock n (m - 1) ℓ p C c
    let v := (ℓ + p + 1) * factor
    2 * m * (m + N * fuel) + 2 ≤ 2 ^ (v - 1) ∧
    outputRowStart m (m + N * fuel) ≤ 2 ^ v ∧
    n + 2 + (2 * m + 2) ≤ 2 ^ (v - 1) := by
  intro fuel v
  let Q := ℓ + p + 1
  let F := driverClockCoefficient m a C c
  have hClock := clockWordExponentLinear (m - 1) ℓ p C c a
  have hClock' : clockWordExponent (m - 1) ℓ p C c a ≤ F * Q := by
    exact hClock.trans (Nat.mul_le_mul_right _ (by dsimp [F, driverClockCoefficient]; omega))
  have hE : 3 * m + H + ℓ * m + clockWordExponent (m - 1) ℓ p C c a + 4 ≤ v - 1 := by
    have h₀ : 3 * m + H + 4 + m * ℓ ≤ (4 * m + H + 4) * Q := by
      convert binaryAffinePrecisionBound (3 * m + H + 4) m 0 ℓ p using 1 <;> (try dsimp [Q]) <;> ring
    have h₁ : ((4 * m + H + 4) + F + 1) * Q ≤ v := by
      have h : 4 * m + H + 4 + F + 1 ≤ factor := by dsimp [F]; omega
      simpa only [v, Q, Nat.mul_comm] using Nat.mul_le_mul_right Q h
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h₁
    have hQ : 0 < Q := by dsimp [Q]; omega
    rw [Nat.mul_comm ℓ m]
    omega
  have hFit : 2 * m * (m + N * fuel) + 2 ≤ 2 ^ (v - 1) :=
    (guestWordsForAllRows hLen hBoxes).trans (Nat.pow_le_pow_right (by decide) hE)
  have hn : n ≤ N * fuel := by
    have h := completeClockCoversInputAndAccuracy (n := n) (ℓ := ℓ) (p := p) (c := c) hm hC
    have hN' : n ≤ fuel := (Nat.le_add_right n (2 ^ ℓ + 1)).trans (by simpa only [Nat.add_assoc] using h)
    exact hN'.trans (Nat.le_mul_of_pos_left _ hN)
  have hm' : 2 * m + 4 ≤ 2 * m * m := by nlinarith
  have hInput : n + 2 + (2 * m + 2) ≤ 2 * m * (m + N * fuel) + 2 := by
    have h := hn.trans (Nat.le_mul_of_pos_left (N * fuel) (by omega : 0 < 2 * m))
    rw [Nat.mul_add]
    omega
  have hRow : outputRowStart m (m + N * fuel) ≤ 2 * m * (m + N * fuel) + 2 := by
    unfold outputRowStart
    rw [Nat.mul_comm (m + N * fuel) m, ← Nat.mul_assoc]
    omega
  exact ⟨hFit, hRow.trans (hFit.trans (Nat.pow_le_pow_right (by decide) (by omega))), hInput.trans hFit⟩

private theorem completeGeometricRatio {m : ℕ} (hm : 1 < m) (hR : 0 < 2 * m - 2) :
    1 < consecutiveRatio (2 * m - 2) hR ∧
      (consecutiveRatio (2 * m - 2) hR : ℝ) = (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2) := by
  have hCast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hPos : (0 : ℝ) < ((2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast hR
  refine ⟨?_, ?_⟩
  · rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, consecutiveRatioReal]
    exact (lt_div_iff₀ hPos).2 (by linarith)
  · rw [consecutiveRatioReal, hCast]
    congr 1
    ring

private def completeHostPrecisionFactor (m a R D C c H factor : ℕ) : ℕ :=
  let k := (R + 1) * D + 1
  let sk := 1 + (k + 1) * m
  let clock := driverClockCoefficient m a C c
  let total := a + 4
  factor * m + (total + clock + sk + 1) + (total + sk + 1) + (k + 1) + H + m + factor + 10

private theorem completeDriverHostBounds {m a ℓ p D R C c H factor w : ℕ}
    (hm : 1 < m) (hFactor : 0 < factor) (hC : 0 < C) (hℓ : 0 < ℓ)
    (J : List ℕ) (t : Fin m → ℚ) (q : ℚ)
    (hJobs : JobsInRange ℓ J) (hLen : J.length ≤ a * 2 ^ ℓ) (hNonempty : J ≠ [])
    (hNum : 0 < q.num.natAbs) :
    let B := D * (ℓ + 1) + 1
    let N := m * (m ^ m * B ^ m)
    let M := maxWord (completeInput ℓ J t q)
    let L := Nat.log2 (J.length + M + 2) + 1
    let precision := ℓ + p + 1
    let K := m + 2 + 4 * H
    let v := precision * factor
    let fuel := partialIntegerClock J.length (m - 1) ℓ p C c
    let A := C * integerPolylog J.length ℓ p c
    let bitCoeff := completeHostPrecisionFactor m a R D C c H factor
    let totalExp := a + 2 * ℓ + 2
    let errorExp := driverClockCoefficient m a C c * precision
    let k := (R + 1) * D * (ℓ + 1) + 1
    let sk := 1 + (k + 1) * m
    let shiftExp := max totalExp errorExp + sk + 1
    N ≤ H * (ℓ + 1) ^ m →
    widthMin (K * bitCoeff + 2) J.length M ≤ w →
    (∀ j < p, q.num.natAbs * 2 ^ j ≤ q.den * N) → q.den * N < q.num.natAbs * 2 ^ p →
    q.num.natAbs * 2 ^ p ≤ 2 * (q.den * N) →
    J.length + 2 + (2 * m + 2) ≤ 2 ^ (v - 1) →
    outputRowStart m (m + N * fuel) ≤ 2 ^ v →
    2 ≤ w ∧ 0 < v ∧ v < w ∧ fuel ≤ 2 ^ (w - 1) ∧ (N + 2) * 2 ^ v ≤ 2 ^ (w - 1) ∧
    CompleteStartupBounds m w ℓ p v N J.length J.sum q.num.natAbs q.den (completeInput ℓ J t q).length ∧
    L + ℓ + 1 + k ≤ w - 1 ∧ totalExp + ℓ + 1 + sk ≤ w - 1 ∧
    shiftExp + v * m ≤ w - 1 ∧ A < 2 ^ errorExp := by
  intro B N M L precision K v fuel A bitCoeff totalExp errorExp k sk shiftExp hBoxes hWidth hBefore hAfter hDyadic hInputSpace hRows
  obtain ⟨hMJob, hMDen⟩ := completeInputMagnitude J t q hJobs hNonempty
  have hp : 2 ^ precision ≤ (J.length + M + 2) ^ K :=
    guestPrecisionPowerBound hNum hMJob hMDen hBoxes hDyadic
  have hHost : bitCoeff * precision + L ≤ w - 1 := by
    simpa only [Nat.one_mul] using (hostWidthCoversAffineBits (g := 1) hp hWidth)
  let kc := (R + 1) * D + 1
  let sc := 1 + (kc + 1) * m
  let ec := driverClockCoefficient m a C c
  let tc := a + 4
  have hP : 0 < precision := by dsimp [precision]; omega
  have hL : 0 < L := by dsimp [L]; omega
  have hParts : bitCoeff * precision = ((factor * m) * precision) + ((tc + ec + sc + 1) * precision) +
      ((tc + sc + 1) * precision) + (kc + 1) * precision + (H + m + factor + 10) * precision := by
    dsimp [bitCoeff, completeHostPrecisionFactor, tc, ec, sc, kc]
    ring
  rw [hParts] at hHost
  have hKraw : k ≤ kc * precision := by
    have h := Nat.mul_le_mul_left ((R + 1) * D) (show ℓ + 1 ≤ precision by dsimp [precision]; omega)
    change (R + 1) * D * (ℓ + 1) + 1 ≤ ((R + 1) * D + 1) * precision
    rw [Nat.add_mul ((R + 1) * D) 1 precision, Nat.one_mul]
    exact Nat.add_le_add h hP
  have hKtarget : k + ℓ + 1 ≤ (kc + 1) * precision := by
    rw [Nat.add_mul, Nat.one_mul]
    have h : ℓ + 1 ≤ precision := by dsimp [precision]; omega
    omega
  have hKP : k + 1 ≤ (kc + 1) * precision := by omega
  have hSP : sk ≤ sc * precision := by
    calc
      _ = 1 + (k + 1) * m := rfl
      _ ≤ precision + ((kc + 1) * precision) * m := Nat.add_le_add hP (Nat.mul_le_mul_right m hKP)
      _ = sc * precision := by unfold sc; ring
  have hTP : totalExp ≤ tc * precision := by
    convert binaryAffinePrecisionBound (a + 2) 2 0 ℓ p using 1 <;> dsimp [totalExp, tc, precision] <;> ring
  have hShift : shiftExp ≤ (tc + ec + sc + 1) * precision := by
    have hh : max totalExp errorExp ≤ tc * precision + ec * precision :=
      max_le (by omega) (by change ec * precision ≤ tc * precision + ec * precision; omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    dsimp only [shiftExp]
    omega
  have hv : 0 < v := Nat.mul_pos hP hFactor
  have hvw : v < w := by
    have hvm : v ≤ (factor * m) * precision := by
      change precision * factor ≤ (factor * m) * precision
      rw [Nat.mul_right_comm factor m precision, Nat.mul_comm factor precision]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hClockExp : clockWordExponent (m - 1) ℓ p C c a < ec * precision := by
    have h := clockWordExponentLinear (m - 1) ℓ p C c a
    have hx : ec * precision =
        (C + a + 3 + (a + 3) * c + (1 + (m - 1) + 2 * c) + c) * precision + precision := by
      simp only [ec, driverClockCoefficient, Nat.add_mul, Nat.one_mul]
    rw [hx]
    exact h.trans_lt (by dsimp [precision]; omega)
  have hFuelRaw : fuel ≤ 2 ^ clockWordExponent (m - 1) ℓ p C c a :=
    partialIntegerClockWordBound J.length (m - 1) ℓ p C c a hLen
  have hFuel : fuel < 2 ^ errorExp := hFuelRaw.trans_lt (Nat.pow_lt_pow_right (by decide) hClockExp)
  have hA : A < 2 ^ errorExp := by
    have hNumerator : 1 ≤ J.length + (2 ^ ℓ) ^ (m - 1) := Nat.succ_le_of_lt (by positivity)
    have hPoly : A ≤ fuel := by
      unfold fuel A partialIntegerClock
      have h := Nat.mul_le_mul_right (integerPolylog J.length ℓ p c) (Nat.mul_le_mul_left C hNumerator)
      rw [Nat.mul_one] at h
      exact h.trans (Nat.le_succ _)
    exact hPoly.trans_lt hFuel
  have hBoundN : N ≤ 2 ^ (H + ℓ * m) := calc
    _ ≤ H * (ℓ + 1) ^ m := hBoxes
    _ ≤ 2 ^ H * (2 ^ ℓ) ^ m := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)
    _ = _ := by rw [pow_add, pow_mul]
  have hScaleBudget : H + ℓ * m + factor * precision + 3 ≤ (H + m + factor + 10) * precision := by
    have hMul := Nat.mul_le_mul_left m (show ℓ ≤ precision by dsimp [precision]; omega)
    have hSmall := Nat.le_mul_of_pos_right (H + 10) hP
    rw [Nat.mul_comm ℓ m, show H + m + factor + 10 = (H + 10) + m + factor by omega, Nat.add_mul, Nat.add_mul]
    omega
  have hFrames : (N + 2) * 2 ^ v ≤ 2 ^ (w - 1) := by
    have hN₂ : N + 2 ≤ 2 ^ (H + ℓ * m + 2) := by
      rw [pow_add]
      norm_num
      have hp : (0 : ℕ) < 2 ^ (H + ℓ * m) := by positivity
      omega
    have hExp : H + ℓ * m + 2 + v ≤ w - 1 := by
      have hvEq : v = factor * precision := Nat.mul_comm _ _
      rw [hvEq]
      omega
    exact ((Nat.mul_le_mul_right (2 ^ v) hN₂).trans_eq (by rw [← pow_add])).trans
      (Nat.pow_le_pow_right (by decide) hExp)
  have hBudgetFits : 2 * (q.den * N) < 2 ^ (w - 1) := by
    have hDen : q.den < 2 ^ L := hMDen.trans_lt ((show M ≤ J.length + M + 2 by omega).trans_lt Nat.lt_log2_self)
    have hN' : N < 2 ^ (H + ℓ * m + 1) := hBoundN.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hProd := mul_lt_binaryBound (show (2 : ℕ) < 2 ^ (2 : ℕ) by decide) (mul_lt_binaryBound hDen hN')
    exact hProd.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hNSize : J.length + 2 + (2 * m + 2) ≤ 2 ^ v :=
    hInputSpace.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hPage : (2 : ℕ) ^ v ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hCheckTotal : totalExp + ℓ + 1 + sk ≤ w - 1 := by
    have h : totalExp + ℓ + 1 + sk ≤ (tc + sc + 1) * precision := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hl : ℓ + 1 ≤ precision := by dsimp [precision]; omega
      omega
    omega
  have hErrorExp : errorExp ≤ w - 1 := by
    have h : ec * precision ≤ (tc + ec + sc + 1) * precision := Nat.mul_le_mul_right _ (by omega)
    change ec * precision ≤ w - 1
    omega
  have hBStart : CompleteStartupBounds m w ℓ p v N J.length J.sum q.num.natAbs q.den (completeInput ℓ J t q).length := by
    refine ⟨hNSize.trans hPage, hBefore, hAfter, hDyadic, hBudgetFits, Nat.lt_two_pow_self.le.trans hPage, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hn : ℓ ≤ v := by
        exact (show ℓ ≤ precision by dsimp [precision]; omega).trans (Nat.le_mul_of_pos_right _ hFactor)
      exact hn.trans (Nat.lt_two_pow_self.le.trans hPage)
    · omega
    · have hA : 2 * 2 ^ v ≤ (N + 2) * 2 ^ v := Nat.mul_le_mul_right _ (by omega)
      exact (by omega : 2 ^ v + J.length + 2 ≤ 2 * 2 ^ v).trans (hA.trans hFrames)
    · exact ((outputRowStart_mono m) (Nat.le_add_right _ _)).trans hRows
    · rw [completeInputWordLength]
      exact hNSize.trans (by omega)
    · have hM' : m ≤ 2 ^ v := by omega
      exact hM'.trans_lt (Nat.pow_lt_pow_right (by decide) hvw)
    · exact (jobsTotal_wordSize J hJobs hLen).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hArith : shiftExp + v * m ≤ w - 1 := by
    have hVproduct : v * m = (factor * m) * precision := by change (precision * factor) * m = _; ring
    rw [hVproduct]
    omega
  exact ⟨by omega, hv, hvw, hFuel.le.trans (Nat.pow_le_pow_right (by decide) hErrorExp), hFrames, hBStart,
    by omega, hCheckTotal, hArith, hA⟩

private structure ChosenPartialSolver (d a : ℕ) where
  program : List Instr
  minWidth : ℕ
  coefficient : ℕ
  degree : ℕ
  verified : ∀ (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ),
    IsAdmissiblePartial a ℓ J κ q →
    ∀ w : ℕ, widthMin minWidth J.length (maxWord (partialInput ℓ J κ q)) ≤ w →
      (∀ ω : Coins, ∃ mem, runFor program w (partialInput ℓ J κ q)
          (coefficient * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) * polylog3 J.length (epsOf ℓ) q degree) ω
            = some mem ∧
          (outCount mem : ℝ) ≤ coefficient * (1 / epsOf ℓ) ^ d * polylog3 J.length (epsOf ℓ) q degree) ∧
      FailsAtMost program w (partialInput ℓ J κ q)
        (coefficient * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) * polylog3 J.length (epsOf ℓ) q degree)
        (fun mem => ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
          (fun i => coefficient * (κ i : ℝ) * polylog3 J.length (epsOf ℓ) q degree)) q

private noncomputable def choosePartialAt (a d : ℕ) (h : PartialProfileSolvable d) : ChosenPartialSolver d a := by
  apply Classical.choice
  obtain ⟨P, b, C, c, hP⟩ := h a
  exact ⟨⟨P, b, C, c, hP⟩⟩

private def acceptedCaseEmbedding {m B ℓ a : ℕ} {J : List ℕ} {targets : Fin m → ℚ} {r : ℚ}
    (box : AcceptedGeometricBox r ℓ a B J targets) : ActiveEmbedding m :=
  ⟨⟨box.val.1, box.property.1⟩, geometricBoxEmbedding box⟩

private noncomputable def callMemoryAtRank {m B ℓ a v : ℕ} {J : List ℕ} {targets : Fin m → ℚ} {r : ℚ}
    (program : ActiveEmbedding m → List Instr) (p fuel : ℕ) (box : AcceptedGeometricBox r ℓ a B J targets)
    (rank : ℕ) (ω : Coins) : ℤ → BitVec v :=
  (exec (program (acceptedCaseEmbedding box)) (fun i => ω (i + rank * fuel)) fuel 0 0
    (loadWords v (partialInput ℓ J (fun i : Fin box.val.1.val => rawBoxKappa r box.val i.castSucc)
      (dyadicBudgetRational p)))).getD (fun _ => 0)

private theorem executeChosenPartial {m ℓ a R D v p C c : ℕ} (hR : 0 < R)
    (hAccuracy : 1 ≤ ℓ) (hp : 0 < p) (J : List ℕ) (hJobs : JobsInRange ℓ J) (hCount : J.length ≤ a * 2 ^ ℓ)
    (targets : Fin m → ℚ)
    (table : (e : ActiveEmbedding m) → ChosenPartialSolver e.1.val.val a)
    (hGlobalC : ∀ e, (table e).coefficient ≤ C) (hGlobalc : ∀ e, (table e).degree ≤ c)
    (hWidth : ∀ e, (table e).minWidth * (partialWordExponent a R D ℓ p + 3) ≤ v)
    (hWordSize : partialWordExponent a R D ℓ p < v)
    (box : AcceptedGeometricBox (consecutiveRatio R hR) ℓ a (D * (ℓ + 1) + 1) J targets) (rank : ℕ) :
    let d := box.val.1.val
    let e := acceptedCaseEmbedding box
    let P := (table e).program
    let fuel := partialIntegerClock J.length (m - 1) ℓ p C c
    let κ (i : Fin d) := rawBoxKappa (consecutiveRatio R hR) box.val i.castSucc
    let input := partialInput ℓ J κ (dyadicBudgetRational p)
    let final := callMemoryAtRank (v := v) (fun e => (table e).program) p fuel box rank
    let A := C * integerPolylog J.length ℓ p c
    (∀ x ∈ input, 0 ≤ x ∧ x < (2 : ℤ) ^ v) ∧
    (∀ ω, exec P (fun i => ω (i + rank * fuel)) fuel 0 0 (loadWords v input) = some (final ω) ∧
      outCount (final ω) ≤ fuel) ∧
    coinLaw {ω : Coins | ¬ ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d (final ω))
      (partialBox ℓ κ) (geometricBoxError A box)} ≤ ENNReal.ofReal (epsOf p) := by
  intro d e P fuel κ input final A
  let localC := (table e).coefficient
  let localc := (table e).degree
  let q := dyadicBudgetRational p
  have hLocalQ : (q : ℝ) = epsOf p := dyadicBudgetRationalReal p
  have hLocalQ₀ : 0 < q := by
    rw [← Rat.cast_pos (K := ℝ), hLocalQ]
    unfold epsOf
    positivity
  have hLocalQ₁ : q < 1 := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, hLocalQ]
    unfold epsOf
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hp.ne')
  have hPartial : IsAdmissiblePartial a ℓ J κ q :=
    acceptedGeometricBoxAdmissible hAccuracy hJobs hCount q hLocalQ₀ hLocalQ₁ box
  let digits (i : Fin d) := (box.val.2.2 i.castSucc).val
  have hdr (i : Fin d) : digits i ≤ D * (ℓ + 1) := Nat.le_of_lt_succ (box.val.2.2 i.castSucc).isLt
  obtain ⟨hN, hWords⟩ := projectedPartialWordBounds hR J hJobs hCount digits hdr
  have hW : widthMin (table e).minWidth J.length (maxWord input) ≤ v :=
    partialWidthFromExponent input hN (fun x hx => (hWords x hx).2) (hWidth e)
  have hWords' : ∀ x ∈ input, 0 ≤ x ∧ x < (2 : ℤ) ^ v := by
    intro x hx
    obtain ⟨hNonneg, hRaw⟩ := hWords x hx
    have hFit := hRaw.trans_lt (Nat.pow_lt_pow_right (by decide) hWordSize)
    have hFit' : (x.natAbs : ℤ) < (2 : ℤ) ^ v := by exact_mod_cast hFit
    exact ⟨hNonneg, by rwa [Int.natAbs_of_nonneg hNonneg] at hFit'⟩
  let T := localC * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) * polylog3 J.length (epsOf ℓ) (epsOf p) localc
  have hVerified : _ := (table e).verified ℓ J κ q hPartial v hW
  have hOldRun : ∀ ω : Coins, ∃ mem, runFor P v input T ω = some mem ∧
      (outCount mem : ℝ) ≤ localC * (1 / epsOf ℓ) ^ d * polylog3 J.length (epsOf ℓ) (epsOf p) localc := by
    simpa only [P, T, input, localC, localc, d, e, acceptedCaseEmbedding, q, dyadicBudgetRationalReal] using hVerified.1
  have hOldSuccess : FailsAtMost P v input T
      (fun mem => ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
        (fun i => localC * (κ i : ℝ) * polylog3 J.length (epsOf ℓ) (epsOf p) localc)) (epsOf p) := by
    simpa only [P, T, input, localC, localc, d, e, acceptedCaseEmbedding, q, dyadicBudgetRationalReal] using hVerified.2
  have hκ (i : Fin d) : 0 ≤ κ i := (le_trans (show (0 : ℚ) ≤ 1 by norm_num) (hPartial.2.2.2.2.2.1.2 i).1)
  obtain ⟨hSmallRun, hSmallFail⟩ := fixedPartialRun P localC localc ℓ p v J κ hκ T rfl hOldRun hOldSuccess
  let small := partialIntegerClock J.length d ℓ p localC localc
  have hd : d ≤ m - 1 := Nat.le_sub_one_of_lt box.val.1.isLt
  have hF : small ≤ fuel := partialIntegerClock_mono J.length ℓ p hd (hGlobalC e) (hGlobalc e)
  have hCap : partialIntegerOutputBound J.length d ℓ p localC localc ≤ fuel :=
    completeOutputBoundLeClock hd (hGlobalC e) (hGlobalc e)
  have hRun (ω : Coins) : exec P (fun i => ω (i + rank * fuel)) fuel 0 0 (loadWords v input) = some (final ω) ∧
      outCount (final ω) ≤ fuel := by
    let shifted (i : ℕ) := ω (i + rank * fuel)
    obtain ⟨mem, hm, hc⟩ := hSmallRun shifted
    have hExec : exec P shifted fuel 0 0 (loadWords v input) = some mem := by
      rw [← Nat.add_sub_of_le hF]
      exact moreFuel P shifted small (fuel - small) 0 0 _ mem hm
    have hOutput : final ω = mem := by
      change (exec P shifted fuel 0 0 (loadWords v input)).getD _ = mem
      rw [hExec]
      rfl
    rw [hOutput]
    exact ⟨hExec, hc.trans hCap⟩
  let oldGood (mem : ℤ → BitVec v) := ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
    (fun i => localC * (integerPolylog J.length ℓ p localc : ℝ) * (κ i : ℝ))
  let newGood (mem : ℤ → BitVec v) := ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
    (geometricBoxError A box)
  have hGood (mem : ℤ → BitVec v) (h : oldGood mem) : newGood mem := by
    apply enlargeApproximationError h
    intro i
    have hE := Nat.mul_le_mul (hGlobalC e) (integerPolylog_monoExponent J.length ℓ p (hGlobalc e))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (Rat.cast_nonneg.2 (hκ i))
  have hSubset := boundedExecutionMonotone P small fuel hF (loadWords v input) oldGood newGood hGood
  refine ⟨hWords', hRun, ?_⟩
  change coinLaw {ω : Coins | ¬ newGood (final ω)} ≤ _
  rw [guestFailureAfterDeterministicOffset P fuel (rank * fuel) (loadWords v input) newGood final (fun ω => (hRun ω).1)]
  exact (measure_mono hSubset).trans hSmallFail

private theorem ratVecWordsLength {m : ℕ} (targets : Fin m → ℚ) : (ratVecWords targets).length = 2 * m := by
  change ((List.finRange m).flatMap (fun i => [(targets i).num, ((targets i).den : ℤ)])).length = _
  simpa only [List.length_finRange] using
    (flattenPair_length (List.finRange m) (fun i => ((targets i).num, ((targets i).den : ℤ))))

private def acceptedCallOverhead (m : ℕ) (program : List Instr) : ℕ :=
  100 + 100 * m + (prepareGuestFrameCode (program.flatMap instructionAddresses)).length

private theorem acceptedCallOverheadBound {m d n fuel rows : ℕ} (hd : d ≤ m)
    (hN : n + 2 ≤ fuel) (hRow : rows ≤ fuel) (program : List Instr) :
    15 + 10 * d + (7 * (n + 2) + 4 + 2 * (2 * d + 2) +
      (prepareGuestFrameCode (program.flatMap instructionAddresses)).length +
      20 * fuel + 3 + ((5 + 24 * d + 4 * m) * rows + 4)) + 3 ≤ acceptedCallOverhead m program * fuel := by
  let L := (prepareGuestFrameCode (program.flatMap instructionAddresses)).length
  have hFuel : 0 < fuel := by omega
  have hRun₀ := Nat.mul_le_mul_left 7 hN
  have hRun₁ := Nat.mul_le_mul (show 5 + 24 * d + 4 * m ≤ 5 + 28 * m by omega) hRow
  have hConst : 33 + 14 * d + L ≤ (33 + 14 * m + L) * fuel :=
    (by omega : 33 + 14 * d + L ≤ 33 + 14 * m + L).trans (Nat.le_mul_of_pos_right _ hFuel)
  have hScale : (33 + 14 * m + L) * fuel + 7 * fuel + 20 * fuel + (5 + 28 * m) * fuel ≤
      acceptedCallOverhead m program * fuel := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    change 33 + 14 * m + L + 7 + 20 + (5 + 28 * m) ≤ 100 + 100 * m + L
    omega
  change _ + (_ + _ + _ + L + _ + _ + _) + _ ≤ _
  omega

private theorem sumNatMapBound {α : Type} (l : List α) (cost size : α → ℕ) (scale : ℕ)
    (hPoint : ∀ x ∈ l, cost x ≤ scale * size x) : (l.map cost).sum ≤ scale * (l.map size).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (hPoint x List.mem_cons_self) (ih (fun y hy => hPoint y (List.mem_cons_of_mem _ hy)))

private theorem completeLoopTimeBound {m D ℓ literalBound fuel L : ℕ} (hm : 0 < m) (hD : 0 < D)
    (hFuel : ℓ + 1 ≤ fuel) (guest : ActiveEmbedding m → List Instr)
    (hL : ∀ e, acceptedCallOverhead m (guest e) ≤ L) :
    let B := D * (ℓ + 1) + 1
    let N := m * (m ^ m * B ^ m)
    let K := (5 * (D + 1) + 9) * m + 2 * (m * m) + 21 * m + 30 + L
    let acceptBound e := acceptedCallOverhead m (guest e) * fuel
    ((activeEmbeddings m).map fun e => e.1.val.val + 3 + completeEmbeddingWork B literalBound acceptBound e).sum ≤ K * fuel * N := by
  intro B N K acceptBound
  have hB : 1 < B := by
    dsimp [B]
    have hp : 0 < D * (ℓ + 1) := by positivity
    omega
  have hSizes : ((activeEmbeddings m).map fun e => B ^ (e.1.val.val + 1)).sum ≤ N := by
    have h := geometricOrdinalTraversal_length hm hB
    simpa only [geometricOrdinalTraversal, List.length_flatMap, List.length_map, List.length_reverse,
      List.length_finRange] using h
  apply le_trans (b := K * fuel * ((activeEmbeddings m).map fun e => B ^ (e.1.val.val + 1)).sum)
  · apply sumNatMapBound
    intro e _
    let d := e.1.val.val
    let reg := defaultGeometricBoxDriverRegisters literalBound e
    let count := B ^ (d + 1)
    let checks := (verifyGeometricBoxCode 0 reg.checks).length
    have hd : d + 1 ≤ m := e.1.val.isLt
    have hCount : 0 < count := by positivity
    have hAll := geometricCoordinateChecksCodeLength e.2 (defaultGeometricCoordinates m literalBound d)
      (defaultCompleteDriverRegisters m literalBound).targets
      ((defaultCompleteDriverRegisters m literalBound).total, (defaultCompleteDriverRegisters m literalBound).one)
      reg.checks.sumRegister reg.checks.scaleRegister 0
    have hChecks : checks ≤ 2 * (m * m) + 20 * m + 10 := by
      have hSq := Nat.mul_le_mul hd hd
      have h := Nat.mul_le_mul_left 20 hd
      change checks ≤ 2 * ((d + 1) * (d + 1)) + 20 * (d + 1) + 10 at hAll
      exact hAll.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hSq) h) 10)
    have hDecode : (5 * B + 9) * (d + 1) ≤ ((5 * (D + 1) + 9) * m) * fuel := by
      have hBw : B ≤ (D + 1) * fuel := by
        have hx := Nat.mul_le_mul_left D hFuel
        rw [Nat.add_mul, Nat.one_mul]
        change D * (ℓ + 1) + 1 ≤ _
        omega
      have hRun : 5 * B + 9 ≤ (5 * (D + 1) + 9) * fuel := by
        have hh := Nat.mul_le_mul_left 5 hBw
        have hNine : 9 ≤ 9 * fuel := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
      exact (Nat.mul_le_mul hRun hd).trans_eq (by ring)
    have hAccept : acceptBound e ≤ L * fuel := Nat.mul_le_mul_right _ (hL e)
    have hOther : 5 + checks + (acceptBound e + 2) + 1 + (d + 3 + 1) ≤
        (2 * (m * m) + 21 * m + 30 + L) * fuel := by
      have hConst : 5 + checks + 2 + 1 + (d + 3 + 1) ≤ 2 * (m * m) + 21 * m + 30 := by omega
      have h := hConst.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < fuel))
      rw [Nat.add_mul]
      omega
    have hBody : (5 * B + 9) * (d + 1) + 5 + checks + (acceptBound e + 2) + 1 + (d + 3 + 1) ≤ K * fuel := by
      change _ ≤ ((5 * (D + 1) + 9) * m + 2 * (m * m) + 21 * m + 30 + L) * fuel
      have hCombined : (5 * (D + 1) + 9) * m + 2 * (m * m) + 21 * m + 30 + L =
          (5 * (D + 1) + 9) * m + (2 * (m * m) + 21 * m + 30 + L) := by omega
      rw [hCombined, Nat.add_mul ((5 * (D + 1) + 9) * m) (2 * (m * m) + 21 * m + 30 + L) fuel]
      simpa only [Nat.add_assoc] using Nat.add_le_add hDecode hOther
    have hExtra : d + 3 + 1 ≤ (d + 3 + 1) * count := Nat.le_mul_of_pos_right _ hCount
    let work := (5 * B + 9) * (d + 1) + 5 + checks + (acceptBound e + 2) + 1
    change d + 3 + (work * count + 1) ≤ (K * fuel) * count
    calc
      _ = work * count + (d + 3 + 1) := by omega
      _ ≤ work * count + (d + 3 + 1) * count := Nat.add_le_add_left hExtra _
      _ = (work + (d + 3 + 1)) * count := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right count hBody
  · exact Nat.mul_le_mul_left _ hSizes

private def startupTimeScale {m : ℕ} (D C c factor literalBound : ℕ) : ℕ :=
  100 + 100 * m + 100 * (m * m) + c + 20 * factor +
    (storeCompleteConstantsCode (completeInitializationConstants D C factor (defaultCompleteDriverRegisters m literalBound))).length

private theorem completeStartupTimeBound {m D C c factor ℓ p n literalBound : ℕ} (hm : 1 < m) (hC : 0 < C) :
    9 + 6 * n + completeStartupOverhead (m := m) D C c factor ℓ p n literalBound + 3 ≤
      startupTimeScale (m := m) D C c factor literalBound * partialIntegerClock n (m - 1) ℓ p C (c + 1) := by
  let W := partialIntegerClock n (m - 1) ℓ p C (c + 1)
  let logN := Nat.log2 (n + 2)
  let L := logN + 1
  let B := L * (ℓ + 1) * (p + 1)
  let E := (storeCompleteConstantsCode
    (completeInitializationConstants D C factor (defaultCompleteDriverRegisters m literalBound))).length
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLP : L ≤ B := by
    dsimp [B]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hℓP : ℓ + 1 ≤ B := by
    dsimp [B]
    exact (Nat.le_mul_of_pos_left _ hLpos).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hPP : p + 1 ≤ B := Nat.le_mul_of_pos_left _ (Nat.mul_pos hLpos (by omega))
  have hLexp : B ≤ integerPolylog n ℓ p (c + 1) := by
    change B ≤ B ^ (c + 1)
    conv_lhs => rw [← pow_one B]
    exact Nat.pow_le_pow_right (by dsimp [B]; positivity) (by omega)
  have hW : integerPolylog n ℓ p (c + 1) ≤ W := by
    have hCoef : 0 < C * (n + (2 ^ ℓ) ^ (m - 1)) := by positivity
    exact (Nat.le_mul_of_pos_left _ hCoef).trans (Nat.le_succ _)
  have hln := hLP.trans (hLexp.trans hW)
  have hpa := hPP.trans (hLexp.trans hW)
  have hae := hℓP.trans (hLexp.trans hW)
  have hn : n ≤ W := by
    have h := completeClockCoversInputAndAccuracy (n := n) (ℓ := ℓ) (p := p) (c := c + 1) hm hC
    exact (Nat.le_add_right n (2 ^ ℓ + 1)).trans (by simpa only [Nat.add_assoc] using h)
  have hv : (ℓ + p + 1) * factor ≤ (3 * factor) * W := by
    have h₀ : ℓ + p + 1 ≤ 3 * W := by omega
    exact (Nat.mul_le_mul_right factor h₀).trans_eq (by ring)
  have hv₄ : 4 * ((ℓ + p + 1) * factor) ≤ (4 * (3 * factor)) * W :=
    (Nat.mul_le_mul_left 4 hv).trans_eq (by ring)
  have hStatic : 86 + 7 * m + 4 * (m * m) + c + E ≤ (71 + 100 * m + 100 * (m * m) + c + E) * W := by
    have hm0 : 0 < m := by omega
    have hA : 86 + 7 * m + 4 * (m * m) + c + E ≤ 71 + 100 * m + 100 * (m * m) + c + E := by omega
    exact hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hSum : (71 + 100 * m + 100 * (m * m) + c + E) * W + 28 * W + (4 * (3 * factor)) * W ≤
      startupTimeScale (m := m) D C c factor literalBound * W := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    change _ ≤ 100 + 100 * m + 100 * (m * m) + c + 20 * factor + E
    omega
  change 9 + 6 * n + completeStartupOverhead (m := m) D C c factor ℓ p n literalBound + 3 ≤
    startupTimeScale (m := m) D C c factor literalBound * W
  apply le_trans _ hSum
  unfold completeStartupOverhead outputRowStart
  change _ + (4 + (1 + 2 * (2 * m + 2)) + E + (m + 5) +
    (6 * p + 8 + (14 + 4 * ((ℓ + p + 1) * factor) + 4 * ℓ + 5 * logN) + (10 + c + (m - 1))) +
    (7 * (n + 2) + (1 + 2 * (m * m)) + m + 12 + 2 * m * m)) + 3 ≤ _
  rw [Nat.mul_assoc 2 m m]
  change logN + 1 ≤ W at hln
  change p + 1 ≤ W at hpa
  change ℓ + 1 ≤ W at hae
  have hm0 : m - 1 ≤ m := Nat.sub_le _ _
  have hStartConst : 86 + 7 * m + 4 * (m * m) + c +
      (storeCompleteConstantsCode (completeInitializationConstants D C factor
        (defaultCompleteDriverRegisters m literalBound))).length ≤ (71 + 100 * m + 100 * (m * m) + c + E) * W := hStatic
  omega

private theorem completePolylogLower (n ℓ degree : ℕ) {q : ℝ} (hq : 0 < q) (hql : q ≤ 1) :
    1 ≤ polylog3 n (epsOf ℓ) q degree := by
  have hA : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hQ : 1 ≤ Real.logb 2 (2 / q) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hq).2 (by linarith))
  simp only [polylog3, logAccuracy]
  apply one_le_pow₀
  have ha : 1 ≤ Real.logb 2 ((n : ℝ) + 2) * ((ℓ : ℝ) + 1) :=
    hA.trans (le_mul_of_one_le_right (zero_le_one.trans hA) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  exact ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) hQ)

private def driverGlobalCoefficient (m a C c H K : ℕ) : ℕ :=
  let G := H * 2 ^ (c + 1) * (H + m + 2) ^ (c + 1)
  (K * (C + 1) + (m + C * (a + 1) + 1) + (2 * m + 1) * C + (m + 12 + 2 * m * m)) * G

private theorem completeDriverPerformance {m a n ℓ p C c H N K used : ℕ}
    (hm : 1 < m) (hN : 0 < N) (hH : 0 < H) (hLen : n ≤ a * 2 ^ ℓ)
    (hBox : N ≤ H * (ℓ + 1) ^ m) {q : ℝ} (hq : 0 < q) (hql : q ≤ 1)
    (hsplit : q / (2 * (N : ℝ)) ≤ epsOf p) (hUsed : used ≤ K * N * partialIntegerClock n (m - 1) ℓ p C (c + 1)) :
    let coeff := driverGlobalCoefficient m a C c H K
    let degree := m + 2 * (c + 1)
    let P := polylog3 n (epsOf ℓ) q degree
    let accuracy := (1 / epsOf ℓ) ^ (m - 1)
    let fuel := partialIntegerClock n (m - 1) ℓ p C c
    let A := C * integerPolylog n ℓ p c
    (used : ℝ) ≤ coeff * ((n : ℝ) + accuracy) * P ∧
      ((m + N * fuel : ℕ) : ℝ) ≤ coeff * accuracy * P ∧
      (2 * (m : ℝ) + 1) * A ≤ coeff * P := by
  intro coeff degree P accuracy fuel A
  let G := H * 2 ^ (c + 1) * (H + m + 2) ^ (c + 1)
  let I := integerPolylog n ℓ p (c + 1)
  let S := (2 ^ ℓ : ℕ) ^ (m - 1)
  have hIS : 0 < I := by unfold I integerPolylog; positivity
  have hSS : 0 < S := by dsimp [S]; positivity
  have hn : n ≤ a * S := by
    apply hLen.trans
    apply Nat.mul_le_mul_left
    conv_lhs => rw [← pow_one (2 ^ ℓ : ℕ)]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have hGN : (N : ℝ) * (I : ℝ) ≤ G * P := by
    have h := geometricDriverPolylogBudget n ℓ p (c + 1) m H N hN hH hBox hq hql hsplit
    simpa only [G, I, P, degree, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hP : 0 ≤ P := zero_le_one.trans (completePolylogLower n ℓ degree hq hql)
  have hAccuracy : (S : ℝ) = accuracy := by simp [S, accuracy, epsOf]
  have hOperating : partialIntegerClock n (m - 1) ℓ p C (c + 1) ≤ (C + 1) * (n + S) * I := by
    change C * (n + S) * I + 1 ≤ _
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have h : 0 < (n + S) * I := Nat.mul_pos (by omega) hIS
    omega
  have hFuel : fuel ≤ (C * (a + 1) + 1) * S * I := by
    have hI : integerPolylog n ℓ p c ≤ I := integerPolylog_monoExponent n ℓ p (by omega)
    have hQ : n + S ≤ (a + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left C hQ) hI
    rw [← Nat.mul_assoc C (a + 1) S] at h
    change C * (n + S) * integerPolylog n ℓ p c + 1 ≤ _
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have hPos : 0 < S * I := Nat.mul_pos hSS hIS
    omega
  let core := K * (C + 1) + (m + C * (a + 1) + 1) + (2 * m + 1) * C + (m + 12 + 2 * m * m)
  have hCoeff : coeff = core * G := rfl
  have hMainTime : K * (C + 1) * G ≤ coeff := by rw [hCoeff]; exact Nat.mul_le_mul_right _ (by dsimp [core]; omega)
  have hMainRows : (m + C * (a + 1) + 1) * G ≤ coeff := by rw [hCoeff]; exact Nat.mul_le_mul_right _ (by dsimp [core]; omega)
  have hMainError : (2 * m + 1) * C * G ≤ coeff := by rw [hCoeff]; exact Nat.mul_le_mul_right _ (by dsimp [core]; omega)
  refine ⟨?_, ?_, ?_⟩
  · have hT := hUsed.trans (Nat.mul_le_mul_left (K * N) hOperating)
    calc
      _ ≤ (K : ℝ) * N * ((C : ℝ) + 1) * ((n : ℝ) + S) * I := by
        exact_mod_cast (show used ≤ K * N * (C + 1) * (n + S) * I by simpa only [Nat.mul_assoc] using hT)
      _ = ((K : ℝ) * (C + 1)) * ((n : ℝ) + S) * ((N : ℝ) * I) := by ring
      _ ≤ ((K : ℝ) * (C + 1)) * ((n : ℝ) + S) * (G * P) :=
        mul_le_mul_of_nonneg_left hGN (by positivity)
      _ = ((K * (C + 1) * G : ℕ) : ℝ) * ((n : ℝ) + accuracy) * P := by push_cast; rw [← hAccuracy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hMainTime) (by rw [← hAccuracy]; positivity)) hP
  · have hNat : m + N * fuel ≤ (m + C * (a + 1) + 1) * S * (N * I) := by
      have hFirst : m ≤ m * S * (N * I) :=
        (Nat.le_mul_of_pos_right _ hSS).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hIS))
      have hSecond := Nat.mul_le_mul_left N hFuel
      have hCombine : m * S * (N * I) + N * ((C * (a + 1) + 1) * S * I) =
          (m + C * (a + 1) + 1) * S * (N * I) := by ring
      exact (Nat.add_le_add hFirst hSecond).trans_eq hCombine
    calc
      _ ≤ ((m : ℝ) + C * (a + 1) + 1) * S * ((N : ℝ) * I) := by exact_mod_cast hNat
      _ ≤ ((m : ℝ) + C * (a + 1) + 1) * S * (G * P) := mul_le_mul_of_nonneg_left hGN (by positivity)
      _ = (((m + C * (a + 1) + 1) * G : ℕ) : ℝ) * accuracy * P := by push_cast; rw [← hAccuracy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hMainRows) (by rw [← hAccuracy]; positivity)) hP
  · have hI : integerPolylog n ℓ p c ≤ N * I := (integerPolylog_monoExponent n ℓ p (by omega : c ≤ c + 1)).trans
      (Nat.le_mul_of_pos_left _ hN)
    calc
      _ ≤ (2 * (m : ℝ) + 1) * C * ((N : ℝ) * I) := by
        have hscale : (integerPolylog n ℓ p c : ℝ) ≤ (N : ℝ) * I := by exact_mod_cast hI
        have hA' : (A : ℝ) = (C : ℝ) * (integerPolylog n ℓ p c : ℝ) := by simp [A]
        rw [hA', ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hscale (by positivity)
      _ ≤ (2 * (m : ℝ) + 1) * C * (G * P) := mul_le_mul_of_nonneg_left hGN (by positivity)
      _ = (((2 * m + 1) * C * G : ℕ) : ℝ) * P := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hMainError) hP

private noncomputable def emittedCompleteRows {m B R ℓ a v : ℕ} (hR : 0 < R)
    (J : List ℕ) (targets : Fin m → ℚ) (program : ActiveEmbedding m → List Instr) (p fuel A : ℕ)
    (ω : Coins) (raw : RawGeometricBoxChoice m B) (rank : ℕ) : List (Fin m → ℝ) := by
  classical
  exact if h : geometricBoxPasses (consecutiveRatio R hR) ℓ a J targets raw then
    let box : AcceptedGeometricBox (consecutiveRatio R hR) ℓ a B J targets := ⟨raw, h⟩
    let pieces := List.ofFn (fun i : Fin raw.1.val => geometricKappaWords R (raw.2.2 i.castSucc).val)
    recordedGuestRows (geometricBoxEmbedding box) (profileShiftPair J.sum A (pieces.foldl addRationalPair (0, 1)))
      (callMemoryAtRank (v := v) program p fuel box rank ω)
    else []

private theorem emittedCompleteRows_match {m B R ℓ a v : ℕ} (hR : 0 < R)
    (J : List ℕ) (targets : Fin m → ℚ) (program : ActiveEmbedding m → List Instr) (p fuel A : ℕ)
    (ω : Coins) (box : AcceptedGeometricBox (consecutiveRatio R hR) ℓ a B J targets) (rank : ℕ) :
    {x | x ∈ emittedCompleteRows (ℓ := ℓ) (a := a) (v := v) hR J targets program p fuel A ω box.val rank} =
      restoreGeometricBox A box '' outRatSet box.val.1.val (callMemoryAtRank (v := v) program p fuel box rank ω) := by
  simp only [emittedCompleteRows, dif_pos box.property]
  exact recordedGuestRows_matchRestore hR J targets A (callMemoryAtRank (v := v) program p fuel box rank ω) box

private theorem extendCompleteRunBudget {w used : ℕ} (P : List Instr) (input : List ℤ) (ω : Coins) (T : ℝ)
    (out : ℤ → BitVec w) (hUsed : (used : ℝ) ≤ T)
    (hRun : exec P ω used 0 0 (loadWords w input) = some out) : runFor P w input T ω = some out := by
  unfold runFor
  have h : used ≤ ⌊T⌋₊ := Nat.le_floor hUsed
  rw [← Nat.add_sub_of_le h]
  exact moreFuel P ω used (⌊T⌋₊ - used) 0 0 _ out hRun

private theorem emptyProfilesApproximate (m : ℕ) (B : Set (Fin m → ℝ)) (delta : Fin m → ℝ) (hDelta : 0 ≤ delta) :
    ApproxAdd (workProfiles m (jobsOf [])) (workProfiles m (jobsOf [])) B delta := by
  rw [workProfilesEmptyJobs]
  have hFinite : ({0} : Set (Fin m → ℝ)).Finite := Set.finite_singleton 0
  have hNonneg : ({0} : Set (Fin m → ℝ)) ⊆ nonneg m := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact fun i => (le_rfl : (0 : ℝ) ≤ 0)
  have hBounds (x : Fin m → ℝ) : x - delta ≤ x ∧ x ≤ x + delta := by
    refine ⟨fun i => sub_le_self _ (hDelta i), fun i => le_add_of_nonneg_right (hDelta i)⟩
  exact ⟨hFinite, hNonneg, hFinite, hNonneg, fun x hx => ⟨x, hx.1, (hBounds x).1, (hBounds x).2⟩,
    fun x hx => ⟨x, hx, (hBounds x).1, (hBounds x).2⟩⟩

private theorem rationalNatWordsValue (q : ℚ) (hq : 0 ≤ q) :
    rationalWordsValue (q.num.natAbs, q.den) = (q : ℝ) := by
  unfold rationalWordsValue
  rw [Rat.cast_def]
  have hNum : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    calc
      _ = (((q.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq))
  rw [hNum]

private theorem dyadicBudgetRealBounds {num den N p : ℕ} (hDen : 0 < den) (hN : 0 < N)
    (hBefore : den * N < num * 2 ^ p) (hAfter : num * 2 ^ p ≤ 2 * (den * N)) :
    (num : ℝ) / den / (2 * (N : ℝ)) ≤ epsOf p ∧ (N : ℝ) * epsOf p ≤ (num : ℝ) / den := by
  have hP : 0 < (2 : ℕ) ^ p := by positivity
  have hLo := (compareUnsignedRationals num (den * (2 * N)) 1 (2 ^ p) (by positivity) hP).2
    (by simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hAfter)
  have hHi := (compareUnsignedRationals 1 (2 ^ p) num (den * N) hP (by positivity)).2
    (by simpa only [Nat.one_mul] using hBefore.le)
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, div_div, epsOf, one_div] using hLo
  · have h : epsOf p ≤ (num : ℝ) / den / (N : ℝ) := by
      simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div, epsOf, one_div] using hHi
    rw [mul_comm]
    exact (le_div_iff₀ hNReal).1 h

set_option maxHeartbeats 2000000 in
theorem solution (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ m - 1 → PartialProfileSolvable d) :
    CompleteProfileSolvable m := by
  classical
  by_cases hOneM : m = 1
  · subst m
    exact completeProfileOne
  have hm₂ : 1 < m := by omega
  have hm₀ : 0 < m := by omega
  intro a
  by_cases ha₀ : a = 0
  · refine ⟨[], 0, 0, 0, ?_⟩
    intro ℓ J t q hAdm w hw
    let i : Fin m := ⟨0, hm₀⟩
    have hi := hAdm.2.2.2.1 i
    have ht : t i ≤ 0 := by simpa only [ha₀, Nat.cast_zero, zero_mul] using hi.2
    exact (not_lt_of_ge ht hi.1).elim
  have ha : 0 < a := by omega
  let R := 2 * m - 2
  have hR : 0 < R := by dsimp [R]; omega
  let ratio := consecutiveRatio R hR
  obtain ⟨hRatio, hRatioReal⟩ := completeGeometricRatio hm₂ hR
  obtain ⟨D, hD, hCover⟩ := acceptedGeometricBoxCoverage hm₀ ratio hRatio a ha
  let table (e : ActiveEmbedding m) : ChosenPartialSolver e.1.val.val a :=
    choosePartialAt a _ (h _ e.1.property (Nat.le_sub_one_of_lt e.1.val.isLt))
  let program (e : ActiveEmbedding m) := (table e).program
  let all := (Finset.univ : Finset (ActiveEmbedding m))
  let maxWidth := all.sup (fun e => (table e).minWidth)
  let C := all.sup (fun e => (table e).coefficient) + 1
  let c := all.sup (fun e => (table e).degree)
  let literalBound := all.sup (fun e => maxWord ((program e).flatMap instructionAddresses))
  let layoutCost := all.sup (fun e => acceptedCallOverhead m (program e))
  have hc₀ : 0 < C := by dsimp [C]; omega
  have hC (e : ActiveEmbedding m) : (table e).coefficient ≤ C :=
    (Finset.le_sup (s := all) (f := fun e => (table e).coefficient) (by simp [all])).trans (Nat.le_succ _)
  have hc (e : ActiveEmbedding m) : (table e).degree ≤ c :=
    Finset.le_sup (s := all) (f := fun e => (table e).degree) (by simp [all])
  have hWidth (e : ActiveEmbedding m) : (table e).minWidth ≤ maxWidth :=
    Finset.le_sup (s := all) (f := fun e => (table e).minWidth) (by simp [all])
  have hLiteralWidth (e : ActiveEmbedding m) : maxWord ((program e).flatMap instructionAddresses) ≤ literalBound :=
    Finset.le_sup (s := all) (f := fun e => maxWord ((program e).flatMap instructionAddresses)) (by simp [all])
  have hL (e : ActiveEmbedding m) : acceptedCallOverhead m (program e) ≤ layoutCost :=
    Finset.le_sup (s := all) (f := fun e => acceptedCallOverhead m (program e)) (by simp [all])
  let H := m * m ^ m * (D + 1) ^ m
  have hH : 0 < H := by dsimp [H]; positivity
  let factor := (4 * m + H + driverClockCoefficient m a C c + 5) +
    maxWidth * (a + (R + 1) * D + 4) + (a + (R + 1) * D + 2) + (Nat.log2 literalBound + 3)
  have hFactor : 0 < factor := by dsimp [factor]; omega
  let bitCoeff := completeHostPrecisionFactor m a R D C c H factor
  let hostWidth := (m + 2 + 4 * H) * bitCoeff + 2 + (m + 5)
  let loopScale := (5 * (D + 1) + 9) * m + 2 * (m * m) + 21 * m + 30 + layoutCost
  let K := startupTimeScale (m := m) D C c factor literalBound + loopScale
  let coefficient := driverGlobalCoefficient m a C c H K
  let degree := m + 2 * (c + 1)
  let reg := defaultCompleteDriverRegisters m literalBound
  let regs := defaultGeometricBoxDriverRegisters (m := m) literalBound
  let P := completeProfileDriverCode D C c factor reg program regs
  refine ⟨P, hostWidth, coefficient, degree, ?_⟩
  intro ℓ J t q hAdm w hw
  obtain ⟨hℓ, hJ, hLen, hTarget, hq, hq₁⟩ := hAdm
  have hqR : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hqR₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁.le
  let eps := epsOf ℓ
  let poly := polylog3 J.length eps (q : ℝ) degree
  let accuracy := (1 / eps) ^ (m - 1)
  let T := (coefficient : ℝ) * ((J.length : ℝ) + accuracy) * poly
  let delta (i : Fin m) := (coefficient : ℝ) * eps * (t i : ℝ) * poly
  let Region : Set (Fin m → ℝ) := Set.Icc 0 (fun i => (t i : ℝ))
  have hPoly : 1 ≤ poly := completePolylogLower _ _ _ hqR hqR₁
  have hAcc : 1 ≤ accuracy := by
    simp only [accuracy, eps, epsOf, one_div, inv_inv]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hNonnegT (j : Fin m) : (0 : ℝ) ≤ t j := Rat.cast_nonneg.2 (hTarget j).1.le
  have hEps : 0 ≤ eps := by unfold eps epsOf; positivity
  have hDelta : 0 ≤ delta := fun i => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hEps) (hNonnegT i))
    (zero_le_one.trans hPoly)
  have hWidthHost : hostWidth ≤ w := by
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans hw
  by_cases hEmpty : J = []
  · subst J
    have hSmallW : 3 ≤ w := by dsimp [hostWidth] at hWidthHost; omega
    have hmW : m ≤ w := by dsimp [hostWidth] at hWidthHost; omega
    have hmFit : m < 2 ^ w := hmW.trans_lt Nat.lt_two_pow_self
    have hCoeff : m + 12 + 2 * m * m ≤ coefficient := by
      let G := H * 2 ^ (c + 1) * (H + m + 2) ^ (c + 1)
      have hG : 0 < G := by dsimp [G]; positivity
      have ht : m + 12 + 2 * m * m ≤ K * (C + 1) + (m + C * (a + 1) + 1) +
          (2 * m + 1) * C + (m + 12 + 2 * m * m) := by omega
      exact ht.trans (Nat.le_mul_of_pos_right _ hG)
    have hOne : (coefficient : ℝ) ≤ (coefficient : ℝ) * accuracy * poly :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hAcc).trans
        (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hAcc)) hPoly)
    have hTime : ((m + 12 + 2 * m * m : ℕ) : ℝ) ≤ T := by simpa only [T, List.length_nil, Nat.cast_zero, zero_add]
      using (show ((m + 12 + 2 * m * m : ℕ) : ℝ) ≤ _ from (Nat.cast_le.mpr hCoeff).trans hOne)
    have hSuccess (ω : Coins) : ∃ out, runFor P w (completeInput ℓ [] t q) T ω = some out ∧
        (outCount out : ℝ) ≤ (coefficient : ℝ) * accuracy * poly ∧
        ApproxAdd (workProfiles m (jobsOf [])) (outRatSet m out) Region delta := by
      obtain ⟨out, hExec, hCount, hOut⟩ := completeDriverEmptyRun (ℓ := ℓ) hm₀ hSmallW hmFit
        D C c factor reg program regs t q ω
      refine ⟨out, extendCompleteRunBudget P _ ω T out hTime hExec, ?_, ?_⟩
      · rw [hCount]
        exact (Nat.cast_le.mpr ((Nat.le_add_right m _).trans (Nat.le_add_right _ _))).trans ((Nat.cast_le.mpr hCoeff).trans hOne)
      · rw [hOut]
        exact emptyProfilesApproximate m Region delta hDelta
    refine ⟨fun ω => by obtain ⟨out, hRun, hCount, _⟩ := hSuccess ω; exact ⟨out, hRun, hCount⟩, ?_⟩
    change coinLaw {ω : Coins | ¬ ∃ out, runFor P w (completeInput ℓ [] t q) T ω = some out ∧
      ApproxAdd (workProfiles m (jobsOf [])) (outRatSet m out) Region delta} ≤ _
    have hNone : {ω : Coins | ¬ ∃ out, runFor P w (completeInput ℓ [] t q) T ω = some out ∧
      ApproxAdd (workProfiles m (jobsOf [])) (outRatSet m out) Region delta} = ∅ := by
      ext ω
      constructor
      · intro hBad
        obtain ⟨out, hRun, _, hGood⟩ := hSuccess ω
        exact (hBad ⟨out, hRun, hGood⟩).elim
      · intro hBad
        exact (Set.notMem_empty ω hBad).elim
    rw [hNone, measure_empty]
    exact bot_le
  let B := D * (ℓ + 1) + 1
  let N := m * (m ^ m * B ^ m)
  have hB : 1 < B := by
    dsimp [B]
    have hh : 0 < D * (ℓ + 1) := Nat.mul_pos hD (by omega)
    omega
  have hBpos : 0 < B := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  have hBoxes : N ≤ H * (ℓ + 1) ^ m := by
    have h := Nat.mul_le_mul_left m (Nat.mul_le_mul_left (m ^ m) (boxOrdinalCount D ℓ m))
    simpa only [N, H, B, Nat.mul_assoc] using h
  have hNum : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.2 hq).ne'
  have hQFraction : (q : ℝ) = (q.num.natAbs : ℝ) / q.den :=
    (rationalNatWordsValue q hq.le).symm
  have hQDen : q.num.natAbs < q.den := by
    have h' : (q : ℝ) < 1 := by exact_mod_cast hq₁
    rw [hQFraction] at h'
    exact_mod_cast (div_lt_one (show (0 : ℝ) < q.den by positivity)).1 h'
  obtain ⟨p, hp, hBefore, hAfter, hMax, _⟩ := integerDyadicSubcallBudget q.num.natAbs q.den N hNum hQDen hN
  obtain ⟨hSplit, hTotalSplit⟩ := dyadicBudgetRealBounds q.den_pos hN hAfter hMax
  rw [← hQFraction] at hSplit hTotalSplit
  let precision := ℓ + p + 1
  let v := precision * factor
  let fuel := partialIntegerClock J.length (m - 1) ℓ p C c
  let fuel' := partialIntegerClock J.length (m - 1) ℓ p C (c + 1)
  let A := C * integerPolylog J.length ℓ p c
  let totalExp := a + 2 * ℓ + 2
  let errorExp := driverClockCoefficient m a C c * precision
  let kap := (R + 1) * D * (ℓ + 1) + 1
  let sumExp := 1 + (kap + 1) * m
  let shiftExp := max totalExp errorExp + sumExp + 1
  let M := maxWord (completeInput ℓ J t q)
  let L := Nat.log2 (J.length + M + 2) + 1
  have hWidthSigned : widthMin ((m + 2 + 4 * H) * bitCoeff + 2) J.length M ≤ w := by
    apply le_trans (b := widthMin hostWidth J.length M) _ hw
    exact Nat.mul_le_mul_right _ (by dsimp [hostWidth]; omega)
  obtain ⟨hGuestCells, hGuestRows, hGuestInput⟩ :=
    completeGuestRowAndInputSpace (p := p) (c := c) (factor := factor) hm₂ hc₀ hN hLen hBoxes (by dsimp [factor]; omega)
  obtain ⟨hw₂, hv₀, hvw, hFuelFit, hFrames, hStart, hTestBits, hTotalBits, hShiftBits, hErrorWord⟩ :=
    completeDriverHostBounds (D := D) (R := R) (p := p) (C := C) (c := c) (H := H) (factor := factor) (w := w)
      hm₂ hFactor hc₀ hℓ J t q hJ hLen hEmpty hNum
      hBoxes hWidthSigned hBefore hAfter hMax hGuestInput hGuestRows
  have hSpace : ℓ + 1 ≤ fuel := by
    have hF := completeClockCoversInputAndAccuracy (n := J.length) (ℓ := ℓ) (p := p) (c := c) hm₂ hc₀
    have hh : ℓ + 1 ≤ 2 ^ ℓ := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact hh.trans ((show 2 ^ ℓ ≤ J.length + 2 ^ ℓ + 1 by omega).trans hF)
  have hFInput : J.length + 2 ≤ fuel := by
    have hF := completeClockCoversInputAndAccuracy (n := J.length) (ℓ := ℓ) (p := p) (c := c) hm₂ hc₀
    have hh : 0 < (2 : ℕ) ^ ℓ := by positivity
    change J.length + 2 ≤ partialIntegerClock J.length (m - 1) ℓ p C c
    omega
  have hPrec : 0 < precision := by dsimp [precision]; omega
  let E := partialWordExponent a R D ℓ p
  have hE : E ≤ (a + (R + 1) * D + 1) * precision := partialWordExponent_linear _ _ _ _ _
  have hEwide : E + 3 ≤ (a + (R + 1) * D + 4) * precision := by
    have hEq : a + (R + 1) * D + 4 = (a + (R + 1) * D + 1) + 3 := by omega
    rw [hEq, Nat.add_mul]
    omega
  have hEstrict : E < v := by
    have hG : (a + (R + 1) * D + 1) < factor := by dsimp [factor]; omega
    exact hE.trans_lt ((Nat.mul_lt_mul_of_pos_right hG hPrec).trans_eq (Nat.mul_comm _ _))
  have hGuestWidth (e : ActiveEmbedding m) : (table e).minWidth * (E + 3) ≤ v := by
    calc
      _ ≤ maxWidth * ((a + (R + 1) * D + 4) * precision) := Nat.mul_le_mul (hWidth e) hEwide
      _ = precision * (maxWidth * (a + (R + 1) * D + 4)) := by ring
      _ ≤ v := Nat.mul_le_mul_left _ (by dsimp [factor]; omega)
  have hGuestAddresses (e : ActiveEmbedding m) : Nat.log2 (maxWord ((program e).flatMap instructionAddresses)) + 2 ≤ v := by
    let x := maxWord ((program e).flatMap instructionAddresses)
    have hLog : Nat.log2 x ≤ Nat.log2 literalBound := by
      by_cases hx : x = 0
      · simp [hx]
      · have hfit : x < 2 ^ (Nat.log2 literalBound + 1) := (hLiteralWidth e).trans_lt Nat.lt_log2_self
        have hLog := (Nat.log2_lt hx).2 hfit
        omega
    have hf : Nat.log2 literalBound + 2 ≤ factor := by dsimp [factor]; omega
    exact ((Nat.add_le_add_right hLog 2).trans hf).trans (Nat.le_mul_of_pos_left _ hPrec)
  let words (j : Fin m) : RationalWords := ((t j).num.natAbs, (t j).den)
  have hWordsVal (i : Fin m) : rationalWordsValue (words i) = (t i : ℝ) := rationalNatWordsValue _ (hTarget i).1.le
  have hWordsFit (i : Fin m) : (words i).1 < 2 ^ L ∧ (words i).2 < 2 ^ L ∧ 0 < (words i).2 := by
    have hNumWord : (t i).num ∈ completeInput ℓ J t q := by
      rw [completeInput_jobWords]
      apply List.mem_append_right
      apply List.mem_append_left
      exact List.mem_flatMap.2 ⟨i, by simp, by simp [ratWords]⟩
    have hDenWord : (((t i).den : ℕ) : ℤ) ∈ completeInput ℓ J t q := by
      rw [completeInput_jobWords]
      apply List.mem_append_right
      apply List.mem_append_left
      exact List.mem_flatMap.2 ⟨i, by simp, by simp [ratWords]⟩
    have hMfit : M < 2 ^ L := (show M ≤ J.length + M + 2 by omega).trans_lt Nat.lt_log2_self
    refine ⟨(le_maxWord_of_mem hNumWord).trans_lt hMfit, ?_, (t i).den_pos⟩
    simpa only [words, Int.natAbs_natCast] using (le_maxWord_of_mem hDenWord).trans_lt hMfit
  have hPacked (e : ActiveEmbedding m) (i : Fin (B ^ (e.1.val.val + 1))) :=
    geometricPackedArithmetic (d := e.1.val.val) (w := w) (D := D) (ℓ := ℓ) (R := R)
      (total := J.sum) (A := A) (totalExp := totalExp) (errorExp := errorExp)
      e.1.val.isLt hR (digitsOfOrdinal hBpos i) (fun j => words (e.2 j)) (fun j => hWordsFit (e.2 j))
      (jobsTotal_wordSize J hJ hLen) hErrorWord hTestBits hTotalBits
  let good := geometricBoxPasses (B := B) ratio ℓ a J t
  let boxes := geometricOrdinalTraversal (m := m) hBpos
  let qcase := AcceptedGeometricBox ratio ℓ a B J t
  let U (ω : Coins) (box : qcase) : Set (Fin box.val.1.val → ℝ) :=
    outRatSet box.val.1.val (callMemoryAtRank (v := v) program p fuel box (acceptedBoxRank good boxes box.val) ω)
  have hLocal (box : qcase) : coinLaw {ω : Coins | ¬ ApproxAdd (partialProfiles box.val.1.val (jobsOf J)) (U ω box)
      (partialBox ℓ (fun i => rawBoxKappa ratio box.val i.castSucc)) (geometricBoxError A box)} ≤ ENNReal.ofReal (epsOf p) :=
    (executeChosenPartial hR hℓ hp J hJ hLen t table hC hc hGuestWidth hEstrict box
      (acceptedBoxRank good boxes box.val)).2.2
  have hApprox := randomizedGeometricApproximation hm₀ hBpos hJ (fun i => (hTarget i).1.le) hRatioReal (A : ℝ)
    (by positivity) U (epsOf p) (q : ℝ) (by unfold epsOf; positivity) hTotalSplit hLocal
    (hCover ℓ J hJ t (fun i => (hTarget i).2))
  have hExecAll (ω : Coins) : ∃ out, runFor P w (completeInput ℓ J t q) T ω = some out ∧
      (outCount out : ℝ) ≤ (coefficient : ℝ) * accuracy * poly ∧
      outRatSet m out = Set.range (singleMachineProfile J : Fin m → _) ∪ ⋃ box, restoreGeometricBox A box '' U ω box := by
    let emit := emittedCompleteRows (B := B) (ℓ := ℓ) (a := a) (v := v) hR J t program p fuel A ω
    let acceptBound (e : ActiveEmbedding m) := acceptedCallOverhead m (program e) * fuel
    obtain ⟨used, hUsed, out, baseline, hBaseline, hRun, hOutCount, hOut⟩ :=
      runCompleteNonemptyReplay (a := a) hm₂ hw₂ literalBound D C c factor p fuel shiftExp program acceptBound J hEmpty
        t q hq (fun i => ⟨(hTarget i).1.le, (hTarget i).2⟩) ω hB hR hRatio hv₀ hvw hFuelFit hStart hFrames hGuestRows
        (fun e => (Nat.add_le_add_left (Nat.mul_le_mul_left v e.1.val.isLt.le) _).trans hShiftBits)
        hGuestAddresses (fun e x hx => (le_maxWord_of_mem hx).trans (hLiteralWidth e)) hWordsVal emit
        (fun e i => ⟨(hPacked e i).1, (hPacked e i).2.1⟩) (by
          intro e i rank
          dsimp only
          intro hGood
          let box : qcase := ⟨rawGeometricBoxOfOrdinal hBpos e i, hGood⟩
          let final := callMemoryAtRank (v := v) program p fuel box rank ω
          have hEmbedding : geometricBoxEmbedding box = e.2 := by
            ext j
            rfl
          have hCase : acceptedCaseEmbedding box = e := Sigma.ext rfl (heq_of_eq hEmbedding)
          have hBoxExec := executeChosenPartial hR hℓ hp J hJ hLen t table hC hc hGuestWidth hEstrict box rank
          obtain ⟨hWords, hRun, _⟩ := hBoxExec
          have hOut := (hRun ω).2
          have hd : e.1.val.val ≤ m := e.1.val.isLt.le
          have hSize : 2 * (outCount final * e.1.val.val) + 2 ≤ 2 ^ (v - 1) := by
            have hBound : fuel ≤ m + N * fuel := (Nat.le_mul_of_pos_left fuel hN).trans (Nat.le_add_left _ _)
            have hMul := Nat.mul_le_mul (hOut.trans hBound) hd
            exact (Nat.add_le_add_right ((Nat.mul_le_mul_left 2 hMul).trans_eq (by ring)) 2).trans hGuestCells
          have hIneq := (hPacked e i).2.2
          refine ⟨final, ?_, ?_, ?_, hOut, hSize, hIneq.1, hIneq.2.1, hIneq.2.2, ?_, ?_⟩
          · have hEval := (hRun ω).1
            change exec (program (acceptedCaseEmbedding box)) _ _ _ _ _ = some final at hEval
            rw [hCase] at hEval
            simpa only [partialInput_jobWords, box, rawGeometricBoxOfOrdinal, rawBoxKappa] using hEval
          · rw [List.length_append, driverJobWords_length, List.length_append, ratVecWordsLength]
            change J.length + 2 + (2 * e.1.val.val + 2) ≤ 2 ^ (v - 1)
            exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 2) _).trans hGuestInput
          · simpa only [partialInput_jobWords, box, rawGeometricBoxOfOrdinal, rawBoxKappa] using hWords
          · change emittedCompleteRows (v := v) (ℓ := ℓ) (a := a) hR J t program p fuel A ω
                (rawGeometricBoxOfOrdinal hBpos e i) rank = _
            unfold emittedCompleteRows
            rw [dif_pos hGood]
            change recordedGuestRows (geometricBoxEmbedding box) _ final = _
            rw [hEmbedding]
            rfl
          · rw [driverJobWords_length, List.length_append, ratVecWordsLength]
            change _ + (_ + _ + 2 * (2 * e.1.val.val + 2) + _ + _ + _ + _) + _ ≤ _
            exact acceptedCallOverheadBound hd hFInput hOut (program e))
    have hLoops := completeLoopTimeBound (literalBound := literalBound) hm₀ hD hSpace program hL
    have hStartupTime := completeStartupTimeBound (D := D) (factor := factor) (literalBound := literalBound)
      (ℓ := ℓ) (p := p) (n := J.length) (c := c) hm₂ hc₀
    have hFuelMono : fuel ≤ fuel' := partialIntegerClock_mono J.length ℓ p le_rfl le_rfl (by omega)
    have hTimeBound : used ≤ K * N * fuel' := by
      let loopTotal := ((activeEmbeddings m).map fun e => e.1.val.val + 3 + completeEmbeddingWork B literalBound acceptBound e).sum
      let startup := 9 + 6 * J.length + completeStartupOverhead (m := m) D C c factor ℓ p J.length literalBound
      have hKnown : used ≤ startup + loopTotal + 3 := hUsed
      rw [Nat.add_right_comm startup loopTotal 3] at hKnown
      have hLoop : loopTotal ≤ loopScale * fuel * N := hLoops
      have hInit : startup + 3 ≤ startupTimeScale (m := m) D C c factor literalBound * fuel' := hStartupTime
      have hParts : used ≤ startupTimeScale (m := m) D C c factor literalBound * fuel' + loopScale * fuel * N :=
        hKnown.trans (Nat.add_le_add hInit hLoop)
      calc
        _ ≤ _ := hParts
        _ ≤ startupTimeScale (m := m) D C c factor literalBound * fuel' * N + loopScale * fuel' * N :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hN) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFuelMono))
        _ = _ := by dsimp [K]; ring
    obtain ⟨hRunTime, hRowsTime, _⟩ := completeDriverPerformance hm₂ hN hH hLen hBoxes hqR hqR₁ hSplit hTimeBound
    refine ⟨out, extendCompleteRunBudget P _ ω T out hRunTime hRun, (Nat.cast_le.mpr hOutCount).trans hRowsTime, ?_⟩
    rw [hOut]
    ext x
    change x ∈ (boxes.foldl (replayGeometricBox good emit) ⟨0, baseline⟩).rows ↔ _
    rw [replayGeometricBoxes_rows good emit boxes (geometricOrdinalTraversal_nodup hB)]
    constructor
    · rintro (hx | ⟨raw, _, hGood, hx⟩)
      · exact Or.inl (by rw [← hBaseline]; exact hx)
      · let box : qcase := ⟨raw, hGood⟩
        apply Or.inr
        apply Set.mem_iUnion.2
        refine ⟨box, ?_⟩
        have he := emittedCompleteRows_match (v := v) hR J t program p fuel A ω box (acceptedBoxRank good boxes raw)
        rw [← he]
        change x ∈ emit raw (acceptedBoxRank good boxes raw)
        simpa only [Nat.zero_add] using hx
    · rintro (hx | hx)
      · exact Or.inl (by rw [← hBaseline] at hx; exact hx)
      · obtain ⟨box, hx⟩ := Set.mem_iUnion.1 hx
        apply Or.inr
        refine ⟨box.val, acceptedGeometricBox_mem_traversal ratio hB J t box, box.property, ?_⟩
        have he := emittedCompleteRows_match (v := v) hR J t program p fuel A ω box (acceptedBoxRank good boxes box.val)
        rw [← he] at hx
        change x ∈ emit box.val (acceptedBoxRank good boxes box.val) at hx
        simpa only [Nat.zero_add] using hx
  have hError : (2 * (m : ℝ) + 1) * (A : ℝ) ≤ (coefficient : ℝ) * poly :=
    (completeDriverPerformance (used := 0) (K := K) (C := C) (c := c)
      hm₂ hN hH hLen hBoxes hqR hqR₁ hSplit (Nat.zero_le _)).2.2
  refine ⟨fun ω => by obtain ⟨out, hRun, hCount, _⟩ := hExecAll ω; exact ⟨out, hRun, hCount⟩, ?_⟩
  apply le_trans (b := coinLaw {ω : Coins | ¬ ApproxAdd (workProfiles m (jobsOf J))
    (Set.range (singleMachineProfile J : Fin m → _) ∪ ⋃ box, restoreGeometricBox A box '' U ω box)
      Region (fun i => (2 * (m : ℝ) + 1) * (A : ℝ) * eps * (t i : ℝ))}) _ hApprox
  apply measure_mono
  intro ω hBad hGood
  obtain ⟨out, hRun, _, hOut⟩ := hExecAll ω
  apply hBad
  refine ⟨out, hRun, ?_⟩
  change ApproxAdd (workProfiles m (jobsOf J)) (outRatSet m out) Region delta
  rw [hOut]
  apply enlargeApproximationError hGood
  intro i
  have hErr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hError hEps) (hNonnegT i)
  change (2 * (m : ℝ) + 1) * (A : ℝ) * eps * (t i : ℝ) ≤ delta i
  have hDelta' : delta i = (coefficient : ℝ) * poly * eps * (t i : ℝ) := by
    unfold delta
    ring
  rw [hDelta']
  exact hErr

#print axioms solution
#print axioms completeProfileOne
#print axioms sumLowerBoundAfterOmittingLargest
#print axioms relativeBoxRatio
#print axioms restoredCoordinateBounds
#print axioms completePartialWork
#print axioms projectCompleteWork
#print axioms restoreApproximateWork
#print axioms geometricProfileInterval
#print axioms geometricProfileIntervalCount
#print axioms integralWorkBelowMinimum
#print axioms workProfilesOnCoordinates
#print axioms admissibleProjectedBox
#print axioms embeddedGuestArithmetic
#print axioms embeddedGuestBranch
#print axioms embeddedGuestCoin
#print axioms indirectGuestAddress
#print axioms MemoryEmbeds.write
#print axioms approximateRestoredProfiles
#print axioms approximateUnionOfBoxes
#print axioms enlargeApproximationError
#print axioms combinedFailureBudget
#print axioms guestFramesDisjoint
#print axioms chooseSortedGeometricSlice
#print axioms throughAddressedLoad
#print axioms throughAddressedStore
#print axioms dyadicSubcallBudget
#print axioms translatedGuestLoad
#print axioms constantOverheadSimulation
#print axioms coinShiftPreservesLaw
#print axioms measurableBoundedAcceptance
#print axioms guestFailureAfterDeterministicOffset
#print axioms guestProgramCode_length
#print axioms translatedLiteralAddress
#print axioms throughMachineStep
#print axioms codeAtGuestInstruction
#print axioms throughGuestLiteralAddress
#print axioms throughGuestLoadCode
#print axioms throughGuestStoreCode
#print axioms guestLiteralCell_injective
#print axioms addressesFitGuestWord
#print axioms boundedSubroutineReturn
#print axioms throughTranslatedHalt
#print axioms throughTranslatedOne
#print axioms GuestFrameHeader.preserved
#print axioms codeAtGuestBlock
#print axioms compiledSubroutineReturn
#print axioms throughGuestScratchLoad
#print axioms throughGuestArithmeticCore
#print axioms throughTranslatedBinary
#print axioms throughGuestStoreAndJump
#print axioms throughTranslatedIndirectLoad
#print axioms throughTranslatedIndirectStore
#print axioms throughTranslatedCoin
#print axioms throughTranslatedBranch
#print axioms exactGuestProgramReturn
#print axioms polylogAfterBudgetSplit
#print axioms embeddedInputFromWrittenWords
#print axioms embeddedRationalOutput
#print axioms copyFrameWordStep
#print axioms copyFrameWordLoop
#print axioms throughCopyStoredArray
#print axioms throughWriteIndirectWords
#print axioms throughReadIndirectWords
#print axioms ordinalOfBoxDigits
#print axioms readBaseDigit
#print axioms executeCountedBranchLoop
#print axioms throughInvariantCountedLoop
#print axioms liftApproximationToMachineCoordinates
#print axioms enumeratedProfileBoxCoverage
#print axioms consecutiveRatioWordPowers
#print axioms clippedSubtractUnsignedRationals
#print axioms throughAddRationalWords
#print axioms throughRationalWordCore
#print axioms throughClipRationalNumerator
#print axioms throughNormalizeRationalWords
#print axioms throughRejectSmallRational
#print axioms throughClippedRationalDifference
#print axioms rationalPairsFoldValue
#print axioms clippedRationalPairBounds
#print axioms throughMultiplyPowers
#print axioms integerDyadicSubcallBudget
#print axioms throughDyadicBudgetLoop
#print axioms approximateOneGeometricBox
#print axioms uniformErrorAfterOmission
#print axioms throughConsumeCoinPadding
#print axioms exactGuestReturnWithPadding
#print axioms polynomialGeometricBoxChoiceBound
#print axioms acceptedGeometricBoxCoverage
#print axioms geometricBoxPassesIntegerTests
#print axioms acceptedGeometricBoxAdmissible
#print axioms assembleGeometricApproximation
#print axioms randomizedGeometricApproximation
#print axioms integerPolylogComparison
#print axioms guestFrameFitsHost
#print axioms projectedPartialWordBounds
#print axioms allGuestFramesFitHost
#print axioms descendingGuestFramesSeparated
#print axioms fixedPartialRun
#print axioms geometricDriverPolylogBudget
#print axioms throughWriteBaseline
#print axioms throughCopyRegisterPair
#print axioms throughReadGeometricDigit
#print axioms throughCompareScaledFractions
#print axioms throughVerifyScaledFractions
#print axioms throughAddPlacedFraction
#print axioms throughSumPlacedFractions
#print axioms throughSaveGeometricDigit
#print axioms throughSaveGeometricDigits
#print axioms throughVerifyNaturalWordOrder
#print axioms throughVerifyGeometricBox
#print axioms throughPrepareProfileShift
#print axioms geometricCoordinateTestsCorrect
#print axioms throughSubtractProfileCoordinate
#print axioms throughSaveProfileCoordinate
#print axioms throughSaveProfileRow
#print axioms throughWriteRationalOutputRow
#print axioms throughEmitPlacedProfileRow
#print axioms throughAppendRestoredProfileRow
#print axioms throughAppendRestoredProfiles
#print axioms readEmbeddedProfileWords
#print axioms throughPrepareGuestOutputAppend
#print axioms throughAppendGuestOutput
#print axioms finishProfileOutput
#print axioms decodeBaselineOutput
#print axioms throughFloorLogWord
#print axioms throughTallyJobs
#print axioms throughCompleteTallyPrefix
#print axioms throughReadCompleteMetadata
#print axioms throughPowerOfTwoFromRegister
#print axioms throughChooseDyadicCallBudget
#print axioms outRatSetAppend
#print axioms throughWriteLiteral
#print axioms throughWriteGuestLiterals
#print axioms throughPrepareGuestFrame
#print axioms throughMaterializeGuestCall
#print axioms runMaterializedGuestCall
#print axioms runAndAppendPreparedGuest
#print axioms geometricBoxLoopGuestSection
#print axioms geometricBoxLoopGuestSplit
#print axioms throughInitializeEmbeddingCount
#print axioms driverSpillRegister_notLiteral
#print axioms throughComputeRadixCapacity
#print axioms throughCalculateDriverPrecisions
#print axioms throughInitializeDriverClocks
#print axioms throughInitializeFramesAndBaseline
#print axioms throughBeginGeometricOrdinal
#print axioms throughDecodeGeometricBox
#print axioms throughMarshalGuestCallMetadata
#print axioms throughPrepareGeometricCall
