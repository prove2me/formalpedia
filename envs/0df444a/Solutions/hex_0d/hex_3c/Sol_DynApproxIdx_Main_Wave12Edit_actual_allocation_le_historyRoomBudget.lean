-- Prove2me | solution 1 for DynApproxIdx.Main.Wave12Edit.actual_allocation_le_historyRoomBudget
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T02:32:16.303319+00:00
-- url     : https://prove2.me/submissions/0a82eae3-d4b7-4775-855f-b026a9358454

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_41.hex_e1.Def_DynApproxIdx_Main_HistoryRoomBudget
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit
import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice

/-!
History-room components against the separate `HistoryRoomBudget` definition.
The two exported bounds concern actual arena allocation and the whole power-one
sequence reservation.  Neither is a mission-target, RunHandler, or `top+N*A` claim.
-/

namespace DynApproxIdx.Main.Wave12Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open NativeFallbackImage (spliceBound)
open NativeLetterIngress (Edit allocated)
open NativeRawBaseEditMeaning (replacement)

lemma sound_replacement (e : Edit) (id : ℕ) : Sound orderOps (replacement e id) := by
  cases e with
  | insertion a =>
      intro x hx
      simp only [replacement, Option.mem_some_iff] at hx
      subst x
      exact Good.leaf _
  | deletion =>
      intro x hx
      simp [replacement] at hx

lemma optCount_replacement (e : Edit) (id : ℕ) :
    optCount (replacement e id) = e.newLength := by
  cases e <;> rfl

lemma spliceWords_le_spliceBound {M i id : ℕ} {T : List ℕ}
    {e : Edit} {old : Table}
    (hsound : Sound orderOps old) (hcount : optCount old = T.length)
    (hfit : T.length + e.newLength < M) :
    spliceWords old (replacement e id) i e.oldLength ≤ 1100 * (spliceBound M) ^ 2 := by
  have hbound := (native_ordered_sequence_splice.2 old (replacement e id) i e.oldLength
    hsound (sound_replacement e id)).1
  have hsum : optCount old + optCount (replacement e id) + 2 ≤ M + 2 := by
    rw [hcount, optCount_replacement]
    omega
  have hlog : Nat.log 2 (optCount old + optCount (replacement e id) + 1) + 1 ≤
      Nat.log 2 (M + 2) + 1 := by
    apply Nat.add_le_add_right
    apply Nat.log_mono_right
    omega
  have hsq := Nat.pow_le_pow_left hlog 2
  exact hbound.trans (Nat.mul_le_mul_left 1100 hsq)

lemma spliceScale_le_spliceBound {M : ℕ} {T : List ℕ} {e : Edit}
    (hfit : T.length + e.newLength < M) :
    NativeRunRejectedEdit.spliceScale T.length e.newLength ≤ spliceBound M := by
  unfold NativeRunRejectedEdit.spliceScale spliceBound
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  omega

lemma nameLog_le_historyNameBound_of_live {R U inv B top N : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hnames : L.length ≤ N) :
    SignatureArena.nameLog t ≤ historyNameBound N := by
  have hlength : L.length = optCount t := by
    simpa [OrderedNameTable.count, optCount] using hlive.model.2.2.1
  have hle : optCount t + 2 ≤ N + 2 := by omega
  exact Nat.add_le_add_right (Nat.log_mono_right (b := 2) hle) 1

lemma allocated_used_le_of_nameLog {Q : ℕ} {t : Table} {e : Edit}
    (hname : SignatureArena.nameLog t ≤ Q) :
    allocated t e + NativeRawBaseReplacement.used e ≤ 1120 * Q ^ 2 + 13 := by
  cases e with
  | insertion a =>
      simp only [allocated, NativeRawBaseReplacement.used, Edit.newLength]
      exact Nat.add_le_add (Nat.mul_le_mul_left 1120 (Nat.pow_le_pow_left hname 2))
        (by norm_num)
  | deletion => simp [allocated, NativeRawBaseReplacement.used, Edit.newLength]

lemma allocated_used_le_history_part {N : ℕ} {R U inv B top : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hnames : L.length ≤ N) :
    allocated t e + NativeRawBaseReplacement.used e ≤
      1120 * (historyNameBound N) ^ 2 + 13 :=
  allocated_used_le_of_nameLog (nameLog_le_historyNameBound_of_live hlive hnames)

/-- Both actual arena bounds follow from the live model, text fit, and the
history-indexed dictionary bound.  The second conclusion is uniform in `id`. -/
theorem actual_allocation_le_historyRoomBudget {M N R U inv B top i : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hnames : L.length ≤ N)
    (hfit : T.length + e.newLength < M) :
    allocated t e + NativeRawBaseReplacement.used e +
        1100 * (NativeRunRejectedEdit.spliceScale T.length e.newLength) ^ 2 ≤
      historyRoomBudget M N ∧
    ∀ id : ℕ, allocated t e + NativeRawBaseReplacement.used e +
        spliceWords old (replacement e id) i e.oldLength ≤ historyRoomBudget M N := by
  have ha := allocated_used_le_history_part (e := e) hlive hnames
  have hscale := spliceScale_le_spliceBound hfit
  have hsq := Nat.mul_le_mul_left 1100 (Nat.pow_le_pow_left hscale 2)
  have hsplice (id : ℕ) : spliceWords old (replacement e id) i e.oldLength ≤
      1100 * (spliceBound M) ^ 2 :=
    spliceWords_le_spliceBound (M := M) (i := i) (id := id)
      hlive.sound.1 hlive.sound.2 hfit
  unfold historyRoomBudget
  constructor
  · omega
  · intro id
    have hs := hsplice id
    omega

end DynApproxIdx.Main.Wave12Edit

#print axioms DynApproxIdx.Main.Wave12Edit.actual_allocation_le_historyRoomBudget
#print sorries DynApproxIdx.Main.Wave12Edit.actual_allocation_le_historyRoomBudget

namespace DynApproxIdx.Main.Wave12Counting.Arithmetic

open DynBrooks
open FixedScaleController (arenaSize)
open NativeFallbackImage (spliceBound)
open Wave12Counting
open Wave12Edit (historyNameBound historyRoomBudget)

lemma foldl_max_le_of_forall : ∀ (l : List ℕ) (a b : ℕ),
    a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], a, b, ha, _ => by simpa using ha
  | x :: xs, a, b, ha, h => by
      apply foldl_max_le_of_forall xs (max a x) b
      · exact max_le ha (h x (by simp))
      · intro y hy
        exact h y (by simp [hy])

lemma nat_le_two_pow : ∀ k : ℕ, k ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := nat_le_two_pow k
      have hp : 0 < 2 ^ k := pow_pos (by omega) _
      rw [pow_succ]
      omega

lemma op_apply_length_le (o : Op) (T : List ℕ) : (o.apply T).length ≤ T.length + 1 := by
  cases o with
  | ins p x =>
      have hlength : (T.take p).length + (T.drop p).length = T.length := by
        rw [← List.length_append, List.take_append_drop]
      simp only [Op.apply, List.length_append, List.length_cons]
      omega
  | del p => exact (List.length_eraseIdx_le T p).trans (Nat.le_add_right _ _)
  | qry κ P => simp [Op.apply]

lemma apply_textAt_succ_local {σ : List Op} {i : ℕ} {o : Op} (hop : σ[i]? = some o) :
    o.apply (textAt σ i) = textAt σ (i + 1) := by
  rw [textAt, textAt, List.take_add_one, hop]
  simp

lemma textAt_length_le_index (σ : List Op) (i : ℕ) : (textAt σ i).length ≤ i := by
  induction i with
  | zero => simp [textAt]
  | succ i ih =>
      by_cases hi : i < σ.length
      · have hop : σ[i]? = some σ[i] := List.getElem?_eq_getElem hi
        have hnext := apply_textAt_succ_local hop
        rw [← hnext]
        exact (op_apply_length_le _ _).trans (by omega)
      · have hlen : σ.length ≤ i := Nat.le_of_not_gt hi
        have htake : σ.take (i + 1) = σ.take i := by
          rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)),
            List.take_of_length_le hlen]
        simpa only [textAt, htake] using ih.trans (Nat.le_succ i)

lemma textAt_length_le_three_mul {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) (i : ℕ)
    (hi : i ≤ σ.length) : (textAt σ i).length ≤ 3 * s := by
  by_cases his : i < s
  · exact (textAt_length_le_index σ i).trans (by omega)
  · have hn := hσ.2.2.2.2 i (Nat.le_of_not_gt his) hi
    exact (Nat.le_max_left (textAt σ i).length (2 ^ k)).trans hn.2

lemma maxLen_le_three_mul {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    maxLen k σ ≤ 3 * s := by
  have hs : 2 ^ k ≤ s := hσ.2.1
  have hseed : 2 ^ k ≤ 3 * s := by omega
  have hbound : ∀ j ∈ List.range (σ.length + 1), (textAt σ j).length ≤ 3 * s := by
    intro j hj
    simp only [List.mem_range] at hj
    exact textAt_length_le_three_mul hσ j (by omega)
  have hfold : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b := by
    intro l
    induction l with
    | nil => intro a b ha _; simpa using ha
    | cons x xs ih =>
        intro a b ha h
        exact ih (max a x) b (max_le ha (h x (by simp))) (fun y hy => h y (by simp [hy]))
  have := hfold ((List.range (σ.length + 1)).map (fun j => (textAt σ j).length)) (2 ^ k) (3 * s)
    hseed
    (by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact hbound j hj)
  simpa only [maxLen] using this

lemma logb_two_pow_mul (a s : ℕ) (hs : 0 < s) :
    Real.logb 2 ((2 : ℝ) ^ a * s) = a + Real.logb 2 s := by
  rw [Real.logb_mul (by positivity) (by exact_mod_cast hs.ne'), Real.logb_pow]
  norm_num

lemma natLog_le_add_logb_of_le_pow_mul {a n s : ℕ} (hs : 0 < s)
    (h : n ≤ 2 ^ a * s) :
    (Nat.log 2 n : ℝ) ≤ a + Real.logb 2 s := by
  have hL : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  by_cases hn : n = 0
  · simp [hn]
    positivity
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hreal : (n : ℝ) ≤ (2 : ℝ) ^ a * s := by exact_mod_cast h
    calc
      (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb _ _
      _ ≤ Real.logb 2 ((2 : ℝ) ^ a * s) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hnpos) hreal
      _ = a + Real.logb 2 s := logb_two_pow_mul a s hs

lemma windowBound_le {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    windowBound k σ ≤ 4 * s + 2 := by
  have hm := maxLen_le_three_mul hσ
  have hk : k ≤ s := (nat_le_two_pow k).trans hσ.2.1
  unfold windowBound
  omega

lemma power_one_arena_eq (s : ℕ) :
    arenaSize 0 1 s = (256 + 960 * s) * (s + 3) := by simp [arenaSize]

lemma spliceBound_window_le {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    (spliceBound (windowBound k σ) : ℝ) ≤ 4 + Real.logb 2 s := by
  have hs : 0 < s := by
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    have hs' := hσ.2.1
    omega
  have hM := windowBound_le hσ
  have hpow : windowBound k σ + 2 ≤ 2 ^ 3 * s := by
    norm_num
    omega
  have hlog := natLog_le_add_logb_of_le_pow_mul (a := 3) hs hpow
  unfold spliceBound
  push_cast
  norm_num at hlog ⊢
  linarith

lemma clog_le_log_add_one (s : ℕ) (hs : 0 < s) :
    Nat.clog 2 s ≤ Nat.log 2 s + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact Nat.le_of_lt (by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) s)

lemma clog_real_le {s : ℕ} (hs : 0 < s) :
    (Nat.clog 2 s : ℝ) ≤ Real.logb 2 s + 1 := by
  have hc := clog_le_log_add_one s hs
  calc
    (Nat.clog 2 s : ℝ) ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (Nat.log 2 s : ℝ) + 1 := by norm_num
    _ ≤ Real.logb 2 s + 1 := by
      have h : (Nat.log 2 s : ℝ) ≤ Real.logb 2 s := Real.natLog_le_logb _ _
      linarith

lemma logb_le_clog_real {s : ℕ} (hs : 0 < s) :
    Real.logb 2 s ≤ (Nat.clog 2 s : ℝ) := by
  have hp : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide : 1 < 2) s
  have hreal : (s : ℝ) ≤ ((2 ^ Nat.clog 2 s : ℕ) : ℝ) := by exact_mod_cast hp
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by exact_mod_cast hs) hreal
  simpa [Real.logb_pow] using h

lemma logb_le_log_succ_real {s : ℕ} (hs : 0 < s) :
    Real.logb 2 s ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
  calc
    Real.logb 2 s ≤ (Nat.clog 2 s : ℝ) := logb_le_clog_real hs
    _ ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast clog_le_log_add_one s hs

lemma historyNameBound_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (historyNameBound σ.length : ℝ) ≤ 4 + Real.logb 2 s := by
  have hs : 0 < s := by
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    have hs' := hσ.2.1
    omega
  have hN : σ.length + 2 ≤ 2 ^ 3 * s := by
    have hlen := hσ.2.2.1
    norm_num
    omega
  have hlog := natLog_le_add_logb_of_le_pow_mul (a := 3) hs hN
  unfold historyNameBound
  push_cast
  norm_num at hlog ⊢
  linarith

lemma historyRoomBudget_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
      2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 := by
  have hb := spliceBound_window_le (k := k) hσ
  have hn := historyNameBound_real_le (k := k) (σ := σ) hk hσ
  have hM := windowBound_le hσ
  have hMR : (windowBound k σ : ℝ) ≤ 4 * (s : ℝ) + 2 := by exact_mod_cast hM
  calc
    (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
        1100 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 +
          1120 * (4 + Real.logb 2 s) ^ 2 := by
      unfold historyRoomBudget
      push_cast
      gcongr
    _ = 2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 := by ring

lemma quad_ten_add_nine_le_six_pow (q : ℕ) (hq : 3 ≤ q) :
    q ^ 2 + 10 * q + 9 ≤ 6 * 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have hqpow : q ≤ 2 ^ q := nat_le_two_pow q
    have hfour : 4 ≤ 2 ^ q := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have ih' := Nat.mul_le_mul_left 2 ih
    have hqnon : 0 ≤ q ^ 2 + 8 * q := Nat.zero_le _
    rw [show 2 ^ (q + 1) = 2 ^ q * 2 by exact pow_succ 2 q]
    nlinarith

lemma logb_three_le_five_thirds : Real.logb 2 3 ≤ (5 : ℝ) / 3 := by
  have hpow : (3 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 ^ 3) hpow
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num [Real.logb_self_eq_one] at h ⊢
  linarith

lemma logb_five_le_five_halves : Real.logb 2 5 ≤ (5 : ℝ) / 2 := by
  have hpow : (5 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 5 ^ 2) hpow
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num [Real.logb_self_eq_one] at h ⊢
  linarith

lemma log_poly_le_six_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    (Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s ≤ 6 * (s : ℝ) := by
  by_cases hsmall : s < 6
  · interval_cases s
    · norm_num [Real.logb_self_eq_one]
    · have h := logb_three_le_five_thirds
      have h0 : 0 ≤ Real.logb 2 (3 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
      norm_num only [Nat.cast_ofNat] at h h0 ⊢
      nlinarith
    · have h : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
        norm_num [Real.logb_self_eq_one]
      norm_num only [Nat.cast_ofNat] at h ⊢
      rw [h]
      norm_num
    · have h := logb_five_le_five_halves
      have h0 : 0 ≤ Real.logb 2 (5 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
      norm_num only [Nat.cast_ofNat] at h h0 ⊢
      nlinarith
  · have hs6 : 6 ≤ s := by omega
    have hs0 : 0 < s := by omega
    let q := Nat.log 2 s
    have hL : Real.logb 2 s ≤ ((q + 1 : ℕ) : ℝ) := logb_le_log_succ_real hs0
    have hL0 : 0 ≤ Real.logb 2 s :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hs0)
    have hP : (Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s ≤
        (((q + 1 : ℕ) : ℝ)) ^ 2 + 8 * ((q + 1 : ℕ) : ℝ) := by gcongr
    have hmono := Nat.log_mono_right (b := 2) (show 4 ≤ s by omega)
    have heval : Nat.log 2 4 = 2 := by decide
    have hq2 : 2 ≤ q := by dsimp [q]; omega
    by_cases hq : q = 2
    · rw [hq] at hP
      norm_num at hP
      have hs6R : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
      nlinarith
    · have hq3 : 3 ≤ q := by omega
      have hpows : 2 ^ q ≤ s := Nat.pow_log_le_self 2 hs0.ne'
      have hqpow := quad_ten_add_nine_le_six_pow q hq3
      have hR : (((q + 1 : ℕ) : ℝ)) ^ 2 + 8 * ((q + 1 : ℕ) : ℝ) ≤
          6 * (s : ℝ) := by
        have hqpowR : ((q ^ 2 + 10 * q + 9 : ℕ) : ℝ) ≤
            ((6 * 2 ^ q : ℕ) : ℝ) := by exact_mod_cast hqpow
        have hsR : ((6 * 2 ^ q : ℕ) : ℝ) ≤ 6 * (s : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 6 hpows
        push_cast at hqpowR hsR ⊢
        nlinarith
      exact hP.trans hR

lemma power_one_four_mul_historyRoom_real {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hB := historyRoomBudget_real_le (k := k) (σ := σ) hk hσ
  have hP := log_poly_le_six_of_two_le hs2
  rw [power_one_arena_eq]
  change ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
    ((68 * ((256 + 960 * s) * (s + 3)) : ℕ) : ℝ)
  push_cast
  calc
    4 * (s : ℝ) * (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
        4 * (s : ℝ) * (2220 * (4 + Real.logb 2 s) ^ 2 +
          8 * (4 * (s : ℝ) + 2) + 64) := by gcongr
    _ = 8880 * (s : ℝ) * (16 + ((Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by ring
    _ ≤ 8880 * (s : ℝ) * (16 + 6 * (s : ℝ)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 8880 * (s : ℝ) by positivity)
      nlinarith
    _ ≤ 68 * ((256 + 960 * (s : ℝ)) * ((s : ℝ) + 3)) := by
      nlinarith [sq_nonneg (s : ℝ)]

/-- The power-one arena reserves the entire history-aware room budget. -/
theorem sequence_historyRoomBudget_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) := by
  have hfour := power_one_four_mul_historyRoom_real (k := k) (σ := σ) hk hσ
  have hN : σ.length ≤ 4 * s := hσ.2.2.1
  have hmul : σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.mul_le_mul_right _ hN
  have hreal : ((σ.length * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
    calc
      ((σ.length * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
          ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) := by
        exact_mod_cast hmul
      _ ≤ (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := hfour
  exact_mod_cast hreal

end DynApproxIdx.Main.Wave12Counting.Arithmetic

#print axioms DynApproxIdx.Main.Wave12Counting.Arithmetic.sequence_historyRoomBudget_le_width
#print sorries DynApproxIdx.Main.Wave12Counting.Arithmetic.sequence_historyRoomBudget_le_width

namespace DynApproxIdx.Main.HistoryRoomRegression

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open NumericParsePass
open FixedScaleController (header directory arenaSize)
open NativeRejectedHardQuery (flagCell)
open NativeRejectedLive (Live)
open NativeEnterRejectedMode (width middle descriptor pattern snapshot scratch config)
open NativeLetterIngress (Edit allocated rootAt highAt entries inverseAt)
open NativeRawBaseEditMeaning (replacement)
open NativePatchRelay (widthPlane)
open NativeNumericFormation (wordsAt)
open Wave12Counting Wave12Edit

set_option maxHeartbeats 1600000

def dictionary : Table := some (tip orderOps (.letter 0, 0))

/-- A two-entry raw text table. Duplicate entries are intentional: both letters
refer to the same dictionary name. -/
def textTable : Table := some (pair orderOps
  (tip orderOps (.letter 0, 0)) (tip orderOps (.letter 0, 0)))

/-- Every nonzero native word in a concrete two-letter live state. All native
layout constants are below 18455; the direct-text cells contain zero. -/
def cells : List (ℕ × ℕ) :=
  [(128, 1), (130, 2), (131, 2), (135, 256), (136, 187), (137, 161), (138, 3),
   (141, 17942), (142, 18198), (143, 18454), (144, 174),
   (145, 17686), (146, 17408), (147, 17672), (148, 17680),
   (160, 174), (168, 1), (173, 1),
   (174, 1), (175, 1), (179, 161), (180, 161),
   (181, 2), (185, 1), (186, 2), (17408, 1)]

lemma lookup_getD_le (xs : List (ℕ × ℕ)) (bound : ℕ)
    (hbound : ∀ p ∈ xs, p.2 ≤ bound) (j : ℕ) : (xs.lookup j).getD 0 ≤ bound := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
      simp only [List.lookup]
      split
      · simpa using hbound p (by simp)
      · apply ih
        intro q hq
        exact hbound q (by simp [hq])

lemma lookup_getD_eq_zero_of_keys_lt (xs : List (ℕ × ℕ)) (bound j : ℕ)
    (hbound : ∀ p ∈ xs, p.1 < bound) (hj : bound ≤ j) : (xs.lookup j).getD 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      simp only [List.lookup]
      split
      · rename_i heq
        have h := hbound p (by simp)
        simp only [beq_iff_eq] at heq
        subst j
        exfalso
        omega
      · apply ih
        intro q hq
        exact hbound q (by simp [hq])

def natMem (j : ℕ) : ℕ := (cells.lookup j).getD 0
def goodState : NatState := ⟨natMem, [], []⟩

lemma natMem_le (j : ℕ) : natMem j ≤ 18454 := by
  exact lookup_getD_le cells 18454 (by decide) j

lemma natMem_eq_zero_of_large {j : ℕ} (hj : 18455 ≤ j) : natMem j = 0 := by
  exact lookup_getD_eq_zero_of_keys_lt cells 18455 j (by decide) hj

lemma natMem_lt (j : ℕ) : natMem j < 2 ^ 16 := by
  have h := natMem_le j
  omega

lemma dictionary_models : models dictionary [.letter 0] := by
  refine ⟨?_, by simp, by rfl, ?_⟩
  · refine ⟨?_, by simp [dictionary, sorted, flatten, tip, Tree.contents], ?_⟩
    · intro t ht
      simp [dictionary] at ht
      subst t
      exact Good.leaf (OrderedNameTable.Key.letter 0, 0)
    · simp [dictionary, OrderedNameTable.Names, flatten, tip, Tree.contents,
      OrderedNameTable.count, Tree.count]
  · intro e he
    simp [dictionary, flatten, tip, Tree.contents] at he
    subst e
    exact ⟨ParseSymbol.letter 0, by simp, by simp [decode]⟩

lemma dictionary_root :
    rootAt 3 (cap 2) 187 (goodState.put flagCell 1) 161 (dictionary.map encode) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · norm_num [NativeOrderedLookup.below, NativeOrderedLookup.parts, cap]

lemma text_root :
    rootAt 3 (cap 2) 187 (goodState.put flagCell 1) 174 (textTable.map encode) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · exact ⟨dictionary_root, dictionary_root⟩

lemma dictionary_high : highAt (goodState.put flagCell 1) 161 (dictionary.map encode) := by
  rw [show dictionary.map encode = some (.tip (OrderedNameTable.Key.letter 0) 0) from rfl]
  intro j hj
  change j ∈ ({161} : Finset ℕ) at hj
  simp at hj
  omega

lemma text_high : highAt (goodState.put flagCell 1) 174 (textTable.map encode) := by
  rw [show textTable.map encode = some (.fork 2
    (.tip (OrderedNameTable.Key.letter 0) 0) (.tip (OrderedNameTable.Key.letter 0) 0)) from rfl]
  intro j hj
  change j ∈ insert 174 ({161} ∪ {161} : Finset ℕ) at hj
  simp at hj
  omega

lemma text_sound : Sound orderOps textTable := by
  intro t ht
  simp [textTable] at ht
  subst t
  exact Good.two (Good.leaf _) (Good.leaf _)

lemma text_spells :
    spells [.letter 0] ((entries (textTable.map encode)).map Prod.snd)
      ([0, 0].map ParseSymbol.letter) := by
  change List.Forall₂ (fun i a => [ParseSymbol.letter 0][i]? = some a)
    [0, 0] [ParseSymbol.letter 0, ParseSymbol.letter 0]
  exact .cons (by rfl) (.cons (by rfl) .nil)

lemma sampleLive : Live (cap 2) 256 17686 3 187 dictionary [.letter 0]
    textTable [0, 0] (goodState.put flagCell 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨dictionary_root, dictionary_high⟩,
    dictionary_models, ⟨text_root, text_high⟩, ⟨text_sound, rfl⟩,
    text_spells, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num [descriptor, scratch, cap]⟩
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · intro i hi
    norm_num [config] at hi
    interval_cases i <;> rfl
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro id a ha
    simp only [List.getElem?_singleton] at ha
    split at ha <;> simp_all
    subst_vars
    rfl
  · intro i x hx
    simp only [List.getElem?_singleton] at hx
    split at hx <;> simp_all [width]
    subst x
    rfl
  · norm_num [cap]

/-- A two-edit/read workload with nonempty text and a genuinely residual query. -/
def probeSeq : List Op := [.ins 0 0, .ins 1 0, .qry .oneH [1, 1]]

lemma probeSeq_restricted : RestrictedSeq 1 2 probeSeq := by
  refine ⟨?_, by norm_num, by norm_num [probeSeq], ?_, ?_⟩
  · norm_num [probeSeq, ValidSeq, ValidFrom, Op.Valid, Op.apply]
    simp
  · intro i hi
    norm_num [probeSeq] at hi
    interval_cases i <;> simp [probeSeq]
  · intro i hi hilength
    dsimp only
    norm_num [probeSeq] at hilength
    interval_cases i <;> norm_num [probeSeq, textAt, Op.apply]

/-- The universal allocation theorem is inhabited at a two-letter live state. -/
theorem probe_actual_allocation_le_historyRoomBudget :
    allocated dictionary (NativeLetterIngress.Edit.insertion 0) + NativeRawBaseReplacement.used (NativeLetterIngress.Edit.insertion 0) +
        1100 * (NativeRunRejectedEdit.spliceScale [0, 0].length
          (NativeLetterIngress.Edit.insertion 0).newLength) ^ 2 ≤ historyRoomBudget 4 2 ∧
    ∀ id : ℕ, allocated dictionary (NativeLetterIngress.Edit.insertion 0) +
        NativeRawBaseReplacement.used (NativeLetterIngress.Edit.insertion 0) +
        spliceWords textTable (replacement (NativeLetterIngress.Edit.insertion 0) id) 0
          (NativeLetterIngress.Edit.insertion 0).oldLength ≤ historyRoomBudget 4 2 :=
  Wave12Edit.actual_allocation_le_historyRoomBudget
    (M := 4) (N := 2) (R := cap 2) (U := 256) (inv := 17686)
    (B := 3) (top := 187) (i := 0) (t := dictionary) (old := textTable)
    (L := [.letter 0]) (T := [0, 0]) (e := NativeLetterIngress.Edit.insertion 0)
    (s := goodState.put flagCell 1)
    sampleLive (by simp) (by decide)

/-- The same nontrivial restricted sequence discharges the arena-bound premise. -/
theorem probe_sequence_historyRoomBudget_le_width :
    probeSeq.length * historyRoomBudget (windowBound 1 probeSeq) probeSeq.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 2) :=
  Wave12Counting.Arithmetic.sequence_historyRoomBudget_le_width
    (k := 1) (s := 2) (σ := probeSeq) (by omega) probeSeq_restricted

end DynApproxIdx.Main.HistoryRoomRegression

#print axioms DynApproxIdx.Main.HistoryRoomRegression.sampleLive
#print sorries DynApproxIdx.Main.HistoryRoomRegression.sampleLive
#print axioms DynApproxIdx.Main.HistoryRoomRegression.probe_actual_allocation_le_historyRoomBudget
#print sorries DynApproxIdx.Main.HistoryRoomRegression.probe_actual_allocation_le_historyRoomBudget
#print axioms DynApproxIdx.Main.HistoryRoomRegression.probe_sequence_historyRoomBudget_le_width
#print sorries DynApproxIdx.Main.HistoryRoomRegression.probe_sequence_historyRoomBudget_le_width

open DynApproxIdx.Main
open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open NativeFallbackImage (spliceBound)
open NativeLetterIngress (Edit allocated)
open NativeRawBaseEditMeaning (replacement)

/-- The target statement, as published on the platform. -/
theorem solution {M N R U inv B top i : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hnames : L.length ≤ N)
    (hfit : T.length + e.newLength < M) :
    allocated t e + NativeRawBaseReplacement.used e +
        1100 * (NativeRunRejectedEdit.spliceScale T.length e.newLength) ^ 2 ≤
      Wave12Edit.historyRoomBudget M N ∧
    ∀ id : ℕ, allocated t e + NativeRawBaseReplacement.used e +
        spliceWords old (replacement e id) i e.oldLength ≤
      Wave12Edit.historyRoomBudget M N :=
  Wave12Edit.actual_allocation_le_historyRoomBudget hlive hnames hfit
