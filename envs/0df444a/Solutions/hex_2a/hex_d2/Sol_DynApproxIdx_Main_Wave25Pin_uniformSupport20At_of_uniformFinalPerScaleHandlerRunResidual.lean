-- Prove2me | solution 1 for DynApproxIdx.Main.Wave25Pin.uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T17:14:48.274462+00:00
-- url     : https://prove2.me/submissions/dc9beb4f-3219-41f7-959d-33eb428c8de0

import Definitions.hex_94.hex_5d.Def_DynApproxIdx_Main_D02Assembly18At
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_ff.hex_59.Thm_DynApproxIdx_Main_SplitLedgerPersistence_uniformImage_persistent
import Theorems.hex_85.hex_60.Thm_DynApproxIdx_Main_Wave17Counting_arithmetic17_static
import Mathlib.Util.PrintSorries
import Definitions.hex_e0.hex_b5.Def_DynApproxIdx_Main_D02Assembly19At
import Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At

/-!
# D02 at the pinned image — the 20 layer (wave 26, m3)

The mission target `DynApproxIdx.Main.fixed_scale_native_edit_and_query_handlers :
NativeFixedScaleHandlers.UniformSupport` is implied by the two native run contracts at
`c = 2`, `e = 4`, `levels = 0`, `power = 1`, `K = max C₀ 10^24` and the assembly image
`finalUniformImage19` (Proved platform node `e629e446`).

Wave 25 machine-checked that the E19 body certificates are inhabited only at a **pinned**
image: `Live.cursor` makes every `ActualBodiesAt19` entail
`(v.mem (header + 7)).toNat = arenaSize 0 1 s` (`pin_of_actualBodies19`), while the image
only existentially quantifies that word.  This file therefore states the residual at the
pinned image — that is the "20 layer" — and re-proves the closing reduction there.

Everything up to the marker `## The 20 layer` is the accepted wave-24 submission
`results/submit/SolD02Assembly19At.lean` verbatim (its flattened platform lemmas
`finalUniformImage19_{initialized,persistent}`, `dispatchSupport_finalUniformImage19`,
`arithmetic19_static`, `realizes_of_scaleSupport`) with its top-level `solution` renamed
`solution19top`, because a flattened submission may import only `Definitions` and Proved
`Theorems` modules and the 20 layer needs all of that material at the same image.  It is
included verbatim so that the file clean-rebuilds on its own; it is not new work.

New work is in namespace `DynApproxIdx.Main.Wave25Pin` (from the marker onward); the names
are deliberately distinct from `Wave24Edit.*` so that a published 20-layer definition node
can carry either set.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

/-!
## Acknowledged base material (wave 24, accepted): `SolD02Assembly19At.lean`

D02 at the corrected clock exponent `e = 4` and counting constant
`K = max C₀ 10^24`.

The first part is the verified exponent-three submission
`SolD02Assembly17At.lean` unchanged, except that its `solution` is renamed
`solution17`.  The second part is the exponent-four layer: the three
`ScaleArithmetic` conjuncts and the `allocation17` space bound at the enlarged
constant, the unchanged image, and the closing reduction
`UniformFinalPerScaleHandlerRunResidual18At → UniformSupport`.

This is a reduction from the two native run contracts at `e = 4`; it does not
discharge them and does not claim the mission target.
-/

/-!
D02 at E17 and at the width required by the fallback body.  The generic
reachable-image argument is flattened from the accepted static publication.
The only numerical theorem imported is the Proved `arithmetic17_static`.
This is a reduction from the two native run contracts, not the mission target.
-/

/-!
Publication flattening for the reachable split-ledger image.

Only platform `Definitions` and `Theorems` modules are imported.  The six
 discarded alternative-image/raw-run modules in the original import closure
 (`RichInvariant`, `StagedRich`, `RichRepaired`, `TextInvariant`,
 `DispatchSupport`, and `EditRun`) are not in this dependency graph.  The
 declarations below are the exact frame, cell, arithmetic, initialization,
 persistence and dispatch lemmas used by the final reachable image.

The exported `solution` packages persistence with the final dispatcher bound.
 It does not claim an edit/query RunHandler or the mission target.
-/

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open NativeNumericFormation (Pass)
open FixedScaleController (directory levels arenaSize firstSource)
open RangeTree.RAM (cap)

def alternatingOps (j : ℕ) : FragmentPass := if j % 2 = 0 then .runs else .half ∅

@[simp] theorem alternatingOps_kind (j : ℕ) :
    NativeParseInfo.kind (alternatingOps j) = if j % 2 = 0 then .runs else .pairs := by
  unfold alternatingOps
  split <;> rfl

theorem clog_two_le_self (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.le_of_lt Nat.lt_two_pow_self)

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.NativeFixedScaleQuery

/-- Elementary two-sided bounds for a fold by `max`, flattened from the only
first-phase helper used by the capacity proof. -/
lemma foldl_max_bounds : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => by simp
  | y :: ys, a => by
      have h := foldl_max_bounds ys (max a y)
      refine ⟨le_trans (Nat.le_max_left _ _) h.1, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 x hx

end DynApproxIdx.Main.NativeFixedScaleQuery


/- Pruned from results/submit/SolHistorySequence.lean, lines 122-445. -/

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

namespace DynApproxIdx.Main.Wave14Counting

open DynBrooks
open FixedScaleController (arenaSize firstSource)
open FixedScaleInterface
open NativeFallbackImage (spliceBound)
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave12Edit (historyNameBound historyRoomBudget)


/- Pruned from .ultramath/smxmks5gs/m1/CountingArithmeticFinal.lean, lines 133-204. -/

lemma firstSource_zero_le (s : ℕ) : firstSource 0 s ≤ 192 + 480 * s := by
  have hc := NativeGoodHandlerCoreGlue.clog_two_le_self s
  rw [show firstSource 0 s =
    160 + 5 * (2 * (3 * ((0 + 16) * Nat.clog 2 s))) + 32 by rfl]
  nlinarith

/-- The power-one arena funds both the actual initial cursor and the whole
sequence's history-aware room allowance. -/
lemma firstSource_add_four_mul_historyRoom_real {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ((firstSource 0 s + 4 * s *
      historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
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
  have hsource := firstSource_zero_le s
  have hsourceR : (firstSource 0 s : ℝ) ≤ 192 + 480 * (s : ℝ) := by
    exact_mod_cast hsource
  rw [power_one_arena_eq]
  change ((firstSource 0 s + 4 * s *
    historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
    ((68 * ((256 + 960 * s) * (s + 3)) : ℕ) : ℝ)
  push_cast
  calc
    (firstSource 0 s : ℝ) + 4 * (s : ℝ) *
        (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
      (192 + 480 * (s : ℝ)) + 4 * (s : ℝ) *
        (2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64) := by
      gcongr
    _ = 192 + 480 * (s : ℝ) +
        8880 * (s : ℝ) * (16 + ((Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by ring
    _ ≤ 192 + 480 * (s : ℝ) + 8880 * (s : ℝ) * (16 + 6 * (s : ℝ)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 8880 * (s : ℝ) by positivity)
      nlinarith
    _ ≤ 68 * ((256 + 960 * (s : ℝ)) * ((s : ℝ) + 3)) := by
      nlinarith [sq_nonneg (s : ℝ)]

/-- Full reachable arena certificate at the actual initial cursor. -/
theorem firstSource_add_sequence_historyRoomBudget_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    firstSource 0 s + σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) := by
  have hfour := firstSource_add_four_mul_historyRoom_real (k := k) (σ := σ) hk hσ
  have hN : σ.length ≤ 4 * s := hσ.2.2.1
  have hmul : σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.mul_le_mul_right _ hN
  have hnat : firstSource 0 s + σ.length *
      historyRoomBudget (windowBound k σ) σ.length ≤
      firstSource 0 s + 4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.add_le_add_left hmul _
  have hreal : ((firstSource 0 s + σ.length *
      historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
    calc
      ((firstSource 0 s + σ.length *
        historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
          ((firstSource 0 s + 4 * s *
            historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) := by
        exact_mod_cast hnat
      _ ≤ (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := hfour
  exact_mod_cast hreal

end DynApproxIdx.Main.Wave14Counting

namespace DynApproxIdx.Main.DispatchBound

open DynBrooks
open FixedScaleDispatch (overhead)
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (editHistory Image Invariant)
open NativeFallbackImage (windows)
open NativeFallbackLedger (FallbackAt counted)
open NativeGoodHandlerCoreGlue (alternatingOps)
open NativeRejectedHardQuery (flagCell)


/- Pruned from results/swarm/DispatchSupport.lean, lines 82-137. -/

theorem leReal_mono {x y : ℕ∞} {space : ℝ} (hxy : x ≤ y) (hy : LeReal y space) :
    LeReal x space := by
  rcases hy with ⟨m, hym, hm⟩
  rw [hym] at hxy
  rcases ENat.le_natCast_iff.mp hxy with ⟨n, hn, hnm⟩
  refine ⟨n, hn, ?_⟩
  exact (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)).trans hm

/-- A finite interval for the two text windows and the eight-cell raw-search
workspace occurring in a fallback ledger. -/
theorem windows_card_le (U inv M : ℕ) :
    (windows U inv M).card ≤ 2 * M + 8 := by
  unfold windows
  calc
    (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M) ∪
        NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card
      ≤ (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card :=
      Finset.card_union_le _ _
    _ ≤ ((Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M)).card +
        (Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card) +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * M + 8 := by
      simp [NativeRawSearchSpace.workspace]
      omega

/-- The complement of the ledger's counted set consists of the 128 registers,
the operation counter, and the two windows plus the eight-cell workspace. -/
theorem counted_compl (U inv M : ℕ) :
    (counted U inv M)ᶜ =
      (((Finset.range 128 ∪ {header + 2}) ∪ windows U inv M : Finset ℕ) : Set ℕ) := by
  ext j
  simp only [NativeFallbackLedger.counted, Set.mem_compl_iff, Set.mem_setOf_eq,
    Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
    not_and, Classical.not_not]
  constructor
  · intro h
    by_cases hj : j = header + 2
    · exact Or.inl (Or.inr hj)
    by_cases h128 : j < 128
    · exact Or.inl (Or.inl h128)
    · exact Or.inr (h (Nat.le_of_not_gt h128) hj)
  · intro h hge hne
    rcases h with (hlt | heq) | hw
    · exact (Nat.not_le_of_lt hlt hge).elim
    · exact (hne heq).elim
    · exact hw


/- Pruned from results/swarm/DispatchSupport.lean, lines 180-192. -/

theorem nonzeroCells_le_update_flag {w : ℕ} (m : ℕ → BitVec w)
    (hzero : m flagCell = 0) :
    {a | m a ≠ 0}.encard ≤
      {a | Function.update m flagCell 1 a ≠ 0}.encard := by
  apply Set.encard_le_encard
  intro a ha
  change m a ≠ 0 at ha
  change Function.update m flagCell 1 a ≠ 0
  by_cases haf : a = flagCell
  · subst a
    simp [hzero] at ha
  · simpa [Function.update_of_ne haf] using ha


/- Pruned from results/swarm/DispatchSupport.lean, lines 248-253. -/

theorem editHistory_length_le (σ : List Op) (i : ℕ) :
    (editHistory σ i).length ≤ σ.length := by
  calc
    (editHistory σ i).length ≤ (σ.take i).length := List.length_filter_le _ _
    _ = min i σ.length := by simp
    _ ≤ σ.length := min_le_right _ _

end DynApproxIdx.Main.DispatchBound

namespace DynApproxIdx.Main.Wave6Cells

open DynBrooks
open FixedScaleController (header directory)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open FixedScaleInterface


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 23-36. -/

theorem frameCells_eq_of_frame {w : ℕ} {a b : ℕ → BitVec w}
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    cellsIn b frameRegion = cellsIn a frameRegion := by
  apply DynApproxIdx.Main.native_count_cells_by_frame.2.2.1
  intro j hj
  exact hframe j hj.1 hj.2

theorem frameCellBound_stable {w : ℕ} (B : ℕ) :
    Stable (fun (_es : List Op) (_ts : List ℕ) (_coins : ℕ) (m : ℕ → BitVec w) =>
      FrameCellBound B m) := by
  intro es ts coins a b h hframe
  unfold FrameCellBound at h ⊢
  rw [frameCells_eq_of_frame hframe]
  exact h


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 44-83. -/

theorem frameRegion_compl :
    frameRegionᶜ =
      (((Finset.range 128 ∪ {header + 2}) : Finset ℕ) : Set ℕ) := by
  ext a
  simp only [frameRegion, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_coe,
    Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_and,
    Classical.not_not]
  constructor
  · intro h
    by_cases h128 : a < 128
    · exact Or.inl h128
    · exact Or.inr (h (Nat.le_of_not_gt h128))
  · intro h h128
    rcases h with hlt | heq
    · exact (Nat.not_le_of_lt hlt h128).elim
    · exact heq

/-- The complete nonzero-cell count is the frame-independent count plus at
most 129 controller cells. -/
theorem encard_le_of_frameCellBound {w : ℕ} {B : ℕ} {m : ℕ → BitVec w}
    (h : FrameCellBound B m) :
    {a | m a ≠ 0}.encard ≤ ((B + 129 : ℕ) : ℕ∞) := by
  let S : Finset ℕ := Finset.range 128 ∪ {header + 2}
  have hcompl : frameRegionᶜ = (S : Set ℕ) := frameRegion_compl
  have houtside : cellsIn m frameRegionᶜ ≤ ((129 : ℕ) : ℕ∞) := by
    calc
      cellsIn m frameRegionᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) :=
        DynApproxIdx.Main.native_count_cells_by_frame.2.2.2 w m S
      _ = ((129 : ℕ) : ℕ∞) := by simp [S, header]
  rw [DynApproxIdx.Main.native_count_cells_by_frame.2.1 w m frameRegion]
  calc
    cellsIn m frameRegion + cellsIn m frameRegionᶜ ≤
        (B : ℕ∞) + (129 : ℕ∞) := add_le_add h houtside
    _ = ((B + 129 : ℕ) : ℕ∞) := by norm_cast

theorem usedCells_le_of_frameCellBound {w : ℕ} {B : ℕ} {v : Config w}
    (h : FrameCellBound B v.mem) : usedCells v ≤ ((B + 129 : ℕ) : ℕ∞) :=
  encard_le_of_frameCellBound h


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 249-256. -/

theorem overhead_eq_640 : FixedScaleDispatch.overhead = 640 := by
  simp [FixedScaleDispatch.overhead, FixedScaleDispatch.decode,
    FixedScaleDispatch.afterTag, FixedScaleDispatch.editInput,
    FixedScaleDispatch.increment, RangeTree.RAM.Cmd.emit,
    RangeTree.RAM.testCode, RangeTree.RAM.Expr.emit,
    RangeTree.RAM.Op.emit, RangeTree.RAM.constCode,
    RangeTree.RAM.Block.size, FixedScaleController.header]


end DynApproxIdx.Main.Wave6Cells

namespace DynApproxIdx.Main.Wave12Counting

open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (header arenaSize levels directory firstSource PassRow)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackImage (windows growth editCost queryCost)
open NativeFallbackLedger (counted)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (alternatingOps initAlphabet)


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 62-70. -/

lemma top_le_inv_of_room {U inv top N n A : ℕ}
    (hscale : NativeEnterRejectedMode.descriptor U + 6 ≤ inv)
    (hroom : top + (N - n) * A ≤ NativeEnterRejectedMode.width U) : top ≤ inv := by
  have htop : top ≤ NativeEnterRejectedMode.width U :=
    (Nat.le_add_right top ((N - n) * A)).trans hroom
  simp only [NativeEnterRejectedMode.descriptor,
    NativeEnterRejectedMode.width] at hscale htop ⊢
  omega


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 144-207. -/

theorem noLetter_stable {ops : ℕ → FragmentPass}
    {arenas : Pass → NativeMeasuredSplice.Arena} {D H top U : ℕ}
    {rows : ℕ → PassRow} {xs : ℕ → Table} {dones : Pass → Finset ℕ}
    {decs : ℕ → ℕ → ParseSymbol} {names : ℕ → ParseSymbol → ℕ} {w : ℕ}
    (hU : header + 2 < U) {a b : ℕ → BitVec w}
    (h : ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state a))
    (hready : ∀ mo, highReady (minSource D H) (dones mo))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state b) := by
  apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names
    (state a) (state b) h hready
  · intro c hDc _hct
    have hD : 160 ≤ D := h.1.1.directory
    have hge : 128 ≤ c := by omega
    have hne : c ≠ header + 2 := by
      norm_num [header]
      omega
    exact congrArg BitVec.toNat (hframe c hge hne)
  · intro l hl q hq k hk
    have hav := h.1.1.levels l hl
    have ha : NativeMeasuredSplice.Enough (NativeParseLevels.arenaAt ops arenas l) := hav.1
    have hlim : (NativeParseLevels.arenaAt ops arenas l).limit = U := hav.2.2.1
    have hClim : (NativeParseLevels.arenaAt ops arenas l).limit ≤
        (NativeParseLevels.arenaAt ops arenas l).C := ha.2.2.1
    have h128 : 128 ≤ (NativeParseLevels.arenaAt ops arenas l).limit := ha.2.1
    have haddr : 128 ≤ MeasuredSpliceCompanion.base
        (NativeParseLevels.arenaAt ops arenas l).C q + k := by
      have hq' : q < (NativeParseLevels.arenaAt ops arenas l).limit := hq
      simp only [MeasuredSpliceCompanion.base]
      omega
    have hne : MeasuredSpliceCompanion.base (NativeParseLevels.arenaAt ops arenas l).C q + k ≠
        header + 2 := by
      simp only [MeasuredSpliceCompanion.base]
      norm_num [header] at hU ⊢
      omega
    exact congrArg BitVec.toNat (hframe _ haddr hne)

/-- Global-dictionary transport uses the proved reachable-record frame and
its explicit `160 ≤ p` floor. -/
theorem globalHolds_stable {dictScale B top w : ℕ} {a b : ℕ → BitVec w}
    (h : NativeGoodGlobalDictionaryImage.Holds dictScale B top (state a))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    NativeGoodGlobalDictionaryImage.Holds dictScale B top (state b) := by
  rcases h with ⟨htop, hhead, dictionary, vocabulary, hplaced, hmodel, hfloor⟩
  have hhead' : (b (header + 8)).toNat = top := by
    rw [hframe (header + 8) (by norm_num [header]) (by norm_num [header])]
    exact hhead
  have hqr : (b (header + 9)).toNat = (a (header + 9)).toNat := by
    exact congrArg BitVec.toNat
      (hframe (header + 9) (by norm_num [header]) (by norm_num [header]))
  obtain ⟨hplaced', hoptional⟩ := native_transport_signature_reachable_records.2.2
    B (cap dictScale) top B top (header + 9) (header + 9)
    (state a) (state b) dictionary hplaced le_rfl le_rfl hqr (by
      intro p hp j hj
      have hp160 := hfloor p hp
      have hge : 128 ≤ p + j := by omega
      have hne : p + j ≠ header + 2 := by
        norm_num [header]
        omega
      exact congrArg BitVec.toNat (hframe (p + j) hge hne))
  refine ⟨htop, hhead', dictionary, vocabulary, hplaced', hmodel, ?_⟩
  intro i hi
  rw [hoptional] at hi
  exact hfloor i hi


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 275-307. -/

theorem nonzeroCells_le_of_counted {w U inv M bound : ℕ} {m : ℕ → BitVec w}
    (hcells : cellsIn m (counted U inv M) ≤ (bound : ℕ∞)) :
    {a | m a ≠ 0}.encard ≤ ((bound + (2 * M + 137) : ℕ) : ℕ∞) := by
  let S : Finset ℕ := (Finset.range 128 ∪ {header + 2}) ∪ windows U inv M
  have hcompl : (counted U inv M)ᶜ = (S : Set ℕ) := DispatchBound.counted_compl U inv M
  have hScard : S.card ≤ 2 * M + 137 := by
    calc
      S.card ≤ (Finset.range 128 ∪ {header + 2}).card + (windows U inv M).card :=
        Finset.card_union_le _ _
      _ ≤ ((Finset.range 128).card + ({header + 2} : Finset ℕ).card) +
          (windows U inv M).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (128 + 1) + (2 * M + 8) := by
        have hw := DispatchBound.windows_card_le U inv M
        simp only [Finset.card_range, Finset.card_singleton]
        omega
      _ = 2 * M + 137 := by omega
  have hsplit : {a | m a ≠ 0}.encard =
      cellsIn m (counted U inv M) + cellsIn m (counted U inv M)ᶜ :=
    native_count_cells_by_frame.2.1 w m (counted U inv M)
  have houtside : cellsIn m (counted U inv M)ᶜ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by
    calc
      cellsIn m (counted U inv M)ᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) := native_count_cells_by_frame.2.2.2 w m S
      _ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by exact_mod_cast hScard
  rw [hsplit]
  exact (add_le_add hcells houtside).trans_eq (Nat.cast_add _ _).symm

theorem nonzeroCells_le_of_goodLedger {w sc M X E A N n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} (h : GoodLedger sc M X E A N n T m) :
    {a | m a ≠ 0}.encard ≤ ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  rcases h with ⟨U, inv, B, top, t, L, old, hLive, hn, hL, hroom, hB, hM,
    htop, hcells, hgrowth⟩
  exact nonzeroCells_le_of_counted hcells


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 394-404. -/

lemma power_arena_floor (nlevels power scale : ℕ) :
    256 ≤ arenaSize nlevels power scale := by
  have hp : 1 ≤ (scale + 3) ^ power := by
    simpa using Nat.one_le_pow' power (scale + 2)
  calc
    256 ≤ 256 + 60 * (nlevels + 16) * scale := by omega
    _ = (256 + 60 * (nlevels + 16) * scale) * 1 := by simp
    _ ≤ (256 + 60 * (nlevels + 16) * scale) * (scale + 3) ^ power :=
      Nat.mul_le_mul_left _ hp
    _ = arenaSize nlevels power scale := rfl


end DynApproxIdx.Main.Wave12Counting

namespace DynApproxIdx.Main.Wave12Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory observe)
open FixedScaleDispatch (Header)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth nameBound spliceBound)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open Wave12Counting

theorem historyGoodLedger_to_split {w sc M X E A N n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} (h : HistoryGoodLedger sc M X E A N n T m) :
    Wave12Counting.GoodLedger sc M X E A N n T m := by
  rcases h with ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom, hB, hM,
    htop, hcells, hgrowth, _hnames⟩
  exact ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom, hB, hM, htop,
    hcells, hgrowth⟩


/- Pruned from .ultramath/smxm764bf/m4/Wave12HistoryImage.lean, lines 300-338. -/

lemma historyFallbackImage_stable (w sc M X E A N : ℕ) :
    Stable (historyFallbackImage (w := w) sc M X E A N) := by
  intro es ts coins a b h hframe
  have hflag : (b flagCell).toNat = 0 := by
    have hf := hframe flagCell (by norm_num [flagCell, header])
      (by norm_num [flagCell, header])
    exact (congrArg BitVec.toNat hf).trans h.1
  refine ⟨hflag, h.2.1, ?_⟩
  intro hes
  rcases h.2.2 hes with ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom,
    hB, hM, htop, hcells, hgrowth, hnames⟩
  have htopInv := top_le_inv_of_room hlive.scale.2.1 htop
  have hu (j : ℕ) (hj : 128 ≤ j) (hne : j ≠ header + 2) :
      (Function.update b flagCell 1 j).toNat = (Function.update a flagCell 1 j).toNat := by
    by_cases hjf : j = flagCell
    · subst j
      simp
    · simp only [Function.update_of_ne hjf]
      exact congrArg BitVec.toNat (hframe j hj hne)
  have hlive' : NativeRejectedLive.Live (cap sc) U inv B top t L old ts
      (NativeGoodPairedImage.state (Function.update b flagCell 1)) := by
    apply native_rejected_live_frame (cap sc) U inv B top t L old ts
      (NativeGoodPairedImage.state (Function.update a flagCell 1))
      (NativeGoodPairedImage.state (Function.update b flagCell 1)) hlive htopInv
    intro j hj _ hne
    exact hu j hj hne
  have hc : cellsIn (Function.update b flagCell 1) (counted U inv M) =
      cellsIn (Function.update a flagCell 1) (counted U inv M) := by
    apply native_count_cells_by_frame.2.2.1
    intro j hj
    by_cases hjf : j = flagCell
    · subst j
      simp
    · simp only [Function.update_of_ne hjf]
      exact hframe j hj.1 hj.2.1
  refine ⟨U, inv, B, top, t, L, old, hlive', hn, hL0, hroom, hB, hM, htop,
    ?_, hgrowth, hnames⟩
  rw [hc]
  exact hcells

end DynApproxIdx.Main.Wave12Edit

namespace DynApproxIdx.Main.Wave14Counting

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory levels arenaSize firstSource PassRow)
open FixedScaleDispatch (Header overhead)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (alternatingOps initAlphabet)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave12Edit

/-- Directory initialization, proved directly from `Initialized`; this replaces
the sole former use of `Wave9Rich.initialized_directory_zero`. -/
theorem initialized_directory_zero {w b power k scale : ℕ} {z : Config w}
    (hinit : FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (initConfig w [k, scale]))
      (FixedScaleController.observe z)) :
    (FixedScaleController.observe z).mem directory = 0 := by
  by_cases hr : FixedScaleController.rounds b scale = 0
  · have hlevels : levels b scale = 0 := by simp [levels, hr]
    have hout := hinit.2.2.2.2 directory
      (Or.inr (by norm_num [directory])) (by norm_num [directory])
      (Or.inr (by norm_num [header, directory]))
      (Or.inr (by omega))
    simpa [FixedScaleController.observe, initConfig] using hout
  · have hrow := (hinit.2.2.2.1 0 (by omega)).1 (0 : Fin 5)
    simpa [FixedScaleController.rowAt, FixedScaleController.rowAddress,
      FixedScaleController.emptyRun, FixedScaleController.PassRow.words] using hrow


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 48-65. -/

lemma historyStartLayout_frame {w sc M A N : ℕ} {a b : ℕ → BitVec w}
    (h : HistoryStartLayout sc M A N a)
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    HistoryStartLayout sc M A N b := by
  rcases h with ⟨U, top, B, hU, htop, hB, hdir, hlen, hscale, hscratch,
    htop160, hB3, hNroom, hM, hroom⟩
  refine ⟨U, top, B, ?_, ?_, ?_, ?_, ?_, hscale, hscratch,
    htop160, hB3, hNroom, hM, hroom⟩
  · rw [hframe (header + 7) (by norm_num [header]) (by norm_num [header])]
    exact hU
  · rw [hframe (header + 8) (by norm_num [header]) (by norm_num [header])]
    exact htop
  · rw [hframe (header + 10) (by norm_num [header]) (by norm_num [header])]
    exact hB
  · rw [hframe directory (by norm_num [directory]) (by norm_num [directory, header])]
    exact hdir
  · rw [hframe (header + 3) (by norm_num [header]) (by norm_num [header])]
    exact hlen


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 111-140. -/

theorem reachableGoodImage_of_goodImage_empty
    {w sc M X E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : Wave12Counting.goodImage w sc M X E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es = []) :
    reachableGoodImage w sc M X E A N D H U dictScale B ops arenas es ts coins m := by
  subst es
  refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2.1, ?_⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  intro hn
  exact (hn rfl).elim

/-- Stability uses precisely the history-aware ledger, not a forgetful
projection to the old split ledger. -/
theorem reachableGoodImage_stable (w sc M X E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (reachableGoodImage w sc M X E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  have hf := historyFallbackImage_stable (w := w) sc M X E A N es ts coins a b
    h.1.1.1 hframe
  rcases h.1.1.2 with ⟨top, rows, xs, dones, decs, names, hp, hr⟩
  have hp' := Wave12Counting.noLetter_stable hU hp hr hframe
  rcases h.1.2 with ⟨top', rows', xs', dones', decs', names', hp0, hr0, htext⟩
  have hp0' := Wave12Counting.noLetter_stable hU hp0 hr0 hframe
  rcases h.2 with ⟨gTop, hg⟩
  exact ⟨⟨⟨hf, top, rows, xs, dones, decs, names, hp', hr⟩,
    top', rows', xs', dones', decs', names', hp0', hr0, htext⟩,
    gTop, Wave12Counting.globalHolds_stable hg hframe⟩


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 149-216. -/

theorem reachableCountingImage_stable (w sc M X I E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (reachableCountingImage w sc M X I E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  refine ⟨reachableGoodImage_stable w sc M X E A N D H U dictScale B hU ops arenas
    es ts coins a b h.1 hframe, ?_, ?_⟩
  · intro hes
    exact Wave6Cells.frameCellBound_stable I es ts coins a b (h.2.1 hes) hframe
  · intro hes
    exact historyStartLayout_frame (h.2.2 hes) hframe

theorem reachableCountingImage_historyGoodLedger
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es ≠ []) :
    HistoryGoodLedger sc M X E A N es.length ts (Function.update m flagCell 1) :=
  h.1.1.1.1.2.2 hes

theorem reachableCountingImage_splitGoodLedger
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es ≠ []) :
    Wave12Counting.GoodLedger sc M X E A N es.length ts
      (Function.update m flagCell 1) :=
  historyGoodLedger_to_split (reachableCountingImage_historyGoodLedger h hes)

theorem reachableCountingImage_flag
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) : (m flagCell).toNat = 0 :=
  h.1.1.1.1.1

/-- Occupancy follows from the retained cell conjunct; the extra vocabulary
and layout fields impose no uncosted cells. -/
theorem reachableCountingImage_usedCells_le
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {v : Config w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins v.mem) :
    usedCells v ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  by_cases hes : es = []
  · have hc := Wave6Cells.usedCells_le_of_frameCellBound (h.2.1 hes)
    calc
      usedCells v ≤ ((I + 129 : ℕ) : ℕ∞) := hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show I + 129 ≤ I + X + es.length * E + (2 * M + 137) by
          simp only [hes, List.length_nil, Nat.zero_mul, Nat.add_zero]
          omega)
  · have hflag : v.mem flagCell = 0 := by
      apply BitVec.toNat_injective
      simpa using reachableCountingImage_flag h
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := Wave12Counting.nonzeroCells_le_of_goodLedger
      (reachableCountingImage_splitGoodLedger h hes)
    calc
      usedCells v ≤ ((X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := hu.trans hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show X + es.length * E + (2 * M + 137) ≤
          I + X + es.length * E + (2 * M + 137) by omega)


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 228-283. -/

theorem initialized_historyStartLayout (w sc M A N nlevels power k scale : ℕ)
    (z : Config w)
    (hinit : FixedScaleController.Initialized nlevels power k scale
      (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z))
    (hscale : 256 ≤ arenaSize nlevels power scale)
    (hscratch : NativeEnterRejectedMode.scratch (arenaSize nlevels power scale)
      (69 * arenaSize nlevels power scale + 22) + 28 < cap sc)
    (hNroom : N + 8 ≤ arenaSize nlevels power scale)
    (hM : M ≤ arenaSize nlevels power scale)
    (hroom : firstSource nlevels scale + N * A ≤
      width (arenaSize nlevels power scale)) :
    HistoryStartLayout sc M A N z.mem := by
  let U := arenaSize nlevels power scale
  have hh := hinit.2.2.1
  have hlen := hh (3 : Fin 13)
  have hUcell := hh (7 : Fin 13)
  have htopCell := hh (8 : Fin 13)
  have hBcell := hh (10 : Fin 13)
  norm_num [FixedScaleController.headerWords] at hlen hUcell htopCell hBcell
  have hdir : (z.mem directory).toNat = 0 := by
    simpa [FixedScaleController.observe] using initialized_directory_zero hinit
  refine ⟨U, firstSource nlevels scale, U, ?_, ?_, ?_, hdir, ?_, hscale,
    hscratch, ?_, by omega, hNroom, hM, hroom⟩
  · simpa [FixedScaleController.observe, U] using hUcell
  · simpa [FixedScaleController.observe] using htopCell
  · simpa [FixedScaleController.observe, U] using hBcell
  · simpa [FixedScaleController.observe] using hlen
  · unfold firstSource directory levels FixedScaleController.rounds
    omega

/-- Generic initialization of the complete reachable image. -/
theorem reachableUniformImage_initialized (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs)
    (hscale : 256 ≤ arenaSize nlevels power scale)
    (hscratch : NativeEnterRejectedMode.scratch (arenaSize nlevels power scale)
      (69 * arenaSize nlevels power scale + 22) + 28 < cap sc)
    (hNroom : N + 8 ≤ arenaSize nlevels power scale)
    (hM : M ≤ arenaSize nlevels power scale)
    (hroom : firstSource nlevels scale + N * A ≤
      width (arenaSize nlevels power scale)) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized nlevels power k scale
        (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z) →
      z.coinPos = 0 →
      reachableUniformImage w sc M E A N nlevels power scale ops η [] [] 0 z.mem := by
  intro η z hinit hcoin
  have hold := (SplitLedgerPersistence.uniformImage_persistent w sc M E A N
    nlevels power k scale ops hkind).2 η z hinit hcoin
  refine ⟨reachableGoodImage_of_goodImage_empty hold.1 rfl,
    (fun _ => hold.2 rfl), ?_⟩
  intro _hes
  exact initialized_historyStartLayout w sc M A N nlevels power k scale z hinit
    hscale hscratch hNroom hM hroom

/-- Full dispatch bound for the repaired image. -/


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 284-308. -/

theorem dispatchSupport_reachableUniformImage {w k nlevels power s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass) (sc M E A N : ℕ)
    (hN : ∀ i, (editHistory σ i).length ≤ N)
    (hspace : ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport nlevels power k s σ space
      (reachableUniformImage w sc M E A N nlevels power s ops) := by
  intro η i o v _hidx hinv
  have hc := reachableCountingImage_usedCells_le hinv.2.2.2
  have hn := Nat.mul_le_mul_right E (hN i)
  have hnat : initialCells nlevels s + 0 + (editHistory σ i).length * E +
      (2 * M + 137) + overhead ≤ initialCells nlevels s + N * E + 2 * M + 777 := by
    rw [Wave6Cells.overhead_eq_640]
    omega
  apply DispatchBound.leReal_mono
    (y := ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℕ∞))
  · calc
      usedCells v + (overhead : ℕ∞) ≤
          ((initialCells nlevels s + 0 + (editHistory σ i).length * E +
            (2 * M + 137) : ℕ) : ℕ∞) + (overhead : ℕ∞) :=
        add_le_add hc (le_refl _)
      _ = ((initialCells nlevels s + 0 + (editHistory σ i).length * E +
          (2 * M + 137) + overhead : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ ≤ ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℕ∞) := by
        exact_mod_cast hnat
  · exact ⟨initialCells nlevels s + N * E + 2 * M + 777, rfl, hspace⟩


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 310-379. -/

/-- Uniform capacity for the dynamic first seed.  The lower bound on
`scaleBound` comes from `maxLen`'s initial `2^k`, including empty σ. -/
lemma scratch_power_one_lt_cap_scaleBound {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    NativeEnterRejectedMode.scratch (arenaSize 0 1 s)
      (69 * arenaSize 0 1 s + 22) + 28 < cap (scaleBound k s σ) := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hpow : 2 ^ k ≤ maxLen k σ := by
    unfold maxLen
    exact (NativeFixedScaleQuery.foldl_max_bounds _ _).1
  have htwo : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hsc : s + 2 ≤ scaleBound k s σ := by
    unfold scaleBound
    omega
  have hseven : 7 ≤ scaleBound k s σ + 3 := by omega
  have hbase : s + 5 ≤ scaleBound k s σ + 3 := by omega
  have hp6 : 7 ^ 6 ≤ (scaleBound k s σ + 3) ^ 6 :=
    Nat.pow_le_pow_left hseven 6
  have hp2 : (s + 5) ^ 2 ≤ (scaleBound k s σ + 3) ^ 2 :=
    Nat.pow_le_pow_left hbase 2
  have hprod := Nat.mul_le_mul hp6 hp2
  have hcap : 7 ^ 6 * (s + 5) ^ 2 ≤ cap (scaleBound k s σ) := by
    unfold cap
    calc
      7 ^ 6 * (s + 5) ^ 2 ≤ (scaleBound k s σ + 3) ^ 6 *
        (scaleBound k s σ + 3) ^ 2 := hprod
      _ = (scaleBound k s σ + 3) ^ 8 := by ring
  have hnum : NativeEnterRejectedMode.scratch (arenaSize 0 1 s)
      (69 * arenaSize 0 1 s + 22) + 28 < 7 ^ 6 * (s + 5) ^ 2 := by
    rw [power_one_arena_eq]
    norm_num [NativeEnterRejectedMode.scratch]
    nlinarith
  exact hnum.trans_le hcap

lemma sequence_add_eight_le_power_one_arena {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length + 8 ≤ arenaSize 0 1 s := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hN := hσ.2.2.1
  rw [power_one_arena_eq]
  nlinarith

lemma windowBound_le_power_one_arena {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    windowBound k σ ≤ arenaSize 0 1 s := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hM := Wave12Counting.Arithmetic.windowBound_le hσ
  rw [power_one_arena_eq]
  nlinarith


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 391-418. -/

theorem finalUniformImage_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s])) (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage w k s σ ops η [] [] 0 z.mem := by
  apply reachableUniformImage_initialized w (scaleBound k s σ) (windowBound k σ)
    (growthBudget 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 k s ops hkind
  · exact power_arena_floor 0 1 s
  · exact scratch_power_one_lt_cap_scaleBound hk hσ
  · exact sequence_add_eight_le_power_one_arena hk hσ
  · exact windowBound_le_power_one_arena hk hσ
  · exact firstSource_add_sequence_historyRoomBudget_le_width hk hσ

/-- Standard persistent-image package for the final reachable ledger. -/
theorem finalUniformImage_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    FixedScaleInterface.PersistentImage 0 1 k s w (finalUniformImage w k s σ ops) := by
  refine ⟨?_, finalUniformImage_initialized hk hσ ops hkind⟩
  intro η
  apply reachableCountingImage_stable
  have h := power_arena_floor 0 1 s
  norm_num [header] at h ⊢
  omega


/-- Dispatcher support at the exact published allocation formula. -/
theorem finalUniformImage_dispatch {w k s : ℕ} (σ : List Op)
    (ops : ℕ → FragmentPass) (space : ℝ)
    (hspace : ((Wave12Counting.allocation 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport 0 1 k s σ space
      (finalUniformImage w k s σ ops) := by
  exact dispatchSupport_reachableUniformImage σ space ops (scaleBound k s σ)
    (windowBound k σ) (growthBudget 0 1 k s σ)
    (Wave12Edit.historyRoomBudget (windowBound k σ) σ.length) σ.length
    (fun i => DispatchBound.editHistory_length_le σ i) hspace

end DynApproxIdx.Main.Wave14Counting

namespace DynApproxIdx.Main.FixedScaleInterface
open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (machine startPc endPc charge overhead widthD)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open NativeFixedScaleHandlers (Operations)
theorem operations_of_support {c : ℝ} {e levels power : ℕ}
    {updates queries : ℕ → Program} {K : ℝ} {w k s : ℕ} {σ : List Op}
    {good : Set (ℕ → BitVec w)} {image : (ℕ → BitVec w) → Image w}
    (hroom : DispatchSupport levels power k s σ
      (K * s * (c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
        (Real.logb 2 s) ^ e) image)
    (hedit : EditSupport c e levels power updates queries K k s σ good image)
    (hquery : QuerySupport c e levels power updates queries K k s σ good image) :
    ∀ η i o v, σ[i]? = some o →
      Invariant (image η) σ k (startPc levels power) i v →
      Operations (machine levels power updates queries) η
        (Invariant (image η) σ k (startPc levels power))
        (startPc levels power) (endPc (startPc levels power))
        (endPc (startPc levels power) + (updates (endPc (startPc levels power))).length)
        k i o (textAt σ i)
        (K * s * (c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
          (Real.logb 2 s) ^ e)
        (K * ((c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) +
          queryCharge k σ i) * (Real.logb 2 s) ^ e) (η ∈ good) v := by
  intro η i o v hio hinv
  exact ⟨hroom η i o v hio hinv,
    fun hnot u hu => hedit η i o v hio hinv hnot u hu,
    fun κ pat ho hd u hu => hquery η i o v hio hinv κ pat ho hd u hu⟩

/-- The three arithmetic conjuncts at one scale. -/
theorem realizes_of_scaleSupport (c : ℝ) (e : ℕ) (b : ℝ)
    (levels power d₀ C₀ : ℕ) (updates queries : ℕ → Program) (K : ℝ) (d : ℕ)
    (hK : 0 < K) (hd₀ : d₀ ≤ d) (hwidth : 8 * (widthD + 1) ≤ d)
    (hCK : (C₀ : ℝ) ≤ K)
    (harith : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op),
      RestrictedSeq k s σ → ScaleArithmetic c e C₀ K k s)
    (hsupport : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op),
      RestrictedSeq k s σ → ∀ w : ℕ,
      d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ScaleSupport (w := w) c e b levels power updates queries K k s σ) :
    NativeFixedScaleHandlers.Realizes c e b levels power d₀ C₀
      updates queries K d := by
  refine ⟨hK, hd₀, hwidth, hCK, ?_⟩
  intro k hk s σ hσ w hw
  have ha := harith k hk s σ hσ
  rcases hsupport k hk s σ hσ w hw with
    ⟨good, image, hevent, hpersistent, hroom, hedit, hquery⟩
  rcases hpersistent with ⟨hstable, hinit⟩
  refine ⟨ha.1, ha.2.1, ha.2.2, good, image, hevent, hstable, hinit, ?_⟩
  exact operations_of_support hroom hedit hquery
end DynApproxIdx.Main.FixedScaleInterface


namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks RangeTree.RAM
open FixedScaleController (arenaSize levels firstSource)
open FixedScaleInterface
open NativeNumericFormation
open Wave12Counting (scaleBound windowBound initialCells)
open Wave12Edit (historyRoomBudget)

/-- Empty-history initialization at the enlarged cell allowance. -/
theorem finalUniformImage17_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage17 w k s σ ops η [] [] 0 z.mem := by
  apply Wave14Counting.reachableUniformImage_initialized w (scaleBound k s σ)
    (windowBound k σ) (growthBudget17 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 k s ops hkind
  · exact Wave12Counting.power_arena_floor 0 1 s
  · exact Wave14Counting.scratch_power_one_lt_cap_scaleBound hk hσ
  · exact Wave14Counting.sequence_add_eight_le_power_one_arena hk hσ
  · exact Wave14Counting.windowBound_le_power_one_arena hk hσ
  · exact Wave14Counting.firstSource_add_sequence_historyRoomBudget_le_width hk hσ

/-- Persistence at the enlarged cell allowance. -/
theorem finalUniformImage17_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (finalUniformImage17 w k s σ ops) := by
  refine ⟨?_, finalUniformImage17_initialized hk hσ ops hkind⟩
  intro η
  apply Wave14Counting.reachableCountingImage_stable
  have h := Wave12Counting.power_arena_floor 0 1 s
  norm_num [FixedScaleController.header] at h ⊢
  omega

/-- Dispatcher space at the enlarged cell allowance. -/
theorem dispatchSupport_finalUniformImage17 {w k s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass)
    (hspace : ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    DispatchSupport 0 1 k s σ space (finalUniformImage17 w k s σ ops) := by
  apply Wave14Counting.dispatchSupport_reachableUniformImage σ space ops
    (scaleBound k s σ) (windowBound k σ) (growthBudget17 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length
    (fun i => DispatchBound.editHistory_length_le σ i)
  simpa [allocation17] using hspace

lemma baseK17_pos : 0 < baseK17 := by norm_num [baseK17]
lemma countingK17_pos (C₀ : ℕ) : 0 < countingK17 C₀ :=
  baseK17_pos.trans_le (le_max_right _ _)
lemma C₀_le_countingK17 (C₀ : ℕ) : (C₀ : ℝ) ≤ countingK17 C₀ := le_max_left _ _

/-- Static one-scale assembly, using the published arithmetic package. -/
theorem finalScaleSupport17_of_finalHandlerRuns {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {updates queries : ℕ → Program}
    (b : ℝ) (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (h : FinalHandlerRuns17 C₀ ops updates queries k s σ (w := w)) :
    ScaleSupport (w := w) 2 3 b 0 1 updates queries (countingK17 C₀) k s σ := by
  refine ⟨Set.univ, finalUniformImage17 w k s σ ops, by simp [GoodEvent],
    finalUniformImage17_persistent hk hσ ops hkind, ?_, h.1, h.2⟩
  exact dispatchSupport_finalUniformImage17 σ _ ops (arithmetic17_static hk hσ C₀).2

end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave16Edit

open FixedScaleInterface

lemma d₀_le_handlerWidth (d₀ : ℕ) : d₀ ≤ handlerWidth d₀ :=
  (Nat.le_max_left d₀ (8 * (FixedScaleDispatch.widthD + 1))).trans
    (Nat.le_max_left _ _)

lemma dispatcherWidth_le_handlerWidth (d₀ : ℕ) :
    8 * (FixedScaleDispatch.widthD + 1) ≤ handlerWidth d₀ :=
  (Nat.le_max_right d₀ (8 * (FixedScaleDispatch.widthD + 1))).trans
    (Nat.le_max_left _ _)

end DynApproxIdx.Main.Wave16Edit

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks FixedScaleInterface NativeNumericFormation
open Wave12Counting (scaleBound windowBound)
open Wave16Edit Wave17Counting

/-- D02 close at E17, choosing `d := handlerWidth d₀` in `Realizes`. -/
theorem uniformSupport17At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual17At) :
    NativeFixedScaleHandlers.UniformSupport := by
  refine ⟨2, by norm_num, 3, ?_⟩
  intro b hb
  refine ⟨0, 1, ?_⟩
  intro d₀ C₀ hC₀
  obtain ⟨updates, queries, hruns⟩ := h b hb d₀ C₀ hC₀
  refine ⟨updates, queries, countingK17 C₀, handlerWidth d₀, ?_⟩
  apply realizes_of_scaleSupport 2 3 b 0 1 d₀ C₀ updates queries
    (countingK17 C₀) (handlerWidth d₀)
    (countingK17_pos C₀) (d₀_le_handlerWidth d₀)
    (dispatcherWidth_le_handlerWidth d₀) (C₀_le_countingK17 C₀)
  · intro k hk s σ hσ
    exact (arithmetic17_static hk hσ C₀).1
  · intro k hk s σ hσ w hw
    obtain ⟨ops, hkind, hcount⟩ := hruns k hk s σ hσ w hw
    exact finalScaleSupport17_of_finalHandlerRuns b hk hσ hkind hcount

end DynApproxIdx.Main.Wave18Edit

open DynApproxIdx.Main DynApproxIdx.Main.Wave18Edit

/-- The corrected-width D02 component.  The premise is exactly the remaining pair
of native run contracts; this declaration does not discharge that premise. -/
theorem solution17 (h : UniformFinalPerScaleHandlerRunResidual17At) :
    NativeFixedScaleHandlers.UniformSupport :=
  uniformSupport17At_of_uniformFinalPerScaleHandlerRunResidual h

namespace DynApproxIdx.Main.D02Assembly17AtPublication

open DynBrooks FixedScaleInterface NativeGoodHandlerCoreGlue
open Wave17Counting

/-- A legal nonempty workload used to instantiate every static premise. -/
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

theorem probe_static_arithmetic :
    ScaleArithmetic 2 3 1 (countingK17 1) 1 2 ∧
    ((allocation17 0 1 1 2 probeSeq : ℕ) : ℝ) ≤
      countingK17 1 * 2 *
        ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 / (Nat.factorial 1 : ℝ)) *
          (Real.logb 2 2) ^ 3 :=
  arithmetic17_static (by decide) probeSeq_restricted 1

theorem probe_static_image (w : ℕ) :
    PersistentImage 0 1 1 2 w (finalUniformImage17 w 1 2 probeSeq alternatingOps) ∧
    ∀ space : ℝ, ((allocation17 0 1 1 2 probeSeq : ℕ) : ℝ) ≤ space →
      DispatchSupport 0 1 1 2 probeSeq space
        (finalUniformImage17 w 1 2 probeSeq alternatingOps) := by
  exact ⟨finalUniformImage17_persistent (by decide) probeSeq_restricted _
    alternatingOps_kind,
    fun space hspace => dispatchSupport_finalUniformImage17 probeSeq space _ hspace⟩

end DynApproxIdx.Main.D02Assembly17AtPublication

/-!
D02 at the corrected clock exponent: `e = 4`, `K = max C₀ 10^24`.

Nothing about the image changes -- `growthBudget17` carries no `K` -- so the
flattened reachable-image argument of `SolD02Assembly17At` is reused verbatim.
What is proved here is (i) the three `ScaleArithmetic` conjuncts and the
`allocation17` space bound at exponent four and the enlarged constant, and
(ii) the closing reduction `UniformFinalPerScaleHandlerRunResidual18At →
UniformSupport`.
-/

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks FixedScaleController FixedScaleInterface

/-- `logb 2 s ≥ 1` for every admissible scale.  `RestrictedSeq` gives `2 ≤ s`. -/
lemma one_le_logb_two_of_two_le {s : ℕ} (h : 2 ≤ s) : 1 ≤ Real.logb 2 s := by
  rw [Real.le_logb_iff_rpow_le (b := 2) (x := 1) (y := (s : ℝ)) (by norm_num) (by positivity)]
  simpa using (by exact_mod_cast h : (2 : ℝ) ≤ (s : ℝ))

lemma two_le_of_restrictedSeq {k s : ℕ} {σ : List Op} (hk : 1 ≤ k)
    (hσ : RestrictedSeq k s σ) : 2 ≤ s := by
  have h2 : 2 ^ k ≤ s := hσ.2.1
  have hk1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  simpa using hk1.trans h2

/-! ### The three arithmetic conjuncts at exponent four -/

/-- Every conjunct of `ScaleArithmetic` is monotone in the exponent and in the
constant: `c = 2`, `3 ≤ e`, `K17 ≤ K18`, and `logb 2 s ≥ 1`. -/
lemma scaleArithmetic17_to_e {k s : ℕ} (C₀ : ℕ) {e : ℕ} (he : 3 ≤ e)
    (hL : 1 ≤ Real.logb 2 s)
    (h : ScaleArithmetic 2 3 C₀ (countingK17 C₀) k s) :
    ScaleArithmetic 2 e C₀ (countingK18 C₀) k s := by
  obtain ⟨h1, h2, h3⟩ := h
  have hL0 : (0 : ℝ) ≤ Real.logb 2 s := le_trans (by norm_num) hL
  have hL3e : (Real.logb 2 s) ^ 3 ≤ (Real.logb 2 s) ^ e :=
    pow_le_pow_right₀ hL he
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hF0 : (0 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 k)) hfact.le
  have hK : countingK17 C₀ ≤ countingK18 C₀ := countingK17_le_countingK18 C₀
  have hK0 : (0 : ℝ) ≤ countingK17 C₀ := (countingK17_pos C₀).le
  have hKK0 : (0 : ℝ) ≤ countingK18 C₀ := (countingK18_pos C₀).le
  refine ⟨?_, ?_, ?_⟩
  · -- `C₀ * s ≤ K18 * s * F * L^4`
    refine h1.trans ?_
    have hstep : countingK17 C₀ * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 ≤
        countingK18 C₀ * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ e := by
      gcongr
    exact hstep
  · refine h2.trans ?_
    have hstep : countingK17 C₀ * (Real.logb 2 s) ^ 3 ≤
        countingK18 C₀ * (Real.logb 2 s) ^ e := by gcongr
    exact hstep
  · refine h3.trans ?_
    have hstep : countingK17 C₀ * (Real.logb 2 s) ^ 3 *
        ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) ≤
        countingK18 C₀ * (Real.logb 2 s) ^ e *
          ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) := by
      gcongr
    exact hstep

/-- The published static arithmetic, moved to exponent four and
`K = max C₀ 10^24`.  The second conjunct is the `allocation17` space bound; no
`K` occurs in `allocation17`. -/
theorem arithmetic18_static {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ScaleArithmetic 2 4 C₀ (countingK18 C₀) k s ∧
    ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
      countingK18 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_two_of_two_le (two_le_of_restrictedSeq hk hσ)
  obtain ⟨harith, hspace⟩ := arithmetic17_static hk hσ C₀
  refine ⟨scaleArithmetic17_to_e C₀ (by norm_num) hL harith, ?_⟩
  have hL0 : (0 : ℝ) ≤ Real.logb 2 s := le_trans (by norm_num) hL
  have hL34 : (Real.logb 2 s) ^ 3 ≤ (Real.logb 2 s) ^ 4 :=
    pow_le_pow_right₀ hL (by norm_num)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hF0 : (0 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 k)) hfact.le
  have hK : countingK17 C₀ ≤ countingK18 C₀ := countingK17_le_countingK18 C₀
  have hK0 : (0 : ℝ) ≤ countingK17 C₀ := (countingK17_pos C₀).le
  have hKK0 : (0 : ℝ) ≤ countingK18 C₀ := (countingK18_pos C₀).le
  refine hspace.trans ?_
  gcongr

end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks FixedScaleController FixedScaleInterface

/-- Empty-history initialization at the 18 definitions: the same image. -/
theorem finalUniformImage18_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage18 w k s σ ops η [] [] 0 z.mem :=
  finalUniformImage17_initialized hk hσ ops hkind

/-- Persistence at the 18 definitions. -/
theorem finalUniformImage18_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (finalUniformImage18 w k s σ ops) :=
  finalUniformImage17_persistent hk hσ ops hkind

/-- Dispatcher space at the 18 definitions.  The space requirement is
`allocation17`, which carries no `K`. -/
theorem dispatchSupport_finalUniformImage18 {w k s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass)
    (hspace : ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    DispatchSupport 0 1 k s σ space (finalUniformImage18 w k s σ ops) :=
  dispatchSupport_finalUniformImage17 σ space ops hspace

/-- Static one-scale assembly at exponent four and `K = max C₀ 10^24`. -/
theorem finalScaleSupport18_of_finalHandlerRuns {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {updates queries : ℕ → Program}
    (b : ℝ) (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (h : FinalHandlerRuns18 C₀ ops updates queries k s σ (w := w)) :
    ScaleSupport (w := w) 2 4 b 0 1 updates queries (countingK18 C₀) k s σ := by
  refine ⟨Set.univ, finalUniformImage18 w k s σ ops, by simp [GoodEvent],
    finalUniformImage18_persistent hk hσ ops hkind, ?_, h.1, h.2⟩
  exact dispatchSupport_finalUniformImage18 σ _ ops (arithmetic18_static hk hσ C₀).2

end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks FixedScaleController FixedScaleInterface
open Wave16Edit Wave17Counting

/-- D02 close at the corrected constant, choosing `d := handlerWidth d₀` in
`Realizes`.  The premise is exactly the remaining pair of native run contracts
at exponent four; this declaration does not discharge that premise. -/
theorem uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual18At) :
    NativeFixedScaleHandlers.UniformSupport := by
  refine ⟨2, by norm_num, 4, ?_⟩
  intro b hb
  refine ⟨0, 1, ?_⟩
  intro d₀ C₀ hC₀
  obtain ⟨updates, queries, hruns⟩ := h b hb d₀ C₀ hC₀
  refine ⟨updates, queries, countingK18 C₀, handlerWidth d₀, ?_⟩
  apply realizes_of_scaleSupport 2 4 b 0 1 d₀ C₀ updates queries
    (countingK18 C₀) (handlerWidth d₀)
    (countingK18_pos C₀) (d₀_le_handlerWidth d₀)
    (dispatcherWidth_le_handlerWidth d₀) (C₀_le_countingK18 C₀)
  · intro k hk s σ hσ
    exact (arithmetic18_static hk hσ C₀).1
  · intro k hk s σ hσ w hw
    obtain ⟨ops, hkind, hcount⟩ := hruns k hk s σ hσ w hw
    exact finalScaleSupport18_of_finalHandlerRuns b hk hσ hkind hcount

end DynApproxIdx.Main.Wave18Edit

namespace DynApproxIdx.Main.D02Assembly18AtPublication

open DynBrooks FixedScaleController FixedScaleInterface
open NativeGoodHandlerCoreGlue Wave17Counting
open Wave16Edit Wave18Edit
open DynApproxIdx.Main.D02Assembly17AtPublication

/-- The counting constant really is `10^24`. -/
theorem baseK18_value : baseK18 = 10 ^ 24 := by norm_num [baseK18]

/-- At the probe's counting constant both `max` branches agree. -/
theorem countingK18_one : countingK18 1 = 10 ^ 24 := by
  norm_num [countingK18, baseK18]

/-- The probe's space allowance at exponent four: `K·s·F·L^4 = 4·10^24`. -/
theorem probe_space18_value :
    countingK18 1 * 2 * ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 /
      (Nat.factorial 1 : ℝ)) * (Real.logb 2 2) ^ 4 = 4 * 10 ^ 24 := by
  norm_num [countingK18, baseK18]

/-- The static arithmetic at the H = 96 two-insertion probe, exponent four. -/
theorem probe_static_arithmetic18 :
    ScaleArithmetic 2 4 1 (countingK18 1) 1 2 ∧
    ((allocation17 0 1 1 2 probeSeq : ℕ) : ℝ) ≤
      countingK18 1 * 2 *
        ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 / (Nat.factorial 1 : ℝ)) *
          (Real.logb 2 2) ^ 4 :=
  arithmetic18_static (by decide) probeSeq_restricted 1

theorem probe_static_image18 (w : ℕ) :
    PersistentImage 0 1 1 2 w (finalUniformImage18 w 1 2 probeSeq alternatingOps) ∧
    ∀ space : ℝ, ((allocation17 0 1 1 2 probeSeq : ℕ) : ℝ) ≤ space →
      DispatchSupport 0 1 1 2 probeSeq space
        (finalUniformImage18 w 1 2 probeSeq alternatingOps) := by
  exact ⟨finalUniformImage18_persistent (by decide) probeSeq_restricted _
    alternatingOps_kind,
    fun space hspace => dispatchSupport_finalUniformImage18 probeSeq space _ hspace⟩

/-- At the probe the E17 directory envelope (`= 185712358809600`) is dominated by
the exponent-four space allowance (`= 4·10^24`), with a margin of more than ten
orders of magnitude.  This is the probe-level numeric check only; the runtime
field `directory + slack ≤ nativeDirectoryEnvelope17 s` is a separate
obligation. -/
theorem probe_envelope17_two : Wave17Edit.nativeDirectoryEnvelope17 2 = 185712358809600 := by
  decide +kernel

theorem probe_envelope_le_space18 :
    (Wave17Edit.nativeDirectoryEnvelope17 2 : ℝ) ≤
      countingK18 1 * 2 * ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 /
        (Nat.factorial 1 : ℝ)) * (Real.logb 2 2) ^ 4 := by
  rw [probe_space18_value]
  rw [probe_envelope17_two]
  norm_num

end DynApproxIdx.Main.D02Assembly18AtPublication

open DynApproxIdx.Main DynApproxIdx.Main.Wave18Edit

#print axioms uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
#print sorries uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
#print axioms DynApproxIdx.Main.Wave17Counting.arithmetic18_static
#print sorries DynApproxIdx.Main.Wave17Counting.arithmetic18_static
#print axioms DynApproxIdx.Main.Wave17Counting.finalScaleSupport18_of_finalHandlerRuns
#print sorries DynApproxIdx.Main.Wave17Counting.finalScaleSupport18_of_finalHandlerRuns
#print axioms DynApproxIdx.Main.Wave17Counting.finalUniformImage18_persistent
#print sorries DynApproxIdx.Main.Wave17Counting.finalUniformImage18_persistent
#print axioms DynApproxIdx.Main.D02Assembly18AtPublication.probe_static_arithmetic18
#print sorries DynApproxIdx.Main.D02Assembly18AtPublication.probe_static_arithmetic18
#print axioms DynApproxIdx.Main.D02Assembly18AtPublication.probe_static_image18
#print sorries DynApproxIdx.Main.D02Assembly18AtPublication.probe_static_image18
#print axioms DynApproxIdx.Main.D02Assembly18AtPublication.probe_envelope_le_space18
#print sorries DynApproxIdx.Main.D02Assembly18AtPublication.probe_envelope_le_space18

namespace DynApproxIdx.Main.D02Assembly18At

open DynApproxIdx.Main DynApproxIdx.Main.Wave18Edit

/-- D02 close at the corrected constant: the exponent-four residual implies the
mission target. -/
theorem solution (h : UniformFinalPerScaleHandlerRunResidual18At) :
    NativeFixedScaleHandlers.UniformSupport :=
  uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual h

end DynApproxIdx.Main.D02Assembly18At

/-! Top-level mirror of the closing reduction at exponent four, for `/verify`.
This is the accepted wave-23 declaration, kept verbatim under the name
`solution18`; the 19-layer mirror follows it. -/
theorem solution18 (h : DynApproxIdx.Main.Wave18Edit.UniformFinalPerScaleHandlerRunResidual18At) :
    DynApproxIdx.Main.NativeFixedScaleHandlers.UniformSupport :=
  DynApproxIdx.Main.D02Assembly18At.solution h

/-!
## The closing reduction at the 19 layer (published names)

The wave-24 defect is one conjunct of the *body* certificate `ActualBodiesAt18`:
`directory + slack ≤ nativeDirectoryEnvelope17 s` compares a step limit -- the
`directory` field bounds a `cost`, and `EditBodySlack.stepwise_space` then spends
it as a cell allowance too -- with a cell count `35·relay`.  No published *bound*
on the walk's step count is sharp enough to inhabit that comparison (the sharpest
per-fragment bound misses the whole envelope by 7.4x at every `s ≥ 2`), so the
field has to be restated before a supplier can discharge it; the repair replaces
it by `DirectoryReserve19` (step limit charged to the clock, step + cell slack
charged to the space).

That structure occurs nowhere in the D02 layer: `FinalHandlerRuns19` mentions
`EditSupport`, `QuerySupport`, the two programs and the image, and no body
certificate.  So the closing reduction at 19 is a re-run of the accepted
exponent-four reduction against the 19 names, and it is carried out here in full:
every helper is restated and re-proved at `DynApproxIdx.Main.Wave24Edit`
(`finalUniformImage19_persistent`, `dispatchSupport_finalUniformImage19`,
`arithmetic19_static`, `finalScaleSupport19_of_finalHandlerRuns`), and the main
theorem assembles `realizes_of_scaleSupport` from them.  Nothing below is an
`rfl`-transport of the 18 theorem; the transport route is a *second*, separate
proof (`uniformSupport19At_of_18At`) whose premise is the definitional identity
`uniformFinalPerScaleHandlerRunResidual19At_iff18`.

Since both proofs have the same conclusion, the repair cannot break the
reduction: the whole cost of the repair is inside `ActualBodies19` and its
supplier.

### What the reduction demands of the suppliers, exactly

`operations_of_support` splits each contract into its branch of
`NativeFixedScaleHandlers.Operations`, so the reduction consumes, per scale:

* `EditSupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ image` at
  a *single global* pair of programs `updates queries`, and
* `QuerySupport` at the *same* pair and the *same* image,

with `image = finalUniformImage19 w k s σ ops` for a schedule `ops` whose kinds
alternate `.runs`/`.pairs`.  `committedUpdates (startPc 0 1) combinedUpdateBody`
is the `updates` the accepted edit supplier produces; the query program is free
in the interface, but both must be fixed before `b` is instantiated, and the two
suppliers must agree on `updates`.  `finalHandlerRuns19_of_edit_and_query_contracts`
records that seam in Lean, and `uniformSupport19_of_edit_and_query_suppliers`
turns the pair into `UniformSupport` with nothing else.

Names in this block are written out in full: the block shares its namespace with
the published definition module, whose `open`s are outside the block, and a
re-opened name would be ambiguous.
-/

namespace DynApproxIdx.Main.Wave24Edit

open DynBrooks

/-- Empty-history initialization at the 19 definitions. -/
theorem finalUniformImage19_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage19 w k s σ ops η [] [] 0 z.mem :=
  Wave17Counting.finalUniformImage17_initialized hk hσ ops hkind

/-- Persistence at the 19 definitions: the image is unchanged by the repair. -/
theorem finalUniformImage19_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    FixedScaleInterface.PersistentImage 0 1 k s w (finalUniformImage19 w k s σ ops) :=
  Wave17Counting.finalUniformImage17_persistent hk hσ ops hkind

/-- Dispatcher space at the 19 definitions.  `allocation17` carries no `K` and
no directory conjunct. -/
theorem dispatchSupport_finalUniformImage19 {w k s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass)
    (hspace : ((Wave17Counting.allocation17 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport 0 1 k s σ space (finalUniformImage19 w k s σ ops) :=
  Wave17Counting.dispatchSupport_finalUniformImage17 σ space ops hspace

/-- The static arithmetic at the 19 layer.  Neither the three `ScaleArithmetic`
conjuncts nor the `allocation17` space bound mention the bodies, so this is the
exponent-four arithmetic unchanged. -/
theorem arithmetic19_static {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    FixedScaleInterface.ScaleArithmetic 2 4 C₀ (Wave17Counting.countingK18 C₀) k s ∧
    ((Wave17Counting.allocation17 0 1 k s σ : ℕ) : ℝ) ≤
      Wave17Counting.countingK18 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4 :=
  Wave17Counting.arithmetic18_static hk hσ C₀

/-- Static one-scale assembly at the 19 layer: the event, the persistent image,
the dispatcher space and the two run contracts make `ScaleSupport`. -/
theorem finalScaleSupport19_of_finalHandlerRuns {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {updates queries : ℕ → Program}
    (b : ℝ) (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (h : FinalHandlerRuns19 C₀ ops updates queries k s σ (w := w)) :
    FixedScaleInterface.ScaleSupport (w := w) 2 4 b 0 1 updates queries
      (Wave17Counting.countingK18 C₀) k s σ := by
  refine ⟨Set.univ, finalUniformImage19 w k s σ ops, by simp [FixedScaleInterface.GoodEvent],
    finalUniformImage19_persistent hk hσ ops hkind, ?_, h.1, h.2⟩
  exact dispatchSupport_finalUniformImage19 σ _ ops (arithmetic19_static hk hσ C₀).2

/-- D02 close at the 19 layer: the sixteen-line proof in which no directory
reserve, body certificate or `directory`/`slack` numeral occurs. -/
theorem uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual19At) :
    NativeFixedScaleHandlers.UniformSupport := by
  refine ⟨2, by norm_num, 4, ?_⟩
  intro b hb
  refine ⟨0, 1, ?_⟩
  intro d₀ C₀ hC₀
  obtain ⟨updates, queries, hruns⟩ := h b hb d₀ C₀ hC₀
  refine ⟨updates, queries, Wave17Counting.countingK18 C₀, Wave16Edit.handlerWidth d₀, ?_⟩
  apply FixedScaleInterface.realizes_of_scaleSupport 2 4 b 0 1 d₀ C₀ updates queries
    (Wave17Counting.countingK18 C₀) (Wave16Edit.handlerWidth d₀)
    (Wave17Counting.countingK18_pos C₀) (Wave16Edit.d₀_le_handlerWidth d₀)
    (Wave16Edit.dispatcherWidth_le_handlerWidth d₀)
    (Wave17Counting.C₀_le_countingK18 C₀)
  · intro k hk s σ hσ
    exact (arithmetic19_static hk hσ C₀).1
  · intro k hk s σ hσ w hw
    obtain ⟨ops, hkind, hcount⟩ := hruns k hk s σ hσ w hw
    exact finalScaleSupport19_of_finalHandlerRuns b hk hσ hkind hcount

/-- The transport route: the 19 reduction is the accepted 18 reduction applied to
the 19 premise, because the two premises are definitionally equal
(`uniformFinalPerScaleHandlerRunResidual19At_iff18`). -/
theorem uniformSupport19At_of_18At
    (h : UniformFinalPerScaleHandlerRunResidual19At) :
    NativeFixedScaleHandlers.UniformSupport :=
  Wave18Edit.uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual h

/-- The published 19 residual is the accepted 18 one. -/
theorem uniformFinalPerScaleHandlerRunResidual19At_iff18 :
    UniformFinalPerScaleHandlerRunResidual19At ↔
      Wave18Edit.UniformFinalPerScaleHandlerRunResidual18At :=
  Iff.rfl

/-- The per-scale contract at 19 is the per-scale contract at 18. -/
theorem finalHandlerRuns19_iff18 (C₀ : ℕ) (ops : ℕ → FragmentPass)
    (updates queries : ℕ → Program) (k s : ℕ) (σ : List Op) (w : ℕ) :
    FinalHandlerRuns19 C₀ ops updates queries (w := w) k s σ ↔
      Wave17Counting.FinalHandlerRuns18 C₀ ops updates queries (w := w) k s σ :=
  Iff.rfl

/-- The seam between this file and the two suppliers: at the programs and image
of a scale, the edit contract of `committedUpdates (startPc 0 1) combinedUpdateBody`
and the query contract of the *same* `queries` are exactly `FinalHandlerRuns19`.
No `ActualBodies` certificate occurs in this statement either. -/
theorem finalHandlerRuns19_of_edit_and_query_contracts {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {queries : ℕ → Program}
    (hedit : FixedScaleInterface.EditSupport 2 4 0 1
      (FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
        Wave16Edit.combinedUpdateBody) queries
      (Wave17Counting.countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops))
    (hquery : FixedScaleInterface.QuerySupport 2 4 0 1
      (FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
        Wave16Edit.combinedUpdateBody) queries
      (Wave17Counting.countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops)) :
    FinalHandlerRuns19 C₀ ops
      (FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
        Wave16Edit.combinedUpdateBody) queries k s σ (w := w) :=
  ⟨hedit, hquery⟩

/-- The two remaining obligations of the wave, in the exact shape the closing
reduction consumes them: one global query program per `(b, d₀, C₀)` and, at every
scale, a schedule whose edit branch is the committed-update body and whose query
branch is the same program.  Both are hypotheses; this declaration discharges
neither, and it is the only thing the target asks of the 19 body layer. -/
theorem uniformSupport19_of_edit_and_query_suppliers
    (hsupply : ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
      ∃ queries : ℕ → Program,
        ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
          ∀ w : ℕ, Wave16Edit.handlerWidth d₀ * Nat.clog 2
            (s + maxLen k σ + maxWord σ + 3) ≤ w →
          ∃ ops : ℕ → FragmentPass,
            (∀ j, NativeParseInfo.kind (ops j) =
              if j % 2 = 0 then .runs else .pairs) ∧
            FixedScaleInterface.EditSupport 2 4 0 1
              (FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
                Wave16Edit.combinedUpdateBody) queries
              (Wave17Counting.countingK18 C₀) k s σ Set.univ
              (finalUniformImage19 w k s σ ops) ∧
            FixedScaleInterface.QuerySupport 2 4 0 1
              (FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
                Wave16Edit.combinedUpdateBody) queries
              (Wave17Counting.countingK18 C₀) k s σ Set.univ
              (finalUniformImage19 w k s σ ops)) :
    NativeFixedScaleHandlers.UniformSupport := by
  apply uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
  intro b hb d₀ C₀ hC₀
  obtain ⟨queries, hq⟩ := hsupply b hb d₀ C₀ hC₀
  refine ⟨FixedScaleInterface.committedUpdates (FixedScaleDispatch.startPc 0 1)
    Wave16Edit.combinedUpdateBody, queries, ?_⟩
  intro k hk s σ hσ w hw
  obtain ⟨ops, hkind, hedit, hquery⟩ := hq k hk s σ hσ w hw
  exact ⟨ops, hkind, finalHandlerRuns19_of_edit_and_query_contracts hedit hquery⟩

end DynApproxIdx.Main.Wave24Edit

namespace DynApproxIdx.Main.D02Assembly19AtPublication

open DynBrooks FixedScaleController FixedScaleInterface
open NativeGoodHandlerCoreGlue Wave17Counting Wave16Edit Wave18Edit

/-- The counting constant at `C₀ = 1` is `10^24`. -/
theorem countingK18_at_one : countingK18 1 = 10 ^ 24 := by
  norm_num [countingK18, baseK18]

/-- The residual's clock at the probe with a vanishing query charge:
`K·(F + 0)·L⁴ = 2·10^24`. -/
theorem probe_clock19_value :
    countingK18 1 * ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 / (Nat.factorial 1 : ℝ) + 0) *
      (Real.logb 2 2) ^ 4 = 2 * 10 ^ 24 := by
  rw [countingK18_at_one]
  norm_num [baseK18]

/-- The residual's space at the probe: `K·s·F·L⁴ = 4·10^24`. -/
theorem probe_space19_value :
    countingK18 1 * 2 * ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 /
      (Nat.factorial 1 : ℝ)) * (Real.logb 2 2) ^ 4 = 4 * 10 ^ 24 := by
  rw [countingK18_at_one]
  norm_num [baseK18]

/-- The walk fuel of one directory walk at height `H`, as published
(`NativeRunEditDirectory.charge` accumulates `111514·190000·(3H+4)^4` per level). -/
def dirFuel (H : ℕ) : ℕ := H * 111514 * 190000 * (3 * H + 4) ^ 4

/-- The number of levels at the probe: `levels 0 2 = 96`. -/
theorem levels_zero_two : levels 0 2 = 96 := by
  decide

/-- The walk fuel at the probe, kernel-checked. -/
theorem dirFuel_levels_zero_two :
    dirFuel (levels 0 2) = 14787189348091330560000 := by
  rw [levels_zero_two]
  decide +kernel

/-- The repaired clock conjunct at the probe: the walk fuel fits inside the
clock the interface grants, with the factor `2·10^24 / 1.4787·10^22 ≈ 135`. -/
theorem probe_dirFuel_le_clock19 :
    (dirFuel (levels 0 2) : ℝ) ≤
      countingK18 1 * ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 /
        (Nat.factorial 1 : ℝ) + 0) * (Real.logb 2 2) ^ 4 := by
  rw [probe_clock19_value, dirFuel_levels_zero_two]
  norm_num

end DynApproxIdx.Main.D02Assembly19AtPublication
namespace DynApproxIdx.Main.D02Assembly19At

open DynApproxIdx.Main DynApproxIdx.Main.Wave24Edit

/-- D02 close at the 19 layer: the repaired residual implies the mission target. -/
theorem solution (h : UniformFinalPerScaleHandlerRunResidual19At) :
    NativeFixedScaleHandlers.UniformSupport :=
  uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual h

end DynApproxIdx.Main.D02Assembly19At

/-! Top-level mirror of the closing reduction at the 19 layer, for `/verify`.
Renamed `solution19top` in the 20-layer file, which declares the top-level `solution`
at the pinned image. -/
theorem solution19top (h : DynApproxIdx.Main.Wave24Edit.UniformFinalPerScaleHandlerRunResidual19At) :
    DynApproxIdx.Main.NativeFixedScaleHandlers.UniformSupport :=
  DynApproxIdx.Main.D02Assembly19At.solution h

#print axioms solution19top
#print sorries solution19top
#print axioms DynApproxIdx.Main.Wave24Edit.uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
#print sorries DynApproxIdx.Main.Wave24Edit.uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
#print axioms DynApproxIdx.Main.Wave24Edit.uniformSupport19At_of_18At
#print sorries DynApproxIdx.Main.Wave24Edit.uniformSupport19At_of_18At
#print axioms DynApproxIdx.Main.Wave24Edit.uniformSupport19_of_edit_and_query_suppliers
#print sorries DynApproxIdx.Main.Wave24Edit.uniformSupport19_of_edit_and_query_suppliers
#print axioms DynApproxIdx.Main.Wave24Edit.finalScaleSupport19_of_finalHandlerRuns
#print sorries DynApproxIdx.Main.Wave24Edit.finalScaleSupport19_of_finalHandlerRuns
#print axioms DynApproxIdx.Main.Wave24Edit.arithmetic19_static
#print sorries DynApproxIdx.Main.Wave24Edit.arithmetic19_static
#print axioms DynApproxIdx.Main.D02Assembly19AtPublication.probe_dirFuel_le_clock19
#print sorries DynApproxIdx.Main.D02Assembly19AtPublication.probe_dirFuel_le_clock19
#print axioms DynApproxIdx.Main.Wave24Edit.uniformFinalPerScaleHandlerRunResidual19At_iff18
#print axioms DynApproxIdx.Main.Wave24Edit.finalHandlerRuns19_iff18

/-!
## The 20 layer: the residual at the pinned image

Wave 25 (`results/FINDING-26.md`) machine-checked that every inhabitant of the E19 edit
certificate entails the arena pin `(v.mem (header + 7)).toNat = arenaSize 0 1 s`
(`pin_of_actualBodies19`), while the 19 image `finalUniformImage19` only existentially
quantifies that word (`HistoryStartLayout` / `HistoryGoodLedger` give `∃ U`, `256 ≤ U ≤ 80065`
at the probe).  So the certificates live at a pinned image and the residual must be stated
there.

The **definitions** of that layer — `ArenaPin`, `pinnedFinalUniformImage20`,
`FinalHandlerRuns20`, `FinalPerScaleHandlerRunResidual20At`,
`UniformFinalPerScaleHandlerRunResidual20At` — and their admissibility lemmas
(`arenaPin_stable`, `pin_of_initialized`, `persistentImage_arenaPin`,
`persistentImage_arenaPin`, `dispatchSupport_mono`, `editSupport_arenaPin`,
`querySupport_arenaPin`, `handoff_keeps_arena`, `RunKeepsArena`,
`post_pin_of_runHandler_arenaPin`) are the published module
`Definitions.Def_DynApproxIdx_Main_D02Assembly20At`, imported above; none of them is
redeclared here.

What remains, and needs the flattened E19 material of this file, is the three image facts at
the *19* image (initialization, persistence, dispatcher space), the closing reduction at the
pinned image, the transport from the accepted 19 runs, and the numerals.
-/

namespace DynApproxIdx.Main.Wave25Pin

open DynBrooks
open DynApproxIdx.Main.Wave24Edit
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.FixedScaleController (header arenaSize headerWords Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead Result)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)
open DynApproxIdx.Main.Wave16Edit (handlerWidth)
open DynApproxIdx.Main.Wave17Counting (countingK18 allocation17)

/-! ### §1 The image layer at the pinned 19 image -/

/-- Empty-history initialization at the pinned image: the 19 initialization clause plus the
pin, which `Initialized` supplies through `pin_of_initialized` (imported). -/
theorem pinned_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      Initialized 0 1 k s (observe (initConfig w [k, s])) (observe z) →
      z.coinPos = 0 → pinnedFinalUniformImage20 w k s σ ops η [] [] 0 z.mem := by
  intro η z hz hc
  exact ⟨finalUniformImage19_initialized hk hσ ops hkind η z hz hc, pin_of_initialized hz⟩

/-- Persistence at the pinned image: the flattened 19 `PersistentImage` plus the imported
`pinnedFinalUniformImage20_persistent`.  **No new image obligation at 20.** -/
theorem pinned_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (pinnedFinalUniformImage20 w k s σ ops) :=
  pinnedFinalUniformImage20_persistent (finalUniformImage19_persistent hk hσ ops hkind)

/-- Dispatcher space at the pinned image: `Invariant` at 20 implies `Invariant` at 19, so the
flattened 19 dispatcher bound applies unchanged. -/
theorem dispatchSupport_pinned {w k s : ℕ} (σ : List Op) (space : ℝ)
    (ops : ℕ → FragmentPass)
    (hspace : ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    DispatchSupport 0 1 k s σ space (pinnedFinalUniformImage20 w k s σ ops) := by
  intro η i o v hop hInv
  exact dispatchSupport_finalUniformImage19 σ space ops hspace η i o v hop
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1⟩

/-! ### §2 The closing reduction at 20 -/

/-- Static one-scale assembly at the 20 layer: the event, the persistent pinned image, the
dispatcher space and the two run contracts at the pinned image make `ScaleSupport`. -/
theorem finalScaleSupport20_of_finalHandlerRuns {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {updates queries : ℕ → Program}
    (b : ℝ) (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (h : FinalHandlerRuns20 C₀ ops updates queries k s σ (w := w)) :
    ScaleSupport (w := w) 2 4 b 0 1 updates queries (countingK18 C₀) k s σ := by
  refine ⟨Set.univ, pinnedFinalUniformImage20 w k s σ ops, by simp [GoodEvent],
    pinned_persistent hk hσ ops hkind, ?_, h.1, h.2⟩
  exact dispatchSupport_pinned σ _ ops (arithmetic19_static hk hσ C₀).2

/-- **D02 close at the 20 layer**: the residual at the pinned image implies the mission
target.  No pin hypothesis, no body certificate, no `directory`/`slack` numeral occurs. -/
theorem uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual20At) :
    NativeFixedScaleHandlers.UniformSupport := by
  refine ⟨2, by norm_num, 4, ?_⟩
  intro b hb
  refine ⟨0, 1, ?_⟩
  intro d₀ C₀ hC₀
  obtain ⟨updates, queries, hruns⟩ := h b hb d₀ C₀ hC₀
  refine ⟨updates, queries, countingK18 C₀, handlerWidth d₀, ?_⟩
  apply realizes_of_scaleSupport 2 4 b 0 1 d₀ C₀ updates queries
    (countingK18 C₀) (handlerWidth d₀)
    (Wave17Counting.countingK18_pos C₀) (Wave16Edit.d₀_le_handlerWidth d₀)
    (Wave16Edit.dispatcherWidth_le_handlerWidth d₀)
    (Wave17Counting.C₀_le_countingK18 C₀)
  · intro k hk s σ hσ
    exact (arithmetic19_static hk hσ C₀).1
  · intro k hk s σ hσ w hw
    obtain ⟨ops, hkind, hcount⟩ := hruns k hk s σ hσ w hw
    exact finalScaleSupport20_of_finalHandlerRuns b hk hσ hkind hcount

/-! ### §3 The target from the accepted 19 runs plus one frame fact

`RunKeepsArena` (imported) is the only extra input the pin needs from the bodies; the other
two ingredients are the imported `handoff_keeps_arena` and the pre-state pin, which is a
conjunct of the pinned invariant. -/

/-- **The pin costs the run contracts exactly `RunKeepsArena`**: the accepted 19 runs at
`(levels, power) = (0, 1)` give the 20 runs. -/
theorem finalHandlerRuns20_of_finalHandlerRuns19 {C₀ : ℕ} {ops : ℕ → FragmentPass}
    {updates queries : ℕ → Program} {w k s : ℕ} {σ : List Op}
    (hkeep : RunKeepsArena 0 1 updates queries)
    (h : FinalHandlerRuns19 C₀ ops updates queries k s σ (w := w)) :
    FinalHandlerRuns20 C₀ ops updates queries k s σ (w := w) :=
  ⟨editSupport_arenaPin (image := fun η => finalUniformImage19 w k s σ ops η) hkeep h.1,
    querySupport_arenaPin (image := fun η => finalUniformImage19 w k s σ ops η) hkeep h.2⟩

/-- **The target from the accepted 19 runs plus one frame fact**: the supply is the wave-24/25
supplier's (both contracts at the unpinned `finalUniformImage19`) together with
`RunKeepsArena` for the same two programs.  Nothing else. -/
theorem uniformSupport_of_19_runs_and_RunKeepsArena
    (hsupply : ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
      ∃ (updates queries : ℕ → Program),
        RunKeepsArena 0 1 updates queries ∧
        ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
          ∀ w : ℕ, handlerWidth d₀ * Nat.clog 2
            (s + maxLen k σ + maxWord σ + 3) ≤ w →
          ∃ ops : ℕ → FragmentPass,
            (∀ j, NativeParseInfo.kind (ops j) =
              if j % 2 = 0 then .runs else .pairs) ∧
            FinalHandlerRuns19 C₀ ops updates queries k s σ (w := w)) :
    NativeFixedScaleHandlers.UniformSupport := by
  apply uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
  intro b hb d₀ C₀ hC₀
  obtain ⟨updates, queries, hkeep, h⟩ := hsupply b hb d₀ C₀ hC₀
  exact ⟨updates, queries, fun k hk s σ hσ w hw => by
    obtain ⟨ops, hkind, hruns⟩ := h k hk s σ hσ w hw
    exact ⟨ops, hkind, finalHandlerRuns20_of_finalHandlerRuns19 hkeep hruns⟩⟩

/-! ### §4 The pin meets the E19 certificate's `Live` conjunct

`Live.cursor` is `s.mem (header + 7) = U`.  At the pinned image the ledger's existential `U`
is therefore *determined*: it is `arenaSize 0 1 s`, which is the content of the wave-25
repair. -/

/-- `Live` at `U = arenaSize 0 1 s` reads the arena word. -/
theorem live_cursor_value {R U inv B top : ℕ} {t : OrderedNameTable.Table}
    {L : List DynApproxIdx.Main.ParseSymbol} {old : OrderedNameTable.Table} {T : List ℕ}
    {s : RangeTree.RAM.NatState}
    (h : NativeRejectedLive.Live R U inv B top t L old T s) : s.mem (header + 7) = U :=
  h.cursor.2.2.2

/-- **The pin discharges the certificate's `Live` conjunct**: a `HistoryGoodLedger` at a
memory whose arena word is pinned is a `Live` at exactly `arenaSize 0 1 s`. -/
theorem ledger_live_at_arena {w sc M X E A N n s : ℕ} {T : List ℕ} {m : ℕ → BitVec w}
    (h : Wave12Edit.HistoryGoodLedger sc M X E A N n T m)
    (hpin : (m (header + 7)).toNat = arenaSize 0 1 s) :
    ∃ (inv B top : ℕ) (t : OrderedNameTable.Table)
      (L : List DynApproxIdx.Main.ParseSymbol) (old : OrderedNameTable.Table),
      NativeRejectedLive.Live (RangeTree.RAM.cap sc) (arenaSize 0 1 s) inv B top t L old T
        (NativeGoodPairedImage.state m) := by
  obtain ⟨U, inv, B, top, t, L, old, hlive, -⟩ := h
  have hcur := live_cursor_value hlive
  simp only [NativeGoodPairedImage.state] at hcur
  have hU : U = arenaSize 0 1 s := by rw [← hcur]; exact hpin
  exact ⟨inv, B, top, t, L, old, hU ▸ hlive⟩

/-! ### §5 Numerals of the 20 layer at the interface's parameters

`c = 2`, `e = 4`, `levels = 0`, `power = 1`, `K = countingK18 C₀`, the probe
`k = 1`, `s = 2`, `σ = [Op.ins 0 0]`. -/

theorem arenaSize_probe : arenaSize 0 1 2 = 10880 := by decide +kernel

/-- The pin's value at the probe is inside the admissible set the E19 layout allows
(`256 ≤ U` and `72·U + 50 < cap 4 = 5764801`, i.e. `U ≤ 80065`), so the pin does not fake
inhabitation with an out-of-range word. -/
theorem pin_value_probe_admissible :
    256 ≤ arenaSize 0 1 2 ∧ 72 * arenaSize 0 1 2 + 50 < 5764801 := by
  rw [arenaSize_probe]
  norm_num

theorem logb_two_probe : Real.logb 2 ((2 : ℕ) : ℝ) = 1 :=
  Real.logb_self_eq_one (by norm_num)

theorem layerF_probe : layerF 1 2 = 2 := by
  rw [layerF_def, logb_two_probe]
  norm_num

/-- The 20 layer's space allowance at the probe is `4·K`, parametrically in `K`. -/
theorem spaceBudget_probe_eq (K : ℝ) : spaceBudget K 4 1 2 = 4 * K := by
  rw [spaceBudget_explicit, logb_two_probe]
  norm_num
  ring

/-- The 20 layer's clock allowance at the probe is `2·K`. -/
theorem clockBudget_probe_eq (K : ℝ) : clockBudget K 4 1 2 = 2 * K := by
  rw [clockBudget_explicit, logb_two_probe]
  norm_num
  ring

theorem spaceBudget_probe :
    spaceBudget (countingK18 1) 4 1 2 = 4 * 10 ^ 24 := by
  rw [spaceBudget_probe_eq]
  exact congrArg (fun x => 4 * x) D02Assembly19AtPublication.countingK18_at_one

theorem clockBudget_probe :
    clockBudget (countingK18 1) 4 1 2 = 2 * 10 ^ 24 := by
  rw [clockBudget_probe_eq]
  exact congrArg (fun x => 2 * x) D02Assembly19AtPublication.countingK18_at_one

end DynApproxIdx.Main.Wave25Pin

namespace DynApproxIdx.Main.D02Assembly20At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.Wave25Pin

/-- D02 close at the 20 layer: the pinned residual implies the mission target. -/
theorem solution (h : UniformFinalPerScaleHandlerRunResidual20At) :
    NativeFixedScaleHandlers.UniformSupport :=
  uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual h

end DynApproxIdx.Main.D02Assembly20At

/-! Top-level mirror of the closing reduction at the 20 layer, for `/verify`. -/
theorem solution (h : DynApproxIdx.Main.Wave25Pin.UniformFinalPerScaleHandlerRunResidual20At) :
    DynApproxIdx.Main.NativeFixedScaleHandlers.UniformSupport :=
  DynApproxIdx.Main.D02Assembly20At.solution h

#print axioms solution
#print sorries solution
#print axioms DynApproxIdx.Main.Wave25Pin.uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
#print axioms DynApproxIdx.Main.Wave25Pin.pinned_persistent
#print axioms DynApproxIdx.Main.Wave25Pin.finalHandlerRuns20_of_finalHandlerRuns19
#print axioms DynApproxIdx.Main.Wave25Pin.uniformSupport_of_19_runs_and_RunKeepsArena
#print sorries DynApproxIdx.Main.Wave25Pin.uniformSupport_of_19_runs_and_RunKeepsArena
#print axioms DynApproxIdx.Main.Wave25Pin.ledger_live_at_arena
#print axioms DynApproxIdx.Main.Wave25Pin.arenaSize_probe
#print axioms DynApproxIdx.Main.Wave25Pin.spaceBudget_probe
#print axioms DynApproxIdx.Main.Wave25Pin.clockBudget_probe
