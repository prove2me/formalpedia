-- Prove2me | solution 1 for DynApproxIdx.Main.Wave13Recompression.exists_native_finished_windows_at_standard_height
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T00:00:47.068929+00:00
-- url     : https://prove2.me/submissions/4b55efab-b626-4be3-a40b-8dfe282d972e

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
import Mathlib.Util.PrintSorries

/-!
# Shared recompression gives one schedule for all text windows

This file separates the purely combinatorial part from the use of the
platform's Proved `fixed_workload_parse_depth` theorem. In particular, the
only declarations below containing `sorry` are the explicitly identified
platform import stubs.
-/

namespace DynApproxIdx.Main

namespace Wave13Recompression

open IndexedFragmentKeys

/-- Execute the extracted shared run/half rounds on a forest. -/
def compressForest (f : ParseForest) : List (Finset ParseSymbol) → ParseForest
  | [] => f
  | S :: ss => compressForest (nextForest f S) ss

/-- The corresponding alternating individual passes. -/
def passList : List (Finset ParseSymbol) → List FragmentPass
  | [] => []
  | S :: ss => .runs :: .half S :: passList ss

/-- Expand the finite list to a functional schedule. The parity formula is
used both inside and outside the finite list, so the global alternation proof
is definitional rather than an extension patch. -/
def schedule (ss : List (Finset ParseSymbol)) (j : ℕ) : FragmentPass :=
  if j % 2 = 0 then .runs else .half (ss.getD (j / 2) ∅)

open DynApproxIdx.Main.QuerySchedule

lemma depthTail_le_one : ∀ (r : ℕ) (f : ParseForest), depthTail r f ≤ 1 := by
  intro r
  induction r with
  | zero =>
      intro f
      simp only [depthTail]
      split_ifs <;> norm_num
  | succ r ih =>
      intro f
      simp only [depthTail]
      have hcard : (0 : ℚ) < ((forestAlphabet f).powerset.card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
      apply (div_le_iff₀ hcard).2
      calc
        (∑ side ∈ (forestAlphabet f).powerset,
            depthTail r (nextForest f side)) ≤
            ∑ _side ∈ (forestAlphabet f).powerset, (1 : ℚ) := by
          exact Finset.sum_le_sum fun side _hs => ih (nextForest f side)
        _ = ((forestAlphabet f).powerset.card : ℚ) := by simp
        _ = 1 * ((forestAlphabet f).powerset.card : ℚ) := by ring

lemma exists_side_of_depthTail_lt_one {r : ℕ} {f : ParseForest}
    (h : depthTail (r + 1) f < 1) :
    ∃ S ∈ (forestAlphabet f).powerset, depthTail r (nextForest f S) < 1 := by
  simp only [depthTail] at h
  have hcard : (0 : ℚ) < ((forestAlphabet f).powerset.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  by_contra! hn
  have hterm : ∀ S ∈ (forestAlphabet f).powerset,
      depthTail r (nextForest f S) = 1 := by
    intro S hS
    exact le_antisymm (depthTail_le_one r _) (hn S hS)
  have hsum : (∑ S ∈ (forestAlphabet f).powerset,
      depthTail r (nextForest f S)) = ((forestAlphabet f).powerset.card : ℚ) := by
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hsum, div_self (ne_of_gt hcard)] at h
  exact (lt_irrefl 1 h)

lemma exists_compressForest {r : ℕ} {f : ParseForest}
    (h : depthTail r f < 1) :
    ∃ ss : List (Finset ParseSymbol), ss.length = r ∧
      forestEdges (compressForest f ss) = 0 := by
  induction r generalizing f with
  | zero =>
      refine ⟨[], rfl, ?_⟩
      simp only [depthTail] at h
      change forestEdges f = 0
      by_cases hf : 0 < forestEdges f
      · simp [hf] at h
      · exact Nat.eq_zero_of_not_pos hf
  | succ r ih =>
      obtain ⟨S, hS, htail⟩ := exists_side_of_depthTail_lt_one h
      obtain ⟨ss, hlen, hdone⟩ := ih htail
      exact ⟨S :: ss, by simp [hlen], hdone⟩

lemma forestEdges_eq_zero_iff {f : ParseForest} :
    forestEdges f = 0 ↔ ∀ s ∈ f, s.length ≤ 1 := by
  induction f with
  | nil => simp [forestEdges]
  | cons s f ih =>
      simp only [forestEdges, List.map_cons, List.sum_cons, List.mem_cons]
      constructor
      · intro h x hx
        have hs : s.length - 1 = 0 := by omega
        have hf : (f.map fun s => s.length - 1).sum = 0 := by omega
        rcases hx with rfl | hx
        · omega
        · exact ih.mp hf x hx
      · intro h
        have hs := h s (Or.inl rfl)
        have hf : forestEdges f = 0 := ih.mpr (fun x hx => h x (Or.inr hx))
        change s.length - 1 + (f.map fun s => s.length - 1).sum = 0
        change (f.map fun s => s.length - 1).sum = 0 at hf
        omega

lemma compressForest_eq_map (f : ParseForest) (ss : List (Finset ParseSymbol)) :
    compressForest f ss = f.map (fun s => topLayer s (passList ss)) := by
  induction ss generalizing f with
  | nil => simp [compressForest, passList, topLayer]
  | cons S ss ih =>
      simp only [compressForest, nextForest, passList, topLayer,
        FragmentPass.apply]
      rw [ih]
      simp only [List.map_map]
      rfl

lemma passList_length (ss : List (Finset ParseSymbol)) :
    (passList ss).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons S ss ih =>
      simp only [passList, List.length_cons, ih]
      omega

lemma schedule_kind (ss : List (Finset ParseSymbol)) (j : ℕ) :
    NativeParseInfo.kind (schedule ss j) =
      if j % 2 = 0 then NativeNumericFormation.Pass.runs
      else NativeNumericFormation.Pass.pairs := by
  by_cases h : j % 2 = 0 <;> simp [schedule, h, NativeParseInfo.kind]

lemma schedule_eq_getElem (ss : List (Finset ParseSymbol)) (j : ℕ)
    (hj : j < (passList ss).length) : schedule ss j = (passList ss)[j] := by
  induction ss generalizing j with
  | nil => simp [passList] at hj
  | cons S ss ih =>
      cases j with
      | zero => simp [schedule, passList]
      | succ j =>
          cases j with
          | zero => simp [schedule, passList]
          | succ j =>
              have hshift : schedule (S :: ss) (j + 2) = schedule ss j := by
                have hmod : (j + 2) % 2 = j % 2 := by omega
                have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
                simp [schedule, hmod, hdiv]
              rw [hshift]
              apply ih

lemma schedule_prefix (ss : List (Finset ParseSymbol)) :
    passPrefix (schedule ss) (passList ss).length = passList ss := by
  apply List.ext_getElem
  · simp [passPrefix]
  · intro j hj₁ hj₂
    simp only [passPrefix, List.getElem_map, List.getElem_range]
    exact schedule_eq_getElem ss j hj₂

lemma topLayer_append (s : List ParseSymbol) (a b : List FragmentPass) :
    topLayer s (a ++ b) = topLayer (topLayer s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons op a ih => exact ih (op.apply s)

lemma passPrefix_succ (ops : ℕ → FragmentPass) (H : ℕ) :
    passPrefix ops (H + 1) = passPrefix ops H ++ [ops H] := by
  simp [passPrefix, List.range_succ]

lemma levelText_eq_topLayer (ops : ℕ → FragmentPass)
    (source : List ParseSymbol) (H : ℕ) :
    NativeGoodTextImage.levelText ops source H =
      topLayer source (passPrefix ops H) := by
  induction H with
  | zero => rfl
  | succ H ih =>
      rw [passPrefix_succ, topLayer_append, ← ih]
      rfl

lemma topLayer_le_one_of_compressForest {f : ParseForest}
    {ss : List (Finset ParseSymbol)}
    (h : forestEdges (compressForest f ss) = 0) :
    ∀ s ∈ f, (topLayer s (passList ss)).length ≤ 1 := by
  intro s hs
  have hmem : topLayer s (passList ss) ∈ compressForest f ss := by
    rw [compressForest_eq_map]
    exact List.mem_map_of_mem hs
  exact forestEdges_eq_zero_iff.mp h _ hmem

lemma scale_pow_sixteen_le (s : ℕ) (hs : 2 ≤ s) :
    (s : ℚ) ^ 16 ≤ ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by
  have hspow : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
  calc
    (s : ℚ) ^ 16 ≤ ((2 ^ Nat.clog 2 s : ℕ) : ℚ) ^ 16 := by
      gcongr
    _ = ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by norm_cast

lemma recompression_numeric_bound_at_zero (s : ℕ) (hs : 2 ≤ s) :
    (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 < 1 := by
  let c := Nat.clog 2 s
  let q : ℚ := (3 / 4 : ℚ) ^ 48 * 2 ^ 16
  have hc : 0 < c := Nat.clog_pos (by decide) (by omega)
  have htwo : ((2 : ℚ) ^ c) ^ 16 = ((2 : ℚ) ^ 16) ^ c := by
    calc
      ((2 : ℚ) ^ c) ^ 16 = (2 : ℚ) ^ (c * 16) := (pow_mul _ _ _).symm
      _ = (2 : ℚ) ^ (16 * c) := by rw [Nat.mul_comm]
      _ = ((2 : ℚ) ^ 16) ^ c := pow_mul _ _ _
  have hfactor : (3 / 4 : ℚ) ^ (48 * c) * ((2 : ℚ) ^ c) ^ 16 = q ^ c := by
    rw [pow_mul, htwo]
    exact (mul_pow _ _ _).symm
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by norm_num [q]
  calc
    (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 ≤
        (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) *
          ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by
      exact mul_le_mul_of_nonneg_left (scale_pow_sixteen_le s hs) (by positivity)
    _ = q ^ c := hfactor
    _ ≤ q := pow_le_of_le_one hq0 hq1.le (Nat.ne_of_gt hc)
    _ < 1 := hq1

lemma workload_depthTail_zero_lt_one {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    depthTail (FixedScaleController.rounds 0 s) (workloadForest s σ) < 1 := by
  obtain ⟨-, -, hedges, -⟩ := fixed_workload_parse_depth k s 0 σ hk hσ
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hs : 2 ≤ s := by
    have hs' := hσ.2.1
    simp only [pow_one] at hpow
    omega
  have hdepth := (shared_recompression_depth (workloadForest s σ)
    (FixedScaleController.rounds 0 s)).2
  have hedgesq : (forestEdges (workloadForest s σ) : ℚ) ≤ (s : ℚ) ^ 16 := by
    exact_mod_cast hedges
  have hr : FixedScaleController.rounds 0 s = 48 * Nat.clog 2 s := by
    simp only [FixedScaleController.rounds, Nat.zero_add]
    omega
  calc
    depthTail (FixedScaleController.rounds 0 s) (workloadForest s σ) ≤
        (3 / 4 : ℚ) ^ (FixedScaleController.rounds 0 s) *
          (forestEdges (workloadForest s σ) : ℚ) := hdepth
    _ ≤ (3 / 4 : ℚ) ^ (FixedScaleController.rounds 0 s) * (s : ℚ) ^ 16 := by
      gcongr
    _ = (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 := by
      rw [hr]
    _ < 1 := recompression_numeric_bound_at_zero s hs

/-- One schedule simultaneously compresses every clipped fragment of every
text version.  Its number of individual passes is `levels 1 s`, and its kind
alternation is exactly the native initialization requirement. -/
theorem exists_schedule_for_restricted_workload {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (passPrefix ops (FixedScaleController.levels 1 s)).length =
        FixedScaleController.levels 1 s ∧
      ∀ i ≤ σ.length, ∀ P : List ℕ,
        (topLayer ((textAt σ i).map ParseSymbol.letter)
          (passPrefix ops (FixedScaleController.levels 1 s))).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k))))
            (passPrefix ops (FixedScaleController.levels 1 s))).length ≤ 1 := by
  obtain ⟨hforest, -, -, htail⟩ := fixed_workload_parse_depth k s 1 σ hk hσ
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hs : 2 ≤ s := by
    have hs' := hσ.2.1
    simp only [pow_one] at hpow
    omega
  have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  have htail' : depthTail (FixedScaleController.rounds 1 s)
      (workloadForest s σ) < 1 := by
    calc
      depthTail (FixedScaleController.rounds 1 s) (workloadForest s σ) ≤
          1 / (s : ℚ) := by
        simpa [FixedScaleController.rounds] using htail
      _ < 1 := by
        rw [div_lt_one hspos]
        exact_mod_cast (show 1 < s by omega)
  obtain ⟨ss, hlen, hdone⟩ := exists_compressForest htail'
  have hpasslen : (passList ss).length = FixedScaleController.levels 1 s := by
    rw [passList_length, hlen]
    rfl
  refine ⟨schedule ss, schedule_kind ss, ?_, ?_⟩
  · simp [passPrefix]
  · have hprefix : passPrefix (schedule ss) (FixedScaleController.levels 1 s) =
        passList ss := by
      rw [← hpasslen]
      exact schedule_prefix ss
    rw [hprefix]
    intro i h_i P
    have hfullmem : (textAt σ i).map ParseSymbol.letter ∈ workloadForest s σ := by
      have h := hforest i h_i (textAt σ i) (by simp)
        0 (textAt σ i).length (by omega) (by omega)
      simpa [PMEdits.Main.frag] using h
    have hfull := topLayer_le_one_of_compressForest hdone _ hfullmem
    refine ⟨hfull, ?_⟩
    intro lo hi hlo hhi
    have hzlo : lo ≤ min (textAt σ i).length (hi + (P.length - k)) := by omega
    have hz : min (textAt σ i).length (hi + (P.length - k)) ≤
        (textAt σ i).length := by omega
    have hmem := hforest i h_i (textAt σ i) (by simp) lo
      (min (textAt σ i).length (hi + (P.length - k))) hzlo hz
    have hmem' : layerSlice ((textAt σ i).map ParseSymbol.letter) lo
        (min (textAt σ i).length (hi + (P.length - k))) ∈ workloadForest s σ := by
      simpa [layerSlice, PMEdits.Main.frag, List.map_drop, List.map_take] using hmem
    exact topLayer_le_one_of_compressForest hdone _ hmem'

/-- The same existence theorem at the settled padding zero. -/
theorem exists_schedule_for_restricted_workload_zero {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (passPrefix ops (FixedScaleController.levels 0 s)).length =
        FixedScaleController.levels 0 s ∧
      ∀ i ≤ σ.length, ∀ P : List ℕ,
        (topLayer ((textAt σ i).map ParseSymbol.letter)
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k))))
            (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1 := by
  obtain ⟨hforest, -, -, -⟩ := fixed_workload_parse_depth k s 0 σ hk hσ
  obtain ⟨ss, hlen, hdone⟩ := exists_compressForest
    (workload_depthTail_zero_lt_one hk hσ)
  have hpasslen : (passList ss).length = FixedScaleController.levels 0 s := by
    rw [passList_length, hlen]
    rfl
  refine ⟨schedule ss, schedule_kind ss, ?_, ?_⟩
  · simp [passPrefix]
  · have hprefix : passPrefix (schedule ss) (FixedScaleController.levels 0 s) =
        passList ss := by
      rw [← hpasslen]
      exact schedule_prefix ss
    rw [hprefix]
    intro i h_i P
    have hfullmem : (textAt σ i).map ParseSymbol.letter ∈ workloadForest s σ := by
      have h := hforest i h_i (textAt σ i) (by simp)
        0 (textAt σ i).length (by omega) (by omega)
      simpa [PMEdits.Main.frag] using h
    have hfull := topLayer_le_one_of_compressForest hdone _ hfullmem
    refine ⟨hfull, ?_⟩
    intro lo hi hlo hhi
    have hzlo : lo ≤ min (textAt σ i).length (hi + (P.length - k)) := by omega
    have hz : min (textAt σ i).length (hi + (P.length - k)) ≤
        (textAt σ i).length := by omega
    have hmem := hforest i h_i (textAt σ i) (by simp) lo
      (min (textAt σ i).length (hi + (P.length - k))) hzlo hz
    have hmem' : layerSlice ((textAt σ i).map ParseSymbol.letter) lo
        (min (textAt σ i).length (hi + (P.length - k))) ∈ workloadForest s σ := by
      simpa [layerSlice, PMEdits.Main.frag, List.map_drop, List.map_take] using hmem
    exact topLayer_le_one_of_compressForest hdone _ hmem'

/-- At the standard height, the native semantic level recursion supplies the
literal `finished` and `windows` propositions used by `PreparedTextIndex`.
No ad-hoc per-window schedule appears: every window uses the one functional
schedule chosen for the whole restricted workload. -/
theorem solution_internal {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      ∀ i ≤ σ.length, ∀ P : List ℕ,
        let passes := passPrefix ops (FixedScaleController.levels 0 s)
        let TL := NativeGoodTextImage.levelText ops ((textAt σ i).map ParseSymbol.letter)
        (TL passes.length).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k)))) passes).length ≤ 1 := by
  obtain ⟨ops, hkind, hlen, h⟩ := exists_schedule_for_restricted_workload_zero hk hσ
  refine ⟨ops, hkind, ?_⟩
  intro i hi P
  obtain ⟨hfull, hwin⟩ := h i hi P
  refine ⟨?_, hwin⟩
  rw [levelText_eq_topLayer]
  simpa only [hlen] using hfull

end Wave13Recompression
end DynApproxIdx.Main



open DynApproxIdx.Main DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NativeParseInfo
     DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeGoodTextImage
     DynApproxIdx.Main.QuerySchedule DynApproxIdx.Main.FixedScaleController in
theorem solution {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      ∀ i ≤ σ.length, ∀ P : List ℕ,
        let passes := passPrefix ops (FixedScaleController.levels 0 s)
        let TL := NativeGoodTextImage.levelText ops ((textAt σ i).map ParseSymbol.letter)
        (TL passes.length).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k)))) passes).length ≤ 1 :=
  DynApproxIdx.Main.Wave13Recompression.solution_internal hk hσ
