-- Prove2me | Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
-- name    : DSubmissionMultiscalePlanTreeFacts2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:03:58.869105+00:00
-- url     : https://prove2.me/theorems/9f6b34ac-3d72-5f5c-891a-13b30d865cf3
-- title:
--   D module Submission.Multiscale.PlanTreeFacts
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9c.hex_f9.Def_DSubmissionMultiscalePlanTrees2
import Definitions.hex_64.hex_9f.Def_DSubmissionMultiscaleTreeValue
import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2
import Definitions.hex_f8.hex_a0.Def_DSubmissionMultiscaleFreeBundleZero
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # Structure of the plan trees

The ingress tree tables of `PlanTrees` have the shape `TreeValue.ingress_value`
needs. A node `(v, cs)` at level `n` has root `labelCode v`, and its path picks are
the blue out-slot axes of blocks `< n` under the states `cs`. The egress paths below
a node `(w, cs)` at stage `n` (level `d - n`) are exactly the leaves extending
`cs`. Their picks are the red out-slot axes of blocks `≥ d - n`. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open Multiscale.Transport Multiscale.RectangleBits
open AdaptiveDFT.PairedWalshProduct (PackedHalf)
noncomputable section

variable (S : Shape) (B : S.Banks) (m : ℕ)

/-- The union of the flag picks of blocks `j ∈ [lo, hi)`. -/
def pathPick (want : F) (cs : List BState) (v : S.Label) (lo hi : ℕ) (i : ℕ) : Bool :=
  ((List.range hi).filter (lo ≤ ·)).any fun j =>
    LinearBundleRAM.selected (flags S B m want j (cs.getD j (0,0,0)) v) i

/-- Partial sums over the positions below `k`. -/
def psum (g : Fin S.L → ℕ) (k : ℕ) : ℕ := ∑ q ∈ univ.filter (fun q : Fin S.L => q.val < k), g q

theorem psum_succ (g : Fin S.L → ℕ) (k : ℕ) :
    psum S g (k+1) = psum S g k + (if h : k < S.L then g ⟨k, h⟩ else 0) := by
  unfold psum
  split_ifs with h
  · have : univ.filter (fun q : Fin S.L => q.val < k+1) =
        insert ⟨k, h⟩ (univ.filter fun q : Fin S.L => q.val < k) := by
      ext x; simp [Fin.ext_iff]; omega
    rw [this, sum_insert (by simp), add_comm]
  · have : univ.filter (fun q : Fin S.L => q.val < k+1) = univ.filter fun q : Fin S.L => q.val < k := by
      ext x; simp; have := x.isLt; omega
    rw [this, add_zero]

theorem psum_univ (g : Fin S.L → ℕ) : psum S g S.L = ∑ q, g q := by
  unfold psum; congr 1; ext x; simp

theorem off_eq (p : Fin S.L) : S.off p = psum S S.r p.val := by
  unfold off psum; rfl

theorem psum_mono (g : Fin S.L → ℕ) {j k : ℕ} (h : j ≤ k) : psum S g j ≤ psum S g k := by
  unfold psum
  exact sum_le_sum_of_subset (fun x => by simp; omega)

/-- The low digits of a code. -/
theorem low_lt (a : Fin S.L → ℕ) (ha : ∀ q, a q < 2 ^ S.r q) (k : ℕ) :
    psum S (fun q => a q * 2 ^ S.off q) k < 2 ^ psum S S.r k := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    rw [psum_succ, psum_succ]
    split_ifs with h
    · rw [pow_add, ← off_eq S ⟨k, h⟩]
      have h1 := ha ⟨k, h⟩
      have : (a ⟨k,h⟩ + 1) * 2 ^ S.off ⟨k,h⟩ ≤ 2 ^ S.r ⟨k,h⟩ * 2 ^ S.off ⟨k,h⟩ :=
        Nat.mul_le_mul_right _ h1
      rw [off_eq S ⟨k,h⟩] at this ⊢
      nlinarith
    · simpa using ih

/-! ## Labels -/

theorem labels_length : (S.labels).length = 2 ^ S.labelBits := by
  simp [labels]

theorem loc_lt' (v : S.Label) (q : Fin S.L) : (bits (S.r q)).loc (v q) < 2 ^ S.r q := by
  simpa using (bits (S.r q)).bd (v q)

theorem labelCode_lt (v : S.Label) : S.labelCode v < 2 ^ S.labelBits := by
  have := low_lt S (fun q => (bits (S.r q)).loc (v q)) (loc_lt' S v) S.L
  rwa [psum_univ, psum_univ] at this

/-- Digit extraction from a mixed-radix code. -/
theorem digit (a : Fin S.L → ℕ) (ha : ∀ q, a q < 2 ^ S.r q) (p : Fin S.L) :
    (∑ q, a q * 2 ^ S.off q) / 2 ^ S.off p % 2 ^ S.r p = a p := by
  have hsplit : ∑ q, a q * 2 ^ S.off q =
      psum S (fun q => a q * 2 ^ S.off q) p.val + a p * 2 ^ S.off p +
        ∑ q ∈ univ.filter (fun q : Fin S.L => p.val + 1 ≤ q.val), a q * 2 ^ S.off q := by
    rw [← sum_filter_add_sum_filter_not univ (fun q : Fin S.L => q.val < p.val)]
    have : univ.filter (fun q : Fin S.L => ¬ q.val < p.val) =
        insert p (univ.filter fun q : Fin S.L => p.val + 1 ≤ q.val) := by
      ext x; simp [Fin.ext_iff]; omega
    rw [this, sum_insert (by simp), psum, add_assoc]
  have hlow := low_lt S a ha p.val
  rw [← off_eq] at hlow
  have hdvd : 2 ^ S.off p * 2 ^ S.r p ∣
      ∑ q ∈ univ.filter (fun q : Fin S.L => p.val + 1 ≤ q.val), a q * 2 ^ S.off q := by
    apply dvd_sum
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    apply Dvd.dvd.mul_left
    rw [← pow_add]
    apply pow_dvd_pow
    have h1 := psum_mono S S.r hq
    rw [psum_succ, dif_pos p.isLt, ← off_eq, ← off_eq] at h1
    exact h1
  obtain ⟨C, hC⟩ := hdvd
  rw [hsplit, hC, add_assoc, mul_comm (a p), mul_assoc, ← mul_add, add_comm,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow, add_zero,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha p)]

theorem labelOf_labelCode (v : S.Label) : S.labelOf (S.labelCode v) = v := by
  funext p
  apply (bits (S.r p)).inj
  simp only [labelOf, labelCode]
  rw [RAM.bitsOf_loc, digit S _ (loc_lt' S v)]

theorem labelCode_labelOf (n : ℕ) (hn : n < 2 ^ S.labelBits) : S.labelCode (S.labelOf n) = n := by
  have key : ∀ k, psum S (fun q => (bits (S.r q)).loc (S.labelOf n q) * 2 ^ S.off q) k =
      n % 2 ^ psum S S.r k := by
    intro k
    induction k with
    | zero => simp [psum, Nat.mod_one]
    | succ k ih =>
      rw [psum_succ, psum_succ, ih]
      split_ifs with h
      · simp only [labelOf, RAM.bitsOf_loc]
        rw [pow_add, Nat.mod_mul, off_eq S ⟨k, h⟩, mul_comm]
      · simp
  have := key S.L
  rw [psum_univ, psum_univ] at this
  rw [labelCode, this]
  exact Nat.mod_eq_of_lt hn

/-! ## Levels -/

theorem zipIdx_flatMap_length {α β γ : Type*} (L : List α) (g : α → List β) (h : α → β → γ) (k : ℕ) :
    ((L.zipIdx k).flatMap fun x => (g x.1).map fun _ => x.2).length =
      (L.flatMap fun a => (g a).map (h a)).length := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
    simp

theorem zipIdx_flatMap_getD {α β γ : Type*} (L : List α) (g : α → List β) (h : α → β → γ) (k : ℕ)
    (e : ℕ) (he : e < (L.flatMap fun a => (g a).map (h a)).length) (dα : α) (dγ : γ) :
    ∃ j < L.length, ∃ b ∈ g (L.getD j dα),
      ((L.zipIdx k).flatMap fun x => (g x.1).map fun _ => x.2).getD e 0 = j + k ∧
      (L.flatMap fun a => (g a).map (h a)).getD e dγ = h (L.getD j dα) b := by
  induction L generalizing k e with
  | nil => simp at he
  | cons a L ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons] at he ⊢
    by_cases h1 : e < (g a).length
    · refine ⟨0, by simp, (g a)[e], by simp, ?_, ?_⟩
      · rw [List.getD_append _ _ _ _ (by simpa using h1)]
        simp [h1]
      · rw [List.getD_append _ _ _ _ (by simpa using h1)]
        simp [h1]
    · have h2 : e - (g a).length < (L.flatMap fun a => (g a).map (h a)).length := by
        simp only [List.length_append, List.length_map] at he; omega
      obtain ⟨j, hj, b, hb, e1, e2⟩ := ih (k+1) _ h2
      refine ⟨j+1, by simpa using hj, b, by simpa using hb, ?_, ?_⟩
      · rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
        simp only [List.length_map]
        rw [e1]; omega
      · rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
        simpa using e2

theorem getD_concat_lt {α : Type*} (cs : List α) (c d : α) {i : ℕ} (h : i < cs.length) :
    (cs ++ [c]).getD i d = cs.getD i d := List.getD_append _ _ _ _ h

theorem getD_concat_len {α : Type*} (cs : List α) (c d : α) :
    (cs ++ [c]).getD cs.length d = c := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem exists_concat {α : Type*} (cs : List α) {n : ℕ} (h : cs.length = n + 1) :
    ∃ cs' c, cs = cs' ++ [c] ∧ cs'.length = n := by
  rcases List.eq_nil_or_concat cs with rfl | ⟨cs', c, rfl⟩
  · simp at h
  · exact ⟨cs', c, List.concat_eq_append .., by simpa using h⟩

theorem mem_labels_of_code (v : S.Label) : v ∈ S.labels := by
  simp only [labels, List.mem_map, List.mem_range]
  exact ⟨S.labelCode v, S.labelCode_lt v, S.labelOf_labelCode v⟩

theorem labels_nodup_of_code : (S.labels).Nodup :=
  List.nodup_range.map_on fun x hx y hy h => by
    rw [← S.labelCode_labelOf x (by simpa using hx), ← S.labelCode_labelOf y (by simpa using hy), h]

theorem mem_level (ok : ℕ → BState → S.Label → Bool) (n : ℕ) (v : S.Label) (cs : List BState) :
    (v, cs) ∈ S.level B ok n ↔
      cs.length = n ∧ ∀ i < n, cs.getD i (0,0,0) ∈ states S B i ∧ ok i (cs.getD i (0,0,0)) v = true := by
  induction n generalizing cs with
  | zero =>
    simp only [level, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨w, _, rfl, rfl⟩; simp
    · rintro ⟨h, -⟩
      exact ⟨v, S.mem_labels_of_code v, rfl, (List.length_eq_zero_iff.mp h).symm⟩
  | succ n ih =>
    simp only [level, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨w, cs'⟩, hw, c, ⟨hc, hok⟩, h1, h2⟩
      dsimp only at hw hok h1 h2
      subst h1 h2
      obtain ⟨hl, hall⟩ := (ih cs').mp hw
      refine ⟨by simp [hl], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [getD_concat_lt _ _ _ (by omega)]; exact hall i hi
      · rw [hi, ← hl, getD_concat_len, hl]; exact ⟨hc, hok⟩
    · rintro ⟨hl, hall⟩
      obtain ⟨cs', c, rfl, hl'⟩ := exists_concat cs hl
      refine ⟨(v, cs'), (ih cs').mpr ⟨hl', fun i hi => ?_⟩, c, ?_, rfl, rfl⟩
      · have := hall i (by omega)
        rwa [getD_concat_lt _ _ _ (by omega)] at this
      · have := hall cs'.length (by omega)
        rw [getD_concat_len] at this
        rw [← hl']; exact this

theorem states_nodup (i : ℕ) : (states S B i).Nodup := by
  unfold states
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => List.nodup_range.map fun x y h => by simpa using h,
      List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨_, _, rfl⟩ := hxa
    obtain ⟨_, _, h⟩ := hxb
    simp at h; exact hab h.1.symm
  · intro x hxa hxb
    simp only [List.mem_flatMap, List.mem_map] at hxa hxb
    obtain ⟨_, _, _, _, rfl⟩ := hxa
    obtain ⟨_, _, _, _, h⟩ := hxb
    simp at h; exact hab h.1.symm

theorem level_nodup (ok : ℕ → BState → S.Label → Bool) (n : ℕ) : (S.level B ok n).Nodup := by
  induction n with
  | zero => exact S.labels_nodup_of_code.map fun x y h => by simpa using h
  | succ n ih =>
    simp only [level]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ((states_nodup S B n).filter _).map fun x y h => by simpa using h,
      ih.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨c, _, rfl⟩ := hxa
    obtain ⟨c', _, h⟩ := hxb
    simp only [Prod.mk.injEq] at h
    exact hab (Prod.ext h.1.symm (List.append_inj' h.2 rfl).1.symm)

theorem parents_length (ok : ℕ → BState → S.Label → Bool) (i : ℕ) :
    (S.parents B ok i).length = (S.level B ok (i+1)).length :=
  zipIdx_flatMap_length (S.level B ok i) (fun n => (states S B i).filter fun c => ok i c n.1)
    (fun (n : S.Node) (c : BState) => (n.1, n.2 ++ [c])) 0

theorem level_succ_getD (ok : ℕ → BState → S.Label → Bool) (i e : ℕ)
    (he : e < (S.level B ok (i+1)).length) :
    (S.parents B ok i).getD e 0 < (S.level B ok i).length ∧ ∃ c ∈ states S B i,
      ok i c ((S.level B ok i).getD ((S.parents B ok i).getD e 0) (S.labelOf 0, [])).1 = true ∧
      (S.level B ok (i+1)).getD e (S.labelOf 0, []) =
        (((S.level B ok i).getD ((S.parents B ok i).getD e 0) (S.labelOf 0, [])).1,
         ((S.level B ok i).getD ((S.parents B ok i).getD e 0) (S.labelOf 0, [])).2 ++ [c]) := by
  obtain ⟨j, hj, c, hc, e1, e2⟩ := zipIdx_flatMap_getD (S.level B ok i)
    (fun n => (states S B i).filter fun c => ok i c n.1) (fun n c => (n.1, n.2 ++ [c])) 0 e he
    (S.labelOf 0, []) (S.labelOf 0, [])
  have e1' : (S.parents B ok i).getD e 0 = j := e1
  rw [e1']
  rw [List.mem_filter] at hc
  exact ⟨hj, c, hc.1, hc.2, e2⟩

/-- The parent of a level-`(i+1)` node is the node with the last state removed. -/
theorem parent_node (ok : ℕ → BState → S.Label → Bool) (i e : ℕ) (he : e < (S.level B ok (i+1)).length) :
    let n := (S.level B ok (i+1)).getD e (S.labelOf 0, [])
    (S.parents B ok i).getD e 0 < (S.level B ok i).length ∧
      (S.level B ok i).getD ((S.parents B ok i).getD e 0) (S.labelOf 0, []) = (n.1, n.2.dropLast) := by
  obtain ⟨h1, c, -, -, h2⟩ := S.level_succ_getD B ok i e he
  refine ⟨h1, ?_⟩
  rw [h2, List.dropLast_concat]


/-! ## Ingress -/

theorem pathPick_iff (want : F) (cs : List BState) (v : S.Label) (lo hi i : ℕ) :
    S.pathPick B m want cs v lo hi i = true ↔
      ∃ j, lo ≤ j ∧ j < hi ∧ LinearBundleRAM.selected (flags S B m want j (cs.getD j (0,0,0)) v) i = true := by
  unfold pathPick
  simp only [List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, h2, h1, h3⟩
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, ⟨h2, h1⟩, h3⟩

theorem flags_blk {want : F} {j : ℕ} {c : BState} {v : S.Label} {i : ℕ}
    (h : LinearBundleRAM.selected (flags S B m want j c v) i = true) :
    ∃ q : Fin S.auxDim, q.val = i % (2 * S.H m) % S.H m - m ∧
      ∃ p y, S.auxIndex.symm q = .inl ⟨p, y⟩ ∧ S.blk p = j := by
  unfold LinearBundleRAM.selected flags at h
  rw [Tape.len_tab, Tape.look_tab] at h
  split_ifs at h with h0
  · unfold flag at h
    simp only at h
    split_ifs at h with h1
    · split at h
      · rename_i p y heq
        split_ifs at h with h2
        · exact ⟨_, rfl, p, y, heq, h2.1⟩
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem flags_blk_eq {want want' : F} {j j' : ℕ} {c c' : BState} {v v' : S.Label} {i : ℕ}
    (h : LinearBundleRAM.selected (flags S B m want j c v) i = true)
    (h' : LinearBundleRAM.selected (flags S B m want' j' c' v') i = true) : j = j' := by
  obtain ⟨q, hq, p, y, e, rfl⟩ := S.flags_blk B m h
  obtain ⟨q', hq', p', y', e', rfl⟩ := S.flags_blk B m h'
  have : q = q' := Fin.ext (hq.trans hq'.symm)
  subst this
  rw [e] at e'
  cases e'
  rfl

theorem ingressLevel_look (i e : ℕ) (he : e < (S.level B (srcOK S B) (i+1)).length) :
    TreeBundleRAM.parentAt (S.ingressLevel B m i) e = (S.parents B (srcOK S B) i).getD e 0 ∧
    TreeBundleRAM.flagsAt (S.ingressLevel B m i) e =
      flags S B m 1 i (((S.level B (srcOK S B) (i+1)).getD e (S.labelOf 0, [])).2.getLastD (0,0,0))
        ((S.level B (srcOK S B) (i+1)).getD e (S.labelOf 0, [])).1 := by
  simp [TreeBundleRAM.parentAt, TreeBundleRAM.flagsAt, ingressLevel, Tape.look_tab, he]

theorem ingress_shape (i e : ℕ) (he : e < (S.level B (srcOK S B) (i+1)).length) :
    TreeBundleRAM.parentAt (S.ingressLevel B m i) e < (S.level B (srcOK S B) i).length ∧
      (TreeBundleRAM.flagsAt (S.ingressLevel B m i) e).len = 2 * S.H m := by
  obtain ⟨h1, h2⟩ := S.ingressLevel_look B m i e he
  rw [h1, h2]
  exact ⟨(S.parent_node B _ i e he).1, Tape.len_tab _ _⟩

theorem getD_mem_level (ok : ℕ → BState → S.Label → Bool) (n e : ℕ) (he : e < (S.level B ok n).length) :
    (S.level B ok n).getD e (S.labelOf 0, []) ∈ S.level B ok n := by
  rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he

theorem pathPick_concat (want : F) (cs : List BState) (c : BState) (v : S.Label) (n : ℕ)
    (hl : cs.length = n) :
    S.pathPick B m want (cs ++ [c]) v 0 (n+1) =
      TreeKernel.union (LinearBundleRAM.selected (flags S B m want n c v)) (S.pathPick B m want cs v 0 n) := by
  funext i
  unfold TreeKernel.union
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, pathPick_iff, pathPick_iff]
  constructor
  · rintro ⟨j, -, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [getD_concat_lt _ _ _ (by omega)] at h
      exact Or.inr ⟨j, Nat.zero_le _, hj, h⟩
    · rw [← hl, getD_concat_len] at h; rw [← hl]; exact Or.inl h
  · rintro (h | ⟨j, -, hj, h⟩)
    · refine ⟨n, Nat.zero_le _, by omega, ?_⟩
      rw [← hl, getD_concat_len]; rw [← hl] at h; exact h
    · refine ⟨j, Nat.zero_le _, by omega, ?_⟩
      rw [getD_concat_lt _ _ _ (by omega)]; exact h

theorem ingress_path (n e : ℕ) (he : e < (S.level B (srcOK S B) n).length) :
    let nd := (S.level B (srcOK S B) n).getD e (S.labelOf 0, [])
    TreeValue.rootOf (S.ingressLevel B m) n e = S.labelCode nd.1 ∧
      TreeValue.picksOf (S.ingressLevel B m) n e = S.pathPick B m 1 nd.2 nd.1 0 n := by
  induction n generalizing e with
  | zero =>
    have he' : e < 2 ^ S.labelBits := by simpa [level, labels] using he
    have : (S.level B (srcOK S B) 0).getD e (S.labelOf 0, []) = (S.labelOf e, []) := by
      simp [level, labels, he']
    simp only [this]
    refine ⟨(S.labelCode_labelOf e he').symm, ?_⟩
    funext i
    simp [TreeValue.picksOf, pathPick]
  | succ n ih =>
    obtain ⟨h1, c, -, -, h2⟩ := S.level_succ_getD B _ n e he
    obtain ⟨hp, hf⟩ := S.ingressLevel_look B m n e he
    obtain ⟨ih1, ih2⟩ := ih _ h1
    set P := (S.level B (srcOK S B) n).getD ((S.parents B (srcOK S B) n).getD e 0) (S.labelOf 0, [])
      with hP
    have hl : P.2.length = n := ((S.mem_level B _ n P.1 P.2).mp (S.getD_mem_level B _ n _ h1)).1
    simp only [TreeValue.rootOf, TreeValue.picksOf, hp, hf, h2, ih1, ih2]
    rw [List.getLastD_concat, pathPick_concat S B m _ _ _ _ _ hl]
    exact ⟨trivial, rfl⟩

theorem ingress_disjoint (n e : ℕ) (he : e < (S.level B (srcOK S B) (n+1)).length) (i : ℕ)
    (hi : LinearBundleRAM.selected (TreeBundleRAM.flagsAt (S.ingressLevel B m n) e) i = true) :
    TreeValue.picksOf (S.ingressLevel B m) n (TreeBundleRAM.parentAt (S.ingressLevel B m n) e) i = false := by
  obtain ⟨hp, hf⟩ := S.ingressLevel_look B m n e he
  have h1 := (S.parent_node B _ n e he).1
  rw [hf] at hi
  rw [hp, (S.ingress_path B m n _ h1).2]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j, -, hj, h⟩ := (pathPick_iff S B m _ _ _ _ _ _).mp h
  have := S.flags_blk_eq B m hi h
  omega

/-! ## Egress -/

def egressDs (n : ℕ) : Tape TreeBundleRAM.Descriptor.T := S.egressLevel B m (S.d - 1 - n)
def egressDirs (n : ℕ) : AdaptiveDFT.RectangleBankAccumulationRAM.Lists := S.egressFold B (S.d - 1 - n)

/-- The children of a node `e` of egress level `k`. -/
def kidsOf (k e : ℕ) : List ℕ :=
  (List.range (S.parents B (dstOK S B) k).length).filter fun c => (S.parents B (dstOK S B) k).getD c 0 == e

theorem egressLevel_look (i e : ℕ) (he : e < (S.level B (dstOK S B) (i+1)).length) :
    TreeBundleRAM.parentAt (S.egressLevel B m i) e = e ∧
    TreeBundleRAM.flagsAt (S.egressLevel B m i) e =
      flags S B m 0 i (((S.level B (dstOK S B) (i+1)).getD e (S.labelOf 0, [])).2.getLastD (0,0,0))
        ((S.level B (dstOK S B) (i+1)).getD e (S.labelOf 0, [])).1 := by
  unfold TreeBundleRAM.parentAt TreeBundleRAM.flagsAt egressLevel
  rw [Tape.look_tab, if_pos he]
  exact ⟨rfl, rfl⟩

theorem egressFold_look (k e : ℕ) (he : e < (S.level B (dstOK S B) k).length) :
    (S.egressFold B k).look e (Tape.empty _) =
      Tape.tab (S.kidsOf B k e).length fun j => (0, (S.kidsOf B k e).getD j 0) := by
  unfold egressFold
  rw [Tape.look_tab, if_pos he]
  rfl

theorem egressFold_len (k : ℕ) : (S.egressFold B k).len = (S.level B (dstOK S B) k).length := by
  unfold egressFold; exact Tape.len_tab _ _

theorem kidsOf_lt (k e j : ℕ) (hj : j < (S.kidsOf B k e).length) :
    (S.kidsOf B k e).getD j 0 < (S.level B (dstOK S B) (k+1)).length ∧
      (S.parents B (dstOK S B) k).getD ((S.kidsOf B k e).getD j 0) 0 = e := by
  have hm : (S.kidsOf B k e).getD j 0 ∈ S.kidsOf B k e := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  generalize (S.kidsOf B k e).getD j 0 = x at hm ⊢
  unfold kidsOf at hm
  rw [List.mem_filter, List.mem_range, parents_length] at hm
  exact ⟨hm.1, by simpa using hm.2⟩

theorem egress_shape (n e : ℕ) (hn : n < S.d) (he : e < (S.level B (dstOK S B) (S.d - n)).length) :
    (S.egressDs B m n).len = (S.level B (dstOK S B) (S.d - n)).length ∧
      TreeBundleRAM.parentAt (S.egressDs B m n) e = e ∧
      (TreeBundleRAM.flagsAt (S.egressDs B m n) e).len = 2 * S.H m := by
  have hk : S.d - n = (S.d - 1 - n) + 1 := by omega
  rw [hk] at he ⊢
  obtain ⟨h1, h2⟩ := S.egressLevel_look B m _ e he
  refine ⟨by unfold egressDs egressLevel; exact Tape.len_tab _ _, h1, ?_⟩
  unfold egressDs; rw [h2, flags, Tape.len_tab]

theorem egress_dirs (n : ℕ) (hn : n < S.d) :
    (S.egressDirs B n).len = (S.level B (dstOK S B) (S.d - (n+1))).length ∧
    ∀ e < (S.egressDirs B n).len, ∀ j < ((S.egressDirs B n).look e (Tape.empty _)).len,
      (((S.egressDirs B n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
      (((S.egressDirs B n).look e (Tape.empty _)).look j (0,0)).2 <
        (S.level B (dstOK S B) (S.d - n)).length := by
  have hk : S.d - n = (S.d - 1 - n) + 1 := by omega
  have hk' : S.d - (n+1) = S.d - 1 - n := by omega
  unfold egressDirs
  rw [egressFold_len, hk', hk]
  refine ⟨rfl, fun e he j hj => ?_⟩
  rw [egressFold_look S B _ e he] at hj ⊢
  rw [Tape.len_tab] at hj
  rw [Tape.look_tab, if_pos hj]
  exact ⟨rfl, (S.kidsOf_lt B _ e j hj).1⟩

theorem getD_inj {α : Type*} {L : List α} (hL : L.Nodup) {d : α} {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) (h : L.getD a d = L.getD b d) : a = b := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
  exact (hL.getElem_inj_iff).mp h

theorem sum_range_getD_toFinset (K : List ℕ) (hK : K.Nodup) (f : ℕ → ℂ) :
    ∑ j ∈ range K.length, f (K.getD j 0) = ∑ c ∈ K.toFinset, f c := by
  rw [List.sum_toFinset _ hK]
  clear hK
  induction K with
  | nil => simp
  | cons a K ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

theorem pathPick_lo (want : F) (cs : List BState) (v : S.Label) (k hi : ℕ) (hk : k < hi) :
    TreeKernel.union (LinearBundleRAM.selected (flags S B m want k (cs.getD k (0,0,0)) v))
      (S.pathPick B m want cs v (k+1) hi) = S.pathPick B m want cs v k hi := by
  funext i
  unfold TreeKernel.union
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, pathPick_iff, pathPick_iff]
  constructor
  · rintro (h | ⟨j, h1, h2, h⟩)
    · exact ⟨k, le_rfl, hk, h⟩
    · exact ⟨j, by omega, h2, h⟩
  · rintro ⟨j, h1, h2, h⟩
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · exact Or.inr ⟨j, h1, h2, h⟩
    · exact Or.inl h

theorem pathPick_empty (want : F) (cs : List BState) (v : S.Label) (hi : ℕ) :
    S.pathPick B m want cs v hi hi = fun _ => false := by
  funext i
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j, h1, h2, -⟩ := (pathPick_iff S B m _ _ _ _ _ _).mp h
  omega

theorem level_length (ok : ℕ → BState → S.Label → Bool) (n : ℕ) (x : S.Node) (hx : x ∈ S.level B ok n) :
    x.2.length = n := ((S.mem_level B ok n x.1 x.2).mp hx).1

theorem mem_kidsOf (k e c : ℕ) :
    c ∈ S.kidsOf B k e ↔
      c < (S.level B (dstOK S B) (k+1)).length ∧ (S.parents B (dstOK S B) k).getD c 0 = e := by
  unfold kidsOf
  rw [List.mem_filter, List.mem_range, parents_length, beq_iff_eq]

theorem take_dropLast {α : Type*} (l : List α) (k : ℕ) (h : k < l.length) :
    (l.take (k+1)).dropLast = l.take k := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega

/-- The paths below an egress node are the leaves extending its states. -/
theorem egress_paths (n e : ℕ) (hn : n ≤ S.d) (he : e < (S.level B (dstOK S B) (S.d - n)).length)
    (G : ℕ → (ℕ → Bool) → ℂ) :
    let nd := (S.level B (dstOK S B) (S.d - n)).getD e (S.labelOf 0, [])
    let leaves := S.level B (dstOK S B) S.d
    ((TreeValue.paths (S.egressDs B m) (S.egressDirs B) n e).map fun lp => G lp.1 lp.2).sum =
      ∑ l ∈ (range leaves.length).filter (fun l =>
          (leaves.getD l (S.labelOf 0, [])).1 = nd.1 ∧ nd.2 <+: (leaves.getD l (S.labelOf 0, [])).2),
        G l (S.pathPick B m 0 (leaves.getD l (S.labelOf 0, [])).2 nd.1 (S.d - n) S.d) := by
  have hnd := S.level_nodup B (dstOK S B)
  induction n generalizing e G with
  | zero =>
    simp only [Nat.sub_zero] at he ⊢
    have hf : (range (S.level B (dstOK S B) S.d).length).filter (fun l =>
        ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).1 =
          ((S.level B (dstOK S B) S.d).getD e (S.labelOf 0, [])).1 ∧
        ((S.level B (dstOK S B) S.d).getD e (S.labelOf 0, [])).2 <+:
          ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2) = {e} := by
      ext l
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hl, h1, h2⟩
        have l1 := S.level_length B _ _ _ (S.getD_mem_level B _ _ _ hl)
        have l2 := S.level_length B _ _ _ (S.getD_mem_level B _ _ _ he)
        have := h2.eq_of_length (by rw [l1, l2])
        exact getD_inj (hnd _) hl he (Prod.ext h1 this.symm)
      · rintro rfl; exact ⟨he, rfl, List.prefix_refl _⟩
    rw [hf, sum_singleton, pathPick_empty]
    simp [TreeValue.paths]
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, S.d - (n+1) = k := ⟨_, rfl⟩
    have hk1 : S.d - n = k + 1 := by omega
    have hk2 : S.d - 1 - n = k := by omega
    have hkd : k < S.d := by omega
    simp only [hk1] at ih
    simp only [hk] at he ⊢
    have hdir : S.egressDirs B n = S.egressFold B k := by unfold egressDirs; rw [hk2]
    have hds : S.egressDs B m n = S.egressLevel B m k := by unfold egressDs; rw [hk2]
    set Lv := fun l => (S.level B (dstOK S B) S.d).getD l (S.labelOf 0, []) with hLv
    set Lk := fun e => (S.level B (dstOK S B) k).getD e (S.labelOf 0, []) with hLk
    set Lk1 := fun e => (S.level B (dstOK S B) (k+1)).getD e (S.labelOf 0, []) with hLk1
    set A := fun c => (range (S.level B (dstOK S B) S.d).length).filter (fun l =>
        (Lv l).1 = (Lk1 c).1 ∧ (Lk1 c).2 <+: (Lv l).2) with hA
    set Φ := fun l => G l (S.pathPick B m 0 (Lv l).2 (Lk e).1 k S.d) with hΦ
    have hlenLv : ∀ l < (S.level B (dstOK S B) S.d).length, (Lv l).2.length = S.d :=
      fun l hl => S.level_length B _ _ _ (S.getD_mem_level B _ _ _ hl)
    have hlenLk1 : ∀ c < (S.level B (dstOK S B) (k+1)).length, (Lk1 c).2.length = k+1 :=
      fun c hc => S.level_length B _ _ _ (S.getD_mem_level B _ _ _ hc)
    have hlenLk : ∀ c < (S.level B (dstOK S B) k).length, (Lk c).2.length = k :=
      fun c hc => S.level_length B _ _ _ (S.getD_mem_level B _ _ _ hc)
    -- the kids sum
    have step : ∀ c ∈ S.kidsOf B k e,
        (((TreeValue.paths (S.egressDs B m) (S.egressDirs B) n c).map fun lp =>
          (lp.1, TreeKernel.union (LinearBundleRAM.selected
            (TreeBundleRAM.flagsAt (S.egressDs B m n) c)) lp.2)).map fun lp => G lp.1 lp.2).sum =
          ∑ l ∈ A c, Φ l := by
      intro c hc
      obtain ⟨hc1, hpc⟩ := (S.mem_kidsOf B k e c).mp hc
      have hpar := S.parent_node B _ k c hc1
      simp only [hpc] at hpar
      obtain ⟨-, hpar⟩ := hpar
      rw [List.map_map]
      have := ih c (by omega) hc1 (fun l P => G l (TreeKernel.union (LinearBundleRAM.selected
            (TreeBundleRAM.flagsAt (S.egressDs B m n) c)) P))
      refine this.trans (sum_congr rfl fun l hl => ?_)
      rw [mem_filter, mem_range] at hl
      obtain ⟨hl, h1, h2⟩ := hl
      rw [hds, (S.egressLevel_look B m k c hc1).2]
      have hpk : (Lk e) = ((Lk1 c).1, (Lk1 c).2.dropLast) := hpar
      have hv : (Lk1 c).1 = (Lk e).1 := by rw [hpk]
      obtain ⟨cs', x, hcs, hl'⟩ := exists_concat (Lk1 c).2 (hlenLk1 c hc1)
      have hlast : (Lk1 c).2.getLastD (0,0,0) = (Lv l).2.getD k (0,0,0) := by
        obtain ⟨t, ht⟩ := h2
        rw [← ht, hcs, List.getLastD_concat, List.getD_append _ _ _ _ (by simp [hl']), ← hl',
          getD_concat_len]
      change G l (TreeKernel.union (LinearBundleRAM.selected (flags S B m 0 k
        ((Lk1 c).2.getLastD (0,0,0)) (Lk1 c).1)) (S.pathPick B m 0 (Lv l).2 (Lk1 c).1 (k+1) S.d)) = Φ l
      rw [hlast, hv, pathPick_lo S B m _ _ _ _ _ hkd]
    rw [TreeValue.paths, TreeValue.sum_range_flatMap, hdir, S.egressFold_look B k e he, Tape.len_tab]
    have hstep : ∀ j ∈ range (S.kidsOf B k e).length,
        (((let c := ((Tape.tab (S.kidsOf B k e).length fun j => (0, (S.kidsOf B k e).getD j 0)).look j (0,0));
          (TreeValue.paths (S.egressDs B m) (S.egressDirs B) n c.2).map fun lp =>
            (lp.1, TreeKernel.union (LinearBundleRAM.selected
              (TreeBundleRAM.flagsAt (S.egressDs B m n) c.2)) lp.2))).map fun lp => G lp.1 lp.2).sum =
          (fun c => ∑ l ∈ A c, Φ l) ((S.kidsOf B k e).getD j 0) := by
      intro j hj
      rw [mem_range] at hj
      simp only [Tape.look_tab, if_pos hj]
      apply step
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    rw [sum_congr rfl hstep, sum_range_getD_toFinset (S.kidsOf B k e) (by unfold kidsOf; exact List.nodup_range.filter _)
      (fun c => ∑ l ∈ A c, Φ l)]
    have hdisj : (↑(S.kidsOf B k e).toFinset : Set ℕ).PairwiseDisjoint A := by
      intro c1 hc1 c2 hc2 hne
      rw [Finset.mem_coe, List.mem_toFinset] at hc1 hc2
      obtain ⟨hc1, -⟩ := (S.mem_kidsOf B k e c1).mp hc1
      obtain ⟨hc2, -⟩ := (S.mem_kidsOf B k e c2).mp hc2
      refine Finset.disjoint_left.mpr fun l h1 h2 => hne ?_
      simp only [hA, mem_filter, mem_range] at h1 h2
      have hp := List.prefix_of_prefix_length_le h1.2.2 h2.2.2
        (by rw [hlenLk1 c1 hc1, hlenLk1 c2 hc2])
      have := hp.eq_of_length (by rw [hlenLk1 c1 hc1, hlenLk1 c2 hc2])
      exact getD_inj (hnd _) hc1 hc2 (Prod.ext (h1.2.1.symm.trans h2.2.1) this)
    rw [← sum_biUnion hdisj]
    apply sum_congr _ (fun _ _ => rfl)
    ext l
    simp only [mem_biUnion, List.mem_toFinset, hA, mem_filter, mem_range]
    constructor
    · rintro ⟨c, hc, hl, h1, h2⟩
      obtain ⟨hc1, hpc⟩ := (S.mem_kidsOf B k e c).mp hc
      have hpar := (S.parent_node B _ k c hc1).2
      simp only [hpc] at hpar
      have hpk : (Lk e) = ((Lk1 c).1, (Lk1 c).2.dropLast) := hpar
      refine ⟨hl, ?_, ?_⟩
      · change (Lv l).1 = (Lk e).1; rw [hpk, h1]
      · change (Lk e).2 <+: (Lv l).2; rw [hpk]
        exact (List.dropLast_prefix _).trans h2
    · rintro ⟨hl, h1, h2⟩
      have hX := S.getD_mem_level B _ _ _ hl
      have hXl := hlenLv l hl
      have hY : ((Lv l).1, (Lv l).2.take (k+1)) ∈ S.level B (dstOK S B) (k+1) := by
        have hm := (S.mem_level B _ S.d (Lv l).1 (Lv l).2).mp hX
        refine (S.mem_level B _ (k+1) _ _).mpr ⟨by simp [hXl]; omega, fun i hi => ?_⟩
        have hti : ((Lv l).2.take (k+1)).getD i (0,0,0) = (Lv l).2.getD i (0,0,0) := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [hti]; exact hm.2 i (by omega)
      obtain ⟨c, hc1, hcY⟩ := List.getElem_of_mem hY
      have hLc : Lk1 c = ((Lv l).1, (Lv l).2.take (k+1)) := by
        change (S.level B (dstOK S B) (k+1)).getD c (S.labelOf 0, []) = _
        rw [List.getD_eq_getElem _ _ hc1, hcY]
      have hpn := S.parent_node B _ k c hc1
      obtain ⟨hp1, hp2⟩ := hpn
      have hpk : Lk ((S.parents B (dstOK S B) k).getD c 0) = ((Lk1 c).1, (Lk1 c).2.dropLast) := hp2
      have hek : Lk e = ((Lv l).1, (Lv l).2.take k) := by
        have h2' := List.prefix_iff_eq_take.mp h2
        rw [hlenLk e he] at h2'
        exact Prod.ext h1.symm h2'
      rw [hLc, take_dropLast _ _ (by omega), ← hek] at hpk
      have hpe := getD_inj (hnd _) hp1 he hpk
      refine ⟨c, (S.mem_kidsOf B k e c).mpr ⟨hc1, hpe⟩, hl, ?_, ?_⟩
      · rw [hLc]
      · rw [hLc]; exact List.take_prefix _ _

theorem paths_picks (n e : ℕ) (hn : n ≤ S.d) (he : e < (S.level B (dstOK S B) (S.d - n)).length) :
    ∀ lp ∈ TreeValue.paths (S.egressDs B m) (S.egressDirs B) n e, ∀ i, lp.2 i = true →
      ∃ j, S.d - n ≤ j ∧ ∃ c v, LinearBundleRAM.selected (flags S B m 0 j c v) i = true := by
  induction n generalizing e with
  | zero =>
    intro lp hlp i hi
    simp only [TreeValue.paths, List.mem_singleton] at hlp
    rw [hlp] at hi
    exact absurd hi (by simp)
  | succ n ih =>
    intro lp hlp i hi
    obtain ⟨hdl, hdir⟩ := S.egress_dirs B n (by omega)
    simp only [TreeValue.paths, List.mem_flatMap, List.mem_map, List.mem_range] at hlp
    obtain ⟨j, hj, lp', hlp', rfl⟩ := hlp
    have he' : e < (S.egressDirs B n).len := by rw [hdl]; exact he
    obtain ⟨-, hc⟩ := hdir e he' j hj
    unfold TreeKernel.union at hi
    rcases (Bool.or_eq_true _ _).mp hi with h | h
    · have hk : S.d - n = (S.d - 1 - n) + 1 := by omega
      rw [hk] at hc
      unfold egressDs at h
      rw [(S.egressLevel_look B m _ _ hc).2] at h
      exact ⟨S.d - 1 - n, by omega, _, _, h⟩
    · obtain ⟨j', hj', c, v, h⟩ := ih _ (by omega) hc lp' hlp' i h
      exact ⟨j', by omega, c, v, h⟩

theorem egress_disjoint (n e : ℕ) (hn : n < S.d)
    (he : e < (S.level B (dstOK S B) (S.d - (n+1))).length)
    (j : ℕ) (hj : j < ((S.egressDirs B n).look e (Tape.empty _)).len) :
    let c := (((S.egressDirs B n).look e (Tape.empty _)).look j (0,0)).2
    ∀ lp ∈ TreeValue.paths (S.egressDs B m) (S.egressDirs B) n c, ∀ i,
      LinearBundleRAM.selected (TreeBundleRAM.flagsAt (S.egressDs B m n) c) i = true → lp.2 i = false := by
  intro c lp hlp i hi
  obtain ⟨hdl, hdir⟩ := S.egress_dirs B n hn
  have hc : c < (S.level B (dstOK S B) (S.d - n)).length := (hdir e (by rw [hdl]; exact he) j hj).2
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j', hj', c', v', h'⟩ := S.paths_picks B m n c hn.le hc lp hlp i h
  have hk : S.d - n = (S.d - 1 - n) + 1 := by omega
  rw [hk] at hc
  unfold egressDs at hi
  rw [(S.egressLevel_look B m _ _ hc).2] at hi
  have := S.flags_blk_eq B m hi h'
  omega

/-! ## Path picks of a key -/

theorem selected_flags (want : F) (j : ℕ) (c : BState) (v : S.Label) (x : ℕ) :
    LinearBundleRAM.selected (flags S B m want j c v) x =
      decide (flag S B m want j c v (x % (2 * S.H m)) ≠ 0) := by
  unfold LinearBundleRAM.selected flags
  rw [Tape.len_tab, Tape.look_tab]
  split_ifs with h
  · rfl
  · have h0 : 2 * S.H m = 0 := by
      by_contra h'; exact h (Nat.mod_lt _ (Nat.pos_of_ne_zero h'))
    have hf : flag S B m want j c v (x % (2 * S.H m)) = 0 := by
      unfold flag; dsimp only; rw [dif_neg (by unfold H at h0 ⊢; omega)]
    rw [hf]

theorem pathPick_mod (want : F) (cs : List BState) (v : S.Label) (lo hi x : ℕ) :
    S.pathPick B m want cs v lo hi x = S.pathPick B m want cs v lo hi (x % (2 * S.H m)) := by
  unfold pathPick
  simp only [selected_flags, Nat.mod_mod]

theorem flag_query (want : F) (j : ℕ) (c : BState) (v : S.Label) (x : ℕ) (hx : x % S.H m < m) :
    flag S B m want j c v x = 0 := by
  unfold flag
  dsimp only
  rw [dif_neg (by omega)]

theorem flag_aux (want : F) (j : ℕ) (c : BState) (v : S.Label) (x : ℕ) (i : Fin S.auxDim)
    (hx : x % S.H m = m + i.val) :
    flag S B m want j c v x =
      match S.auxIndex.symm i with
      | .inl ⟨p, y⟩ => if S.blk p = j ∧ colourAt S B j c p (v p + y.1) = want then 1 else 0
      | .inr _ => 0 := by
  unfold flag
  dsimp only
  have h1 : m ≤ x % S.H m ∧ x % S.H m < m + S.auxDim := by have := i.isLt; omega
  rw [dif_pos h1]
  have h2 : (⟨x % S.H m - m, by omega⟩ : Fin S.auxDim) = i := Fin.ext (by simp; omega)
  rw [h2]
  rfl

theorem keyStates_getD (σ : S.Key) (j : ℕ) (hj : j < S.d) :
    (S.keyStates σ).getD j (0,0,0) = ((σ.local j).card, σ.form ⟨j, hj⟩, σ.flip ⟨j, hj⟩) := by
  simp [keyStates, List.getD_eq_getElem?_getD, hj]

theorem colourAt_key (σ : S.Key) (p : Fin S.L) (z : S.Letter p) :
    colourAt S B (S.blk p) ((S.keyStates σ).getD (S.blk p) (0,0,0)) p z =
      (B.keyColouring σ).colour p z := by
  rw [keyStates_getD S σ _ (S.blk_lt p)]
  rfl

/-- Column picks of a key's full path. -/
theorem pathPick_key_col (want : F) (σ : S.Key) (v : S.Label) (P : Fin S.auxDim → Prop) [DecidablePred P]
    (hP : ∀ i : Fin S.auxDim, P i ↔ S.L - 1 ≤ i.val ∧
      (B.keyColouring σ).colour (S.tauOf v (fun _ => S.p₀) i).1 (S.tauOf v (fun _ => S.p₀) i).2 = want)
    (h : Bool) (ω : Fin m ⊕ Fin S.auxDim) :
    S.pathPick B m want (S.keyStates σ) v 0 S.d (pos m S.auxDim h ω).val = auxPick (m := m) P h ω := by
  have hlt : (pos m S.auxDim h ω).val < 2 * S.H m := (pos m S.auxDim h ω).isLt
  cases ω with
  | inl q =>
    have hv : (pos m S.auxDim h (.inl q)).val % (m + S.auxDim) = q.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show q.val < m + S.auxDim by omega)]
    simp only [auxPick]
    apply Bool.eq_false_iff.mpr
    intro hc
    obtain ⟨j, -, -, hj⟩ := (pathPick_iff S B m _ _ _ _ _ _).mp hc
    rw [selected_flags, Nat.mod_eq_of_lt hlt, flag_query S B m _ _ _ _ _ (by
      show _ % (m + S.auxDim) < m; rw [hv]; exact q.isLt)] at hj
    simp at hj
  | inr i =>
    have hv : (pos m S.auxDim h (.inr i)).val % (m + S.auxDim) = m + i.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show m + i.val < m + S.auxDim by omega)]
    simp only [auxPick]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, hP, pathPick_iff]
    have hfl : ∀ j c, LinearBundleRAM.selected (flags S B m want j c v) (pos m S.auxDim h (.inr i)).val =
        decide (flag S B m want j c v (pos m S.auxDim h (.inr i)).val ≠ 0) := by
      intro j c; rw [selected_flags, Nat.mod_eq_of_lt hlt]
    simp only [hfl, flag_aux S B m _ _ _ _ _ i hv]
    rcases hs : S.auxIndex.symm i with ⟨p, y⟩ | q
    · have hi : i = S.auxIndex (.inl ⟨p, y⟩) := (Equiv.symm_apply_eq _).mp hs
      have hge : S.L - 1 ≤ i.val := by
        rw [hi, auxIndex_out S p y.1 y.2]; omega
      have htau : S.tauOf v (fun _ => S.p₀) i = ⟨p, v p + y.1⟩ := by
        simp only [tauOf, hs]
      have hcol : (B.keyColouring σ).colour (S.tauOf v (fun _ => S.p₀) i).1 (S.tauOf v (fun _ => S.p₀) i).2 =
          (B.keyColouring σ).colour p (v p + y.1) := by rw [htau]
      rw [hcol]
      dsimp only
      constructor
      · rintro ⟨j, -, hj, hc⟩
        split_ifs at hc with h1
        · obtain ⟨rfl, h2⟩ := h1
          exact ⟨hge, (colourAt_key S B σ p _).symm.trans h2⟩
        · simp at hc
      · rintro ⟨-, hc⟩
        refine ⟨S.blk p, Nat.zero_le _, S.blk_lt p, ?_⟩
        have h3 : colourAt S B (S.blk p) ((S.keyStates σ).getD (S.blk p) (0,0,0)) p (v p + y.1) = want :=
          (colourAt_key S B σ p _).trans hc
        simp only [h3, and_self, ite_true, ne_eq, one_ne_zero, not_false_eq_true, decide_true]
    · have hi : i = S.auxIndex (.inr q) := (Equiv.symm_apply_eq _).mp hs
      have hlt' := S.inside_lt q
      rw [← hi] at hlt'
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, and_false, exists_false,
        false_iff, not_and]
      intro h; omega

theorem pathPick_key (want : F) (σ : S.Key) (v : S.Label) (P : Fin S.auxDim → Prop) [DecidablePred P]
    (hP : ∀ i : Fin S.auxDim, P i ↔ S.L - 1 ≤ i.val ∧
      (B.keyColouring σ).colour (S.tauOf v (fun _ => S.p₀) i).1 (S.tauOf v (fun _ => S.p₀) i).2 = want)
    {f : ℕ} (k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f) :
    S.pathPick B m want (S.keyStates σ) v 0 S.d (bitIndex k) = pkAt (auxPick (m := m) P) k := by
  rw [pathPick_mod]
  exact periodic_pick (fun x => S.pathPick B m want (S.keyStates σ) v 0 S.d x) _
    (pathPick_key_col S B m want σ v P hP) k

theorem pathPick_src (σ : S.Key) (v : S.Label) {f : ℕ} (k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f) :
    S.pathPick B m 1 (S.keyStates σ) v 0 S.d (bitIndex k) =
      pkAt (auxPick (m := m) (srcTree v (S.blueOf B σ))) k :=
  pathPick_key S B m 1 σ v (srcTree v (S.blueOf B σ)) (fun _ => Iff.rfl) k

theorem pathPick_dst (σ : S.Key) (w : S.Label) {f : ℕ} (k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f) :
    S.pathPick B m 0 (S.keyStates σ) w 0 S.d (bitIndex k) =
      pkAt (auxPick (m := m) (dstTree w (S.blueOf B σ))) k := by
  refine pathPick_key S B m 0 σ w (dstTree w (S.blueOf B σ)) (fun i => ?_) k
  have hF : ∀ x : F, ¬ x = 1 ↔ x = 0 := by decide
  unfold dstTree blueOf
  rw [hF]

end
end Multiscale.Shape


