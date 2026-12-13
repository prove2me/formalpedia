-- Prove2me | Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
-- name    : DSubmissionAdaptiveNativeGradeBankLedger
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:07:57.420194+00:00
-- url     : https://prove2.me/theorems/6b828f34-4351-506a-a87c-af1c1d2fb499
-- title:
--   D module Submission.AdaptiveNative.GradeBankLedger
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_36.hex_db.Def_DSubmissionAdaptiveNativeSparseMiddleBoundary
import Definitions.hex_5f.hex_f0.Def_DSubmissionAdaptiveNativeLinearBundleAxesRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Exact row and child counts for rectangle-local grade banks

A fixed nonidentity query toggles its bit between the two adjacent packed
grades. Each charged rectangle visits each occupied matching edge once.
Free source and target transforms are shared across queries. -/

namespace AdaptiveDFT.GradeBankLedger

open Finset OAI.PowerSaving
open SparseMiddleGradesRAM SparseMiddleRoutingRAM

/-- Pairs of occupied physical grade masks read by a query. Keep the lower
grade first in both orientations, so reversing the read can be compared directly. -/
def matching (up : Bool) (k r j : ℕ) : Finset (ℕ × ℕ) :=
  ((masks k r).toFinset ×ˢ (masks k (r+1)).toFinset).filter fun p =>
    if up then neighbor p.2 (2^j) = p.1 else neighbor p.1 (2^j) = p.2

theorem encode_inj : Function.Injective encode :=
  Finset.geomSum_injective (by decide : 2 ≤ 2)

theorem match_iff (up : Bool) (j r : ℕ) {lo hi : Finset ℕ}
    (hl : lo.card = r) (hh : hi.card = r+1) :
    (if up then neighbor (encode hi) (2^j) = encode lo
     else neighbor (encode lo) (2^j) = encode hi) ↔ j ∉ lo ∧ insert j lo = hi := by
  cases up with
  | false =>
    simp only [Bool.false_eq_true, ite_false, encode, neighbor_mask]
    change (if j ∈ lo then encode (lo.erase j) else encode (insert j lo)) = encode hi ↔ _
    by_cases hj : j ∈ lo
    · simp only [hj,ite_true,not_true_eq_false,false_and,iff_false,encode_inj.eq_iff]
      intro he
      have he' := congrArg card he
      rw [card_erase_of_mem hj,hl,hh] at he'
      omega
    · simp [hj,encode_inj.eq_iff]
  | true =>
    simp only [ite_true, encode, neighbor_mask]
    change (if j ∈ hi then encode (hi.erase j) else encode (insert j hi)) = encode lo ↔ _
    by_cases hj : j ∈ hi
    · rw [if_pos hj, encode_inj.eq_iff]
      constructor
      · rintro rfl
        exact ⟨notMem_erase j hi, insert_erase hj⟩
      · rintro ⟨hjlo,rfl⟩
        exact erase_insert hjlo
    · rw [if_neg hj, encode_inj.eq_iff]
      constructor
      · intro he
        have he' := congrArg card he
        rw [card_insert_of_notMem hj,hh,hl] at he'
        omega
      · rintro ⟨_,rfl⟩
        exact (hj (mem_insert_self ..)).elim

theorem matching_eq_image (up : Bool) {k r j : ℕ} (hj : j < k) :
    matching up k r j = (((range k).erase j).powersetCard r).image
      (fun s => (encode s, encode (insert j s))) := by
  ext ⟨x,y⟩
  simp only [matching,mem_filter,mem_product,List.mem_toFinset,masks,List.mem_map,
    mem_subsets,mem_image,mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨s,⟨hs,hsc⟩,rfl⟩,t,⟨_,htc⟩,rfl⟩,hm⟩
    obtain ⟨hjs,rfl⟩ := (match_iff up j r hsc htc).mp hm
    exact ⟨s,⟨fun x hx => mem_erase.mpr ⟨fun he => hjs (he ▸ hx), hs hx⟩,hsc⟩,rfl⟩
  · rintro ⟨s,⟨hs,hsc⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hsub : s ⊆ range k := fun i hi => (mem_erase.mp (hs hi)).2
    have hjs : j ∉ s := fun hi => (mem_erase.mp (hs hi)).1 rfl
    have hcard : (insert j s).card = r+1 := by rw [card_insert_of_notMem hjs,hsc]
    exact ⟨⟨⟨s,⟨hsub,hsc⟩,rfl⟩,insert j s,⟨Finset.insert_subset (mem_range.mpr hj) hsub,hcard⟩,rfl⟩,
      (match_iff up j r hsc hcard).mpr ⟨hjs,rfl⟩⟩

/-- A fixed real query sees the same exact number of occupied edges in either direction. -/
theorem matching_card (up : Bool) {k r j : ℕ} (hj : j < k) :
    (matching up k r j).card = (k-1).choose r := by
  rw [matching_eq_image up hj, card_image_of_injective]
  · rw [card_powersetCard,card_erase_of_mem (mem_range.mpr hj),card_range]
  · intro x y he
    exact encode_inj (congrArg Prod.fst he)

theorem mem_grade_masks (k r x : ℕ) :
    x ∈ masks k r ↔ ∃ i < (grade k r).len, (grade k r).look i 0 = x := by
  rw [List.mem_iff_getElem]
  refine exists_congr fun i => ⟨?_,?_⟩ <;> rintro ⟨hi,h⟩
  · exact ⟨hi, by simpa [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,hi] using h⟩
  · change i < (masks k r).length at hi
    exact ⟨hi,by simpa [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,hi] using h⟩

/-- The physical directory is positive exactly on one of the generated source masks. -/
theorem directory_pos_iff (k r x : ℕ) :
    0 < (directory (2^k) (grade k r)).look x 0 ↔ x ∈ masks k r := by
  rw [mem_grade_masks]
  by_cases h : ∃ i < (grade k r).len, (grade k r).look i 0 = x
  · obtain ⟨i,hi,rfl⟩ := h
    rw [directory_hit _ hi (grade_bound k r i) (fun j hj => grade_unique k r j hj i hi)]
    exact iff_of_true (by omega) ⟨i,hi,rfl⟩
  · have h0 := directory_miss (n:=2^k) (grade k r) (x:=x)
      (fun i hi he => h ⟨i,hi,he⟩)
    simp [h0,h]

/-- The materialization loop visits a destination row once when its source directory hits. -/
def hitMasks (k source dest j : ℕ) :=
  (masks k dest).toFinset.filter fun a => 0 < (directory (2^k) (grade k source)).look (neighbor a (2^j)) 0

theorem directoryHits_card (up : Bool) {k r j : ℕ} (hj : j < k) :
    (if up then hitMasks k r (r+1) j else hitMasks k (r+1) r j).card = (k-1).choose r := by
  have hp (u : Bool) := matching_card (r:=r) u hj
  cases up with
  | false =>
    change (hitMasks k (r+1) r j).card = _
    have he : hitMasks k (r+1) r j = (matching false k r j).image Prod.fst := by
      ext x
      simp [hitMasks,directory_pos_iff,matching,and_comm]
    rw [he,card_image_of_injOn, hp]
    intro a ha b hb hab
    obtain ⟨a,aa⟩ := a
    obtain ⟨b,bb⟩ := b
    change a = b at hab
    simp [matching] at ha hb
    simp [hab, ←ha.2, ←hb.2]
  | true =>
    change (hitMasks k r (r+1) j).card = _
    have he : hitMasks k r (r+1) j = (matching true k r j).image Prod.snd := by
      ext x
      simp [hitMasks,directory_pos_iff,matching,and_comm]
    rw [he,card_image_of_injOn, hp]
    intro a ha b hb hab
    obtain ⟨aa,a⟩ := a
    obtain ⟨bb,b⟩ := b
    change a = b at hab
    simp [matching] at ha hb
    simp [hab, ←ha.2, ←hb.2]

theorem rank_rows_eq (k src dst j : ℕ) (rank : Tape ℕ)
    (hr : ∀ i < (grade k dst).len, rank.look i 0 =
      (directory (2^k) (grade k src)).look (neighbor ((grade k dst).look i 0) (2^j)) 0) :
    ((range (grade k dst).len).filter fun i => 0 < rank.look i 0).card =
      (hitMasks k src dst j).card := by
  let D := grade k dst
  let rows := (range D.len).filter fun i => 0 < rank.look i 0
  have he : rows.image (fun i => D.look i 0) = hitMasks k src dst j := by
    ext x
    simp only [rows,D,mem_image,mem_filter,mem_range, hitMasks,List.mem_toFinset]
    constructor
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨(mem_grade_masks ..).mpr ⟨i,hi,rfl⟩,hr i hi ▸ h⟩
    · rintro ⟨hm,h⟩
      obtain ⟨i,hi,rfl⟩ := (mem_grade_masks ..).mp hm
      exact ⟨i,⟨hi,(hr i hi).symm ▸ h⟩,rfl⟩
  rw [←he,card_image_of_injOn]
  intro i hi n hn he'
  exact grade_unique k dst i (mem_range.mp (mem_filter.mp hi).1)
    n (mem_range.mp (mem_filter.mp hn).1) he'

/-- Direct interface for a prepared numeric rank tape. Its positive destination
row indices, in packed row order, count the exact matching multiplicity. -/
theorem rank_rows_card (up : Bool) {k r j : ℕ} (hj : j < k) (rank : Tape ℕ)
    (hr : let src := if up then r else r+1
          let dst := if up then r+1 else r
          ∀ i < (grade k dst).len, rank.look i 0 =
            (directory (2^k) (grade k src)).look (neighbor ((grade k dst).look i 0) (2^j)) 0) :
    ((range (grade k (if up then r+1 else r)).len).filter fun i => 0 < rank.look i 0).card =
      (k-1).choose r := by
  cases up with
  | false => exact (rank_rows_eq k (r+1) r j rank hr).trans (directoryHits_card false hj)
  | true => exact (rank_rows_eq k r (r+1) j rank hr).trans (directoryHits_card true hj)

theorem query_traversal (t : ℕ) (ht : 0 < t) :
    2 * ∑ r ∈ range t, (2*t-1).choose r = 2^(2*t-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [show 2*(u+1)-1 = 2*u+1 by omega, Nat.sum_range_choose_halfway, pow_succ, pow_mul]
  norm_num
  exact Nat.mul_comm ..

theorem shared_traversal (t : ℕ) :
    (∑ r ∈ range t, ((2*t).choose r + (2*t).choose (r+1))) = 2^(2*t)-1 := by
  have hs := sum_range_succ' (fun r => (2*t).choose r) t
  rw [sum_range_succ,Nat.choose_zero_right,← Nat.centralBinom_eq_two_mul_choose] at hs
  have hp := MiddleLayer.paddedRows_eq t
  unfold MiddleLayer.paddedRows at hp
  rw [sum_add_distrib,pow_mul]
  norm_num
  omega

/-- Charge per occupied edge for each real query, and per occupied source
or destination grade for the shared endpoints. The identity is excluded by
the choice of the queried indices `Fin m`. -/
def boundary (up : Bool) (k r : ℕ) {m : ℕ} (charged : Fin m → ℕ) (src dst : ℕ) : ℕ :=
  (∑ j, charged j * (if up then hitMasks k r (r+1) j.val else hitMasks k (r+1) r j.val).card) +
    (if up then (grade k r).len * src + (grade k (r+1)).len * dst
     else (grade k (r+1)).len * src + (grade k r).len * dst)

/-- Total over the descent and ascent for any additive choice of per-row charges. -/
theorem traversal {m t : ℕ} (ht : 0 < t) (hm : m ≤ 2*t) (charged : Fin m → ℕ) (src dst : ℕ) :
    (∑ r ∈ range t, (boundary false (2*t) r charged src dst +
      boundary true (2*t) r charged src dst)) =
    (∑ j, charged j) * 2^(2*t-1) + (src+dst)*(2^(2*t)-1) := by
  have one (r : ℕ) :
      boundary false (2*t) r charged src dst + boundary true (2*t) r charged src dst =
      (∑ j, charged j)* (2*((2*t-1).choose r)) +
      (src+dst)*((2*t).choose r+(2*t).choose (r+1)) := by
    have hc (u : Bool) (j : Fin m) :
        (if u then hitMasks (2*t) r (r+1) j.val else hitMasks (2*t) (r+1) r j.val).card =
          (2*t-1).choose r := directoryHits_card u (j.isLt.trans_le hm)
    have hdown (j : Fin m) : (hitMasks (2*t) (r+1) r j.val).card = (2*t-1).choose r := hc false j
    have hup (j : Fin m) : (hitMasks (2*t) r (r+1) j.val).card = (2*t-1).choose r := hc true j
    simp only [boundary, Bool.false_eq_true, ite_false,ite_true,grade_len,hdown,hup,← sum_mul]
    ring
  simp_rw [one]
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, ←mul_sum, query_traversal t ht, shared_traversal t]

/-- The flags may vary with the real query and across endpoints. Repeated
entries are distinct materializations, including repeated endpoint labels. -/
abbrev Mask (A : ℕ) := {a : Tape ℕ // a.len = A}

structure Schedule (m A : ℕ) where
  charged : Fin m → List (Mask A)
  source : List (Mask A)
  target : List (Mask A)

open LinearBundleRAM AdaptiveAxisPassRAM LinearBundleAxesRAM

def width {A : ℕ} (f : ℕ) (a : Mask A) := f*(axes a.val).card

/-- Per-row cells actually passed to the child handler. -/
def cells {A : ℕ} (f : ℕ) (v : Tape ℂ) (a : Mask A) :=
  ∑ b ∈ range (childCount a.val f),
    (gathered (bitOffsets (selected a.val) (f*a.val.len),v) b).len

theorem row_calls {A : ℕ} (a : Mask A) (f : ℕ) :
    childCount a.val f = if width f a = 0 then 0 else 2^(f*A - width f a) := by
  by_cases h : f*(axes a.val).card = 0 <;> simp [childCount,width,a.property,Nat.mul_sub,h]

theorem row_cells {A : ℕ} (hA : 0 < A) (a : Mask A) (f : ℕ) (v : Tape ℂ) :
    cells f v a = if width f a = 0 then 0 else 2^(f*A) := by
  have ha : 0 < a.val.len := by rwa [a.property]
  unfold cells
  simp_rw [childWidth a.val f v _ ha]
  rw [sum_const,card_range,nsmul_eq_mul]
  by_cases h : f*(axes a.val).card = 0 <;>
    simpa [Nat.cast_id, a.property, width, h] using recursiveVolume a.val f ha

/-- Two passes in actual traversal order. The lower grade of descending
iteration `i` is `t-i-1`. Each list is traversed once per indicated row. -/
def scheduleCost {m A : ℕ} (s : Schedule m A) (t : ℕ) (g : Mask A → ℕ) : ℕ :=
  let c := fun j => ((s.charged j).map g).sum
  let l := (s.source.map g).sum
  let d := (s.target.map g).sum
  ∑ i ∈ range t, (boundary false (2*t) (t-i-1) c l d + boundary true (2*t) i c l d)

theorem scheduleCost_eq {m A t : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (g : Mask A → ℕ) :
    scheduleCost s t g =
      (∑ j, ((s.charged j).map g).sum) * 2^(2*t-1) +
      ((s.source.map g).sum + (s.target.map g).sum) * (2^(2*t)-1) := by
  unfold scheduleCost
  simp only
  rw [sum_add_distrib]
  have hr (f : ℕ → ℕ) : ∑ i ∈ range t, f (t-i-1) = ∑ i ∈ range t, f i := by
    simpa only [Nat.sub_sub, Nat.add_comm 1] using sum_range_reflect f t
  rw [hr (fun r => boundary false (2*t) r _ _ _), ←sum_add_distrib]
  exact traversal ht hm _ _ _

theorem logical_visits {m A t R : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (hc : ∀ j, (s.charged j).length = R) :
    scheduleCost s t (fun _ => 1) = R*m*2^(2*t-1) +
      (s.source.length+s.target.length)*(2^(2*t)-1) := by
  rw [scheduleCost_eq s ht hm]
  simp [hc,Nat.mul_comm R m]

theorem scheduleCost_scale {m A t : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (g : Mask A → ℕ) (n : ℕ) :
    scheduleCost s t (fun a => n*g a) = n*scheduleCost s t g := by
  rw [scheduleCost_eq s ht hm,scheduleCost_eq s ht hm]
  simp only [List.sum_map_mul_left, ←mul_sum]
  ring

/-- Count actual callbacks of width `u` from the logical visits of that
width. Zero-bit invocations dispatch no recursive call. -/
theorem emitted_calls_by_width {m A t : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (f u : ℕ) :
    scheduleCost s t (fun a => if width f a = u then childCount a.val f else 0) =
      (if u = 0 then 0 else 2^(f*A-u)) *
        scheduleCost s t (fun a => if width f a = u then 1 else 0) := by
  rw [←scheduleCost_scale s ht hm]
  congr 1
  funext a
  rw [row_calls]
  by_cases hu : width f a = u <;> simp [hu]

/-- Every active physical row contributes its full volume; logical
visits selecting zero bits contribute zero recursive volume. -/
theorem emitted_cells {m A t : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (hA : 0 < A) (f : ℕ) (v : Tape ℂ) :
    scheduleCost s t (cells f v) =
      2^(f*A) * scheduleCost s t (fun a => if width f a = 0 then 0 else 1) := by
  rw [←scheduleCost_scale s ht hm]
  congr 1
  funext a
  rw [row_cells hA]
  split <;> simp_all

theorem active_le (f : ℕ) {A : ℕ} (xs : List (Mask A)) :
    (xs.map fun a => if width f a = 0 then 0 else 1).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : width f a = 0 <;> simp [h] <;> omega

/-- Recursive volume is bounded by one whole row for every logical visit,
without requiring a nonempty axis selection. -/
theorem cells_le_logical {m A t R : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (hA : 0 < A) (f : ℕ) (v : Tape ℂ) (hc : ∀ j, (s.charged j).length = R) :
    scheduleCost s t (cells f v) ≤
      2^(f*A) * (R*m*2^(2*t-1) + (s.source.length+s.target.length)*(2^(2*t)-1)) := by
  rw [emitted_cells s ht hm hA, scheduleCost_eq s ht hm]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ j : Fin m, R := sum_le_sum fun j _ => (active_le f (s.charged j)).trans (hc j).le
      _ = _ := by simp [Nat.mul_comm]
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add (active_le f s.source) (active_le f s.target))

/-- One middle bank's exact traversal factors give the rectangle-incidence
volume budget, with the half-row saving on the charged term. -/
theorem bank_volume_le {m A t R W L J : ℕ} (s : Schedule m A) (ht : 0 < t) (hm : m ≤ 2*t)
    (hA : 0 < A) (f : ℕ) (v : Tape ℂ) (hc : ∀ j, (s.charged j).length = R)
    (hL : 0 < L) (hR : R*m ≤ W*2^L)
    (hS : s.source.length ≤ W*J) (hT : s.target.length ≤ W*J) :
    scheduleCost s t (cells f v) ≤ 2^(f*A) * W * 2^(2*t) * (2^(L-1)+2*J) := by
  have hC : R*m*2^(2*t-1) ≤ W*2^(2*t)*2^(L-1) := by
    calc
      _ ≤ W*2^L*2^(2*t-1) := Nat.mul_le_mul_right _ hR
      _ = W*(2^(L-1)*2)*2^(2*t-1) := by
        congr 2
        rw [←pow_succ, Nat.sub_add_cancel hL]
      _ = W*2^(2*t)*2^(L-1) := by
        conv_rhs => rw [show 2*t = (2*t-1)+1 by omega,pow_succ]
        ring
  have hF : (s.source.length+s.target.length)*(2^(2*t)-1) ≤ W*2^(2*t)*(2*J) := by
    calc
      _ ≤ (W*J+W*J)*2^(2*t) := Nat.mul_le_mul (Nat.add_le_add hS hT) (Nat.sub_le ..)
      _ = _ := by ring
  exact (cells_le_logical s ht hm hA f v hc).trans <|
    (Nat.mul_le_mul_left _ (Nat.add_le_add hC hF)).trans_eq (by ring)

/-- The same numeric masks that the charged and free routers construct. -/
def auxiliaryMask (H m h : ℕ) : Mask (2*H) := ⟨table H m h H,rfl⟩
def chargedMask (H m h q : ℕ) : Mask (2*H) := ⟨table H m h q,rfl⟩

theorem width_auxiliary {H m h : ℕ} (hH : 0 < H) (hs : m+h ≤ H) (f : ℕ) :
    width f (auxiliaryMask H m h) = 2*h*f := by
  change f*(axes (table H m h H)).card = _
  rw [auxiliary_axes hH hs,Nat.mul_comm]

theorem width_charged {H m h q : ℕ} (hq : q < m) (hs : m+h ≤ H) (f : ℕ) :
    width f (chargedMask H m h q) = 2*(h+1)*f := by
  change f*(axes (table H m h q)).card = _
  rw [charged_axes hq hs,Nat.mul_comm]


end AdaptiveDFT.GradeBankLedger


