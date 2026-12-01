-- Prove2me | solution 1 for NecklacePPAD.Main.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:19:07.295906+00:00
-- url     : https://prove2.me/submissions/00fa2e96-06e8-4787-95e1-00ef3e1b7bca

import Definitions.hex_88.hex_6d.Def_NecklacePPAD_Main_Construction
import Theorems.hex_58.hex_38.Thm_NecklacePPAD_Main_lemma_4_5

namespace NecklacePPAD.Main

open Blocks LpBallVI.Affine

private theorem gadget_facts (I : PCInst) (hI : I.WellFormed) (H : HalfSizes)
    (hNOR : 5 ≤ H.bNOR) (hNP : 4 ≤ H.bNP) (hNOT : 3 ≤ H.bNOT)
    (c : Fin (numColours I)) :
    sOf I c + 1 ≤ bOf I H c ∧
    ∀ p ∈ (gad I c).outputs, 1 ≤ p.2 ∧ p.2 < bOf I H c ∧ p.1 ∉ (gad I c).inputs := by
  have hm : gad I c ∈ gadgets I := List.get_mem _ _
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hm
  have hdistinct := hI.1 (I.gates.get k) (List.get_mem _ k)
  generalize hgate : I.gates.get k = gt at hk hdistinct
  cases gt with
  | nor u v w =>
    simp [gateGadgets] at hk
    simp [PCGate.nodes, List.nodup_cons] at hdistinct
    constructor
    · simpa [sOf, bOf, hk, HalfSizes.get] using hNOR
    · intro p hp
      simp [hk] at hp
      subst p
      have hwu : w ≠ u := by grind
      have hwv : w ≠ v := by grind
      simp [bOf, hk, HalfSizes.get, hwu, hwv]
      omega
  | purify u v w =>
    simp only [gateGadgets, List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk
    · constructor
      · simpa [sOf, bOf, hk, HalfSizes.get] using hNP
      · intro p hp
        simp [hk] at hp
        rcases hp with hp | hp <;> subst p <;> simp [bOf, hk, HalfSizes.get] <;> omega
    · constructor
      · simpa [sOf, bOf, hk, HalfSizes.get] using hNOT
      · intro p hp
        simp [hk] at hp
        subst p
        simp [bOf, hk, HalfSizes.get]
        omega
    · constructor
      · simpa [sOf, bOf, hk, HalfSizes.get] using hNOT
      · intro p hp
        simp [hk] at hp
        subst p
        simp [bOf, hk, HalfSizes.get]
        omega

private theorem host_output {I : PCInst} {x : Node I} {c : Fin (numColours I)}
    (hc : host I x = some c) : ∃ t, (x, t) ∈ (gad I c).outputs := by
  have ha := List.find?_some hc
  obtain ⟨⟨y, t⟩, hp, hp'⟩ := List.any_eq_true.mp ha
  have hy : y = x := of_decide_eq_true hp'
  exact ⟨t, hy ▸ hp⟩

private theorem threshold_output {I : PCInst} {x : Node I} {c : Fin (numColours I)}
    (hc : host I x = some c) : (x, threshold I x) ∈ (gad I c).outputs := by
  obtain ⟨t, ht⟩ := host_output hc
  have hex : ∃ p ∈ (gad I c).outputs, decide (p.1 = x) = true := ⟨(x, t), ht, by simp⟩
  have hne := List.find?_isSome.mpr hex
  generalize hp : ((gad I c).outputs.find? (fun p => decide (p.1 = x))) = q at hne
  cases q with
  | none => simp at hne
  | some p =>
    have hm := List.mem_of_find?_eq_some hp
    have htest := List.find?_some (p := fun q : Node I × ℕ => decide (q.1 = x)) hp
    rcases p with ⟨y, t⟩
    have hy : y = x := of_decide_eq_true htest
    rw [threshold, hc]
    change (x, (Option.map Prod.snd ((gad I c).outputs.find? (fun p => decide (p.1 = x)))).getD 0) ∈ _
    rw [hp]
    exact hy ▸ hm

private theorem sig_has_no_home {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c e : Fin (numColours I)) (i : ℕ) : Slot.home e ∉ L.sig c i := by
  intro h
  have hh := (L.sig_perm c i).mem_iff.mp h
  simp only [canonSigma, List.mem_flatMap, List.mem_filterMap] at hh
  obtain ⟨d, _, k, _, hk⟩ := hh
  split at hk <;> simp_all

private theorem sensor_mem_sig {I : PCInst} {H : HalfSizes} (L : Layout I H)
    {c d : Fin (numColours I)} {i k : ℕ} :
    Slot.sensor d k ∈ L.sig c i ↔
      ∃ j : Fin (gad I d).inputs.length, j.val = k ∧
        host I ((gad I d).inputs.get j) = some c ∧ seg I H L.ord ((gad I d).inputs.get j) = i := by
  rw [(L.sig_perm c i).mem_iff]
  constructor
  · intro h
    simp only [canonSigma, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨e, _, j, _, hj⟩ := h
    split at hj
    · rename_i Hcond
      simp only [Option.some.injEq, Slot.sensor.injEq] at hj
      obtain ⟨rfl, hval⟩ := hj
      exact ⟨j, hval, Hcond⟩
    · simp at hj
  · rintro ⟨j, rfl, hj, hseg⟩
    refine List.mem_flatMap.mpr ⟨d, by simp, List.mem_filterMap.mpr ⟨j, by simp, ?_⟩⟩
    rw [if_pos ⟨hj, hseg⟩]

private theorem split_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (i : ℕ) (hi : i < l.length) :
    l.flatMap f = (l.take i).flatMap f ++ f l[i] ++ (l.drop (i + 1)).flatMap f := by
  calc
    l.flatMap f = (l.take i ++ l.drop i).flatMap f := by rw [List.take_append_drop]
    _ = _ := by rw [List.flatMap_append, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]

private theorem start_eq_take {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) :
    L.start c = (((List.finRange (numColours I)).take (L.ord.symm c).val).flatMap
      (fun r => L.block (L.ord r))).length := by
  let ls := List.finRange (numColours I)
  let i := (L.ord.symm c).val
  let p : Fin (numColours I) → Bool := fun r => decide (r < L.ord.symm c)
  have hp₁ : (ls.take i).filter p = ls.take i := by
    refine List.filter_eq_self.mpr fun r hr => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hr
    change decide ((ls[j]).val < i) = true
    simp only [ls, List.getElem_finRange, decide_eq_true_eq]
    exact (lt_min_iff.mp hj).1
  have hp₂ : (ls.drop i).filter p = [] := by
    refine List.filter_eq_nil_iff.mpr fun r hr => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hr
    change ¬ decide ((ls[i + j]).val < i) = true
    simp only [ls, List.getElem_finRange, Fin.val_cast, decide_eq_true_eq, not_lt]
    omega
  have hsplit : ls.filter p = ls.take i := by
    calc
      _ = (ls.take i ++ ls.drop i).filter p := by rw [List.take_append_drop]
      _ = _ := by rw [List.filter_append, hp₁, hp₂, List.append_nil]
  unfold Layout.start
  change ((ls.filter p).map (fun r => (L.block (L.ord r)).length)).sum = _
  rw [hsplit, List.length_flatMap]

private theorem slots_split {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) :
    ∃ pre post : List (Slot (numColours I)),
      L.slots = pre ++ L.block c ++ post ∧ pre.length = L.start c := by
  let i := (L.ord.symm c).val
  let l := List.finRange (numColours I)
  have hi : i < l.length := by simp [l, i]
  refine ⟨(l.take i).flatMap (fun r => L.block (L.ord r)),
    (l.drop (i + 1)).flatMap (fun r => L.block (L.ord r)), ?_, (start_eq_take L c).symm⟩
  have hget : L.ord l[i] = c := by simp [l, i]
  simpa only [Layout.slots, l, hget] using
    split_flatMap l (fun r => L.block (L.ord r)) i hi

private theorem sig_sensor_unique {I : PCInst} {H : HalfSizes} (L : Layout I H)
    {a b d : Fin (numColours I)} {i j k : ℕ}
    (ha : Slot.sensor d k ∈ L.sig a i) (hb : Slot.sensor d k ∈ L.sig b j) : a = b ∧ i = j := by
  obtain ⟨u, hu, h₁, h₂⟩ := (sensor_mem_sig L).mp ha
  obtain ⟨v, hv, h₃, h₄⟩ := (sensor_mem_sig L).mp hb
  have h : u = v := Fin.ext (hu.trans hv.symm)
  subst v
  exact ⟨Option.some.inj (h₁.symm.trans h₃), h₂.symm.trans h₄⟩

private theorem sig_nodup {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) (i : ℕ) : (L.sig c i).Nodup := by
  apply (L.sig_perm c i).nodup_iff.mpr
  unfold canonSigma
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    refine (List.nodup_finRange _).filterMap ?_
    intro x y s hx hy
    simp only [Option.mem_def] at hx hy
    split at hx <;> split at hy <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact Fin.ext (Slot.sensor.inj (hx.trans hy.symm)).2
  · refine (List.nodup_finRange _).imp ?_
    intro a b hab s ha hb
    obtain ⟨x, _, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨y, _, hyb⟩ := List.mem_filterMap.mp hb
    split at hxa <;> split at hyb <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact hab (Slot.sensor.inj (hxa.trans hyb.symm)).1

private def sensorSlot {n : ℕ} : Slot n → Bool
  | .home _ => false
  | .sensor _ _ => true

@[simp] private theorem home_colour {n : ℕ} (c : Fin n) : (Slot.home c).colour = c := rfl

@[simp] private theorem home_sensorSlot {n : ℕ} (c : Fin n) : sensorSlot (Slot.home c) = false := rfl

private theorem block_sensors {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) :
    (L.block c).filter sensorSlot = (List.range' 1 (mOf I H c - 1)).flatMap (L.sig c) := by
  simp only [Layout.block, List.filter_cons, sensorSlot, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap]
  apply congrArg (List.flatMap · (List.range' 1 (mOf I H c - 1)))
  funext i
  rw [List.filter_append]
  have hs : (L.sig c i).filter sensorSlot = L.sig c i := List.filter_eq_self.mpr (by
    intro s hs
    cases s with
    | home e => exact (sig_has_no_home L c e i hs).elim
    | sensor _ _ => rfl)
  simp [hs, sensorSlot]

private theorem slots_sensors_nodup {I : PCInst} {H : HalfSizes} (L : Layout I H) :
    (L.slots.filter sensorSlot).Nodup := by
  simp only [Layout.slots, List.filter_flatMap, block_sensors]
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    refine List.nodup_flatMap.mpr ⟨fun i _ => sig_nodup L (L.ord r) i, ?_⟩
    refine (List.nodup_range' _).imp ?_
    intro i j hij s hi hj
    cases s with
    | home e => exact sig_has_no_home L _ e _ hi
    | sensor d k => exact hij (sig_sensor_unique L hi hj).2
  · refine (List.nodup_finRange _).imp ?_
    intro r s hrs t ht₁ ht₂
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht₁
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht₂
    cases t with
    | home e => exact sig_has_no_home L _ e _ hi
    | sensor d k => exact hrs (L.ord.injective (sig_sensor_unique L hi hj).1)

private theorem sig_other_colour {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (good : ∀ c : Fin (numColours I), ∀ p ∈ (gad I c).outputs, p.1 ∉ (gad I c).inputs)
    (c : Fin (numColours I)) (i : ℕ) : ∀ s ∈ L.sig c i, s.colour ≠ c := by
  intro s hs
  cases s with
  | home e => exact (sig_has_no_home L c e i hs).elim
  | sensor d k =>
    intro hc
    change d = c at hc
    subst d
    obtain ⟨j, _, hj, _⟩ := (sensor_mem_sig L).mp hs
    obtain ⟨t, ht⟩ := host_output hj
    exact good c _ ht (List.get_mem _ j)

private def hitIndices {α : Type*} (p : α → Bool) (l : List α) : List ℕ :=
  (List.range l.length).filter fun j => (l[j]?).any p

private theorem hit_sorted {α : Type*} (p : α → Bool) (l : List α) :
    (hitIndices p l).Pairwise (· < ·) := List.pairwise_lt_range.filter _

private theorem hit_append {α : Type*} (p : α → Bool) (a b : List α) :
    hitIndices p (a ++ b) = hitIndices p a ++ (hitIndices p b).map (a.length + ·) := by
  apply (hit_sorted p _).eq_of_mem_iff
  · rw [List.pairwise_append, List.pairwise_map]
    refine ⟨hit_sorted p _, (hit_sorted p _).imp (fun h => Nat.add_lt_add_left h _), ?_⟩
    intro x hx y hy
    have hxa : x < a.length := List.mem_range.mp (List.mem_filter.mp hx).1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    omega
  · intro j
    simp only [hitIndices, List.mem_filter, List.mem_range, List.length_append, List.mem_append,
      List.mem_map]
    by_cases hj : j < a.length
    · rw [List.getElem?_append_left hj]
      grind
    · have hge := Nat.le_of_not_gt hj
      rw [List.getElem?_append_right hge]
      constructor
      · rintro ⟨hj', hp⟩
        exact Or.inr ⟨j - a.length, ⟨by omega, hp⟩, by omega⟩
      · rintro (⟨h, _⟩ | ⟨i, ⟨hi, hp⟩, rfl⟩)
        · exact (hj h).elim
        · exact ⟨by omega, by simpa using hp⟩

private theorem hit_length {α : Type*} (p : α → Bool) (l : List α) :
    (hitIndices p l).length = l.countP p := by
  induction l with
  | nil => simp [hitIndices]
  | cons a l ih =>
    change (hitIndices p ([a] ++ l)).length = (a :: l).countP p
    rw [hit_append, List.length_append, List.length_map, ih]
    cases hp : p a <;> simp [hitIndices, hp, Nat.add_comm]

private theorem home_list_slice {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) {pre post : List (Slot (numColours I))}
    (hs : L.slots = pre ++ L.block c ++ post) (hstart : pre.length = L.start c) :
    homeList L.necklace L.blocks c =
      (hitIndices (fun s => s.colour == c) (L.block c)).map (pre.length + ·) := by
  have hsorted : (homeList L.necklace L.blocks c).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply hsorted.eq_of_mem_iff
  · rw [List.pairwise_map]
    exact (hit_sorted _ _).imp fun h => Nat.add_lt_add_left h _
  · intro q
    have hlen : L.necklace.N = pre.length + (L.block c).length + post.length := by
      change (L.slots.map Slot.colour).length = _
      rw [hs]
      simp [Nat.add_assoc]
    have hblock : 0 < (L.block c).length := by simp [Layout.block]
    have hbead (j : ℕ) (hj : j < (L.block c).length) :
        L.necklace.beads[pre.length + j]? = ((L.block c)[j]?).map Slot.colour := by
      change (L.slots.map Slot.colour)[pre.length + j]? = _
      rw [List.getElem?_map, hs, List.append_assoc, List.getElem?_append_right (by omega)]
      rw [show pre.length + j - pre.length = j by omega, List.getElem?_append_left hj]
    have hleft : q ∈ homeList L.necklace L.blocks c ↔
        q < L.necklace.N ∧ IsHome L.necklace L.blocks c q := by simp [homeList]
    rw [hleft]
    simp only [List.mem_map, hitIndices, List.mem_filter, List.mem_range]
    change (q < L.necklace.N ∧ (L.start c ≤ q ∧ q ≤ L.start c + (L.block c).length - 1) ∧
      L.necklace.beads[q]? = some c) ↔ _
    rw [← hstart]
    constructor
    · rintro ⟨_, ⟨hlo, hhi⟩, hval⟩
      let j := q - pre.length
      have hj : j < (L.block c).length := by omega
      have hq : pre.length + j = q := by omega
      rw [← hq, hbead j hj] at hval
      refine ⟨j, ⟨hj, ?_⟩, hq⟩
      rw [List.getElem?_eq_getElem hj] at hval ⊢
      have hc : (L.block c)[j].colour = c := Option.some.inj hval
      simp [hc]
    · rintro ⟨j, ⟨hj, hc⟩, rfl⟩
      refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
      rw [hbead j hj, List.getElem?_eq_getElem hj]
      apply congrArg some
      simpa [List.getElem?_eq_getElem hj] using hc

private theorem home_count_eq_list (a : Necklace) (B : Blocks a.n) (c : Fin a.n) :
    homeCount a B c = (homeList a B c).length := by
  classical
  let l := homeList a B c
  have heq : l.toFinset = (Finset.range a.N).filter (fun q => IsHome a B c q) := by
    ext q
    simp [l, homeList]
  rw [homeCount, ← heq, List.toFinset_card_of_nodup]
  exact (List.nodup_range (n := a.N)).filter _

private theorem shift_home {α β : Type*} (a : α) (f : β → List α) (l : List β) :
    a :: l.flatMap (fun x => f x ++ [a]) = l.flatMap (fun x => a :: f x) ++ [a] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.flatMap_cons, List.append_assoc] using congrArg ((a :: f x) ++ ·) ih

private theorem group_count {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) (good : ∀ i s, s ∈ L.sig c i → s.colour ≠ c)
    (l : List ℕ) :
    (l.flatMap fun i => Slot.home c :: L.sig c i).countP (fun s => s.colour == c) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : (L.sig c i).countP (fun s => s.colour == c) = 0 := by
      rw [List.countP_eq_zero]
      simpa using good i
    simp only [List.flatMap_cons, List.cons_append, List.countP_cons, home_colour, beq_self_eq_true,
      ↓reduceIte, List.countP_append, hi, ih, Nat.zero_add, List.length_cons]

private theorem block_color_count {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) (hm : 0 < mOf I H c)
    (good : ∀ i s, s ∈ L.sig c i → s.colour ≠ c) :
    (L.block c).countP (fun s => s.colour == c) = mOf I H c := by
  rw [Layout.block, shift_home, List.countP_append, group_count L c good]
  simp [Nat.sub_add_cancel hm]

private theorem sum_single_color {ι : Type*} [DecidableEq ι] (d : ι) (f : ι → ℕ) (l : List ι) :
    (l.map (fun c => if c = d then f c else 0)).sum = l.count d * f d := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases h : c = d
    · subst c
      simp [ih, Nat.add_mul, Nat.add_comm]
    · simp [h, ih]

private theorem slots_color_le {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (d : Fin (numColours I)) (hm : 0 < mOf I H d) :
    L.necklace.beads.count d ≤ mOf I H d + sOf I d := by
  let p : Slot (numColours I) → Bool := fun s => s.colour == d
  let ss := L.slots.filter sensorSlot
  let target := (List.finRange (sOf I d)).map (fun k => Slot.sensor d k.val)
  have hsensors : (ss.filter p).length ≤ target.length := by
    apply (slots_sensors_nodup L).filter p |>.length_le_of_subset
    intro s hs
    obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
    cases s with
    | home c => simp [sensorSlot] at hs
    | sensor e k =>
      have he : e = d := by simpa [p, Slot.colour] using hp
      subst e
      simp only [Layout.slots, List.filter_flatMap, block_sensors, List.mem_flatMap] at hs
      obtain ⟨r, _, i, _, hi⟩ := hs
      obtain ⟨j, hj, _⟩ := (sensor_mem_sig L).mp hi
      exact List.mem_map.mpr ⟨j, List.mem_finRange _, congrArg (Slot.sensor d) hj⟩
  have hblock (c : Fin (numColours I)) :
      ((L.block c).filter (fun s => !sensorSlot s)).countP p = if c = d then mOf I H c else 0 := by
    have hh (i : ℕ) : (L.sig c i).filter (fun s => !sensorSlot s) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      cases s with
      | home e => exact (sig_has_no_home L c e i hs).elim
      | sensor _ _ => simp [sensorSlot]
    have hg (l : List ℕ) :
        ((l.flatMap fun i => L.sig c i ++ [Slot.home c]).filter (fun s => !sensorSlot s)).countP p =
          if c = d then l.length else 0 := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons, List.filter_append, List.filter_append, hh, List.nil_append,
          List.countP_append, ih]
        by_cases hc : c = d <;> simp [p, hc, Nat.add_comm]
    by_cases hc : c = d
    · subst c
      simp only [Layout.block, List.filter_cons, home_sensorSlot, Bool.not_false, ↓reduceIte,
        List.countP_cons, hg, p, home_colour, beq_self_eq_true, List.length_range']
      omega
    · simp only [Layout.block, List.filter_cons, home_sensorSlot, Bool.not_false, ↓reduceIte,
        List.countP_cons, hg, p, home_colour, beq_iff_eq, hc]
  have hhomes : (L.slots.filter (fun s => !sensorSlot s)).countP p = mOf I H d := by
    have hs := (Equiv.Perm.map_finRange_perm L.ord).flatMap_right (fun c =>
      (L.block c).filter (fun s => !sensorSlot s))
    have hh := hs.countP_eq p
    simp only [List.flatMap_map] at hh
    rw [Layout.slots, List.filter_flatMap, hh, List.countP_flatMap]
    change ((List.finRange (numColours I)).map (fun c =>
      ((L.block c).filter (fun s => !sensorSlot s)).countP p)).sum = _
    simp_rw [hblock]
    rw [sum_single_color, List.count_finRange, one_mul]
  change (L.slots.map Slot.colour).count d ≤ _
  rw [List.count_eq_countP, List.countP_map]
  change L.slots.countP p ≤ _
  rw [List.countP_eq_countP_filter_add L.slots p sensorSlot, hhomes]
  have hh : ss.countP p ≤ sOf I d := by
    rw [List.countP_eq_length_filter]
    simpa [target] using hsensors
  exact Nat.add_le_add_right hh _ |>.trans_eq (Nat.add_comm _ _)

private theorem blocks_disjoint {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c d : Fin (numColours I)) (hn : c ≠ d) :
    L.blocks.hi c < L.blocks.lo d ∨ L.blocks.hi d < L.blocks.lo c := by
  have hmono (a b : Fin (numColours I)) (hab : L.ord.symm a < L.ord.symm b) :
      L.blocks.hi a < L.blocks.lo b := by
    let l := List.finRange (numColours I)
    let f := fun r => L.block (L.ord r)
    let ia := (L.ord.symm a).val
    let ib := (L.ord.symm b).val
    have hab' : ia < ib := hab
    have hb : ib ≤ l.length := by simp [l, ib, (L.ord.symm b).isLt.le]
    have hia : ia < (l.take ib).length := by rwa [List.length_take_of_le hb]
    have hs := congrArg List.length (split_flatMap (l.take ib) f ia hia)
    have hg : f (l.take ib)[ia] = L.block a := by simp [f, l, ia, List.getElem_take]
    rw [List.length_append, List.length_append, hg, List.take_take, min_eq_left hab'.le] at hs
    have ha := start_eq_take L a
    have hb' := start_eq_take L b
    change L.start a = ((l.take ia).flatMap f).length at ha
    change L.start b = ((l.take ib).flatMap f).length at hb'
    change L.start a + (L.block a).length - 1 < L.start b
    have hv : 0 < (L.block a).length := by simp [Layout.block]
    omega
  rcases lt_or_gt_of_ne (fun h => hn (L.ord.symm.injective h)) with h | h
  · exact Or.inl (hmono c d h)
  · exact Or.inr (hmono d c h)

private theorem block_shape {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) (good : ∀ i s, s ∈ L.sig c i → s.colour ≠ c)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < mOf I H c) :
    ∃ p t : List (Slot (numColours I)),
      L.block c = p ++ [Slot.home c] ++ L.sig c i ++ [Slot.home c] ++ t ∧
      p.countP (fun s => s.colour == c) = i - 1 := by
  let l := List.range' 1 (mOf I H c - 1)
  let f := fun i => Slot.home c :: L.sig c i
  have hix : i - 1 < l.length := by simp [l]; omega
  have hg : l[i - 1] = i := by simp [l]; omega
  have hsplit := split_flatMap l f (i - 1) hix
  rw [hg] at hsplit
  let p := (l.take (i - 1)).flatMap f
  have hp : p.countP (fun s => s.colour == c) = i - 1 := by
    change ((l.take (i - 1)).flatMap (fun i => Slot.home c :: L.sig c i)).countP _ = _
    rw [group_count L c good, List.length_take_of_le hix.le]
  have ht : ∃ t, ((l.drop (i - 1 + 1)).flatMap f) ++ [Slot.home c] = Slot.home c :: t := by
    cases h : l.drop (i - 1 + 1) with
    | nil => exact ⟨[], rfl⟩
    | cons j tail => exact ⟨L.sig c j ++ tail.flatMap f ++ [Slot.home c], by simp [f, List.flatMap_cons, List.append_assoc]⟩
  obtain ⟨t, ht⟩ := ht
  refine ⟨p, t, ?_, hp⟩
  rw [Layout.block, shift_home]
  change l.flatMap f ++ [Slot.home c] = _
  rw [hsplit]
  simp only [p, f, List.append_assoc, List.cons_append, List.nil_append] at ht ⊢
  rw [ht]

private theorem frame_get {α : Type*} (pre mid post : List α) (j : ℕ) (hj : j < mid.length) :
    (pre ++ mid ++ post)[pre.length + j]? = mid[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    show pre.length + j - pre.length = j by omega, List.getElem?_append_left hj]

private theorem block_endpoints {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c : Fin (numColours I)) :
    L.necklace.beads[L.blocks.lo c]? = some c ∧ L.necklace.beads[L.blocks.hi c]? = some c := by
  obtain ⟨pre, post, hs, hp⟩ := slots_split L c
  have hm : 0 < (L.block c).length := by simp [Layout.block]
  have hlo : (L.block c)[0]? = some (Slot.home c) := by simp [Layout.block]
  have hhi : (L.block c)[(L.block c).length - 1]? = some (Slot.home c) := by
    rw [Layout.block, shift_home]
    simp
  change (L.slots.map Slot.colour)[L.start c]? = some c ∧
    (L.slots.map Slot.colour)[L.start c + (L.block c).length - 1]? = some c
  rw [← hp, List.getElem?_map, List.getElem?_map, hs]
  rw [show pre.length = pre.length + 0 by omega, frame_get _ _ _ 0 hm, hlo]
  rw [show pre.length + 0 + (L.block c).length - 1 =
    pre.length + ((L.block c).length - 1) by omega]
  rw [frame_get _ _ _ _ (by omega), hhi]
  simp

private theorem color_indices (a : Necklace) (c : Fin a.n) :
    ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c)).card = a.beads.count c := by
  classical
  let l := List.finRange a.N
  have hl : l.toFinset = Finset.univ := List.toFinset_finRange _
  have hmap : l.map a.beads.get = a.beads := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  calc
    _ = l.countP (fun q => decide (a.beads.get q = c)) := by
      rw [← hl, (List.nodup_finRange _).card_eq_countP]
    _ = (l.map a.beads.get).count c := by
      rw [List.count_eq_countP, List.countP_map]
      congr 1
    _ = _ := by rw [hmap]

private theorem flip_lab (a : Necklace) (l : Fin a.N → Bool) (q : ℕ) (hq : q < a.N) :
    a.lab (fun i => !l i) q = !a.lab l q := by simp [Necklace.lab, hq]

private theorem flip_split (a : Necklace) (l : Fin a.N → Bool) (hl : a.IsSplit l) :
    a.IsSplit (fun i => !l i) := by
  classical
  refine ⟨?_, ?_⟩
  · intro c
    let s := (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c)
    have htot : s.card = a.beads.count c := color_indices a c
    have hpart := Finset.card_filter_add_card_filter_not (s := s) (fun q => l q = true)
    have hneg : (s.filter fun q => ¬ l q = true) =
        (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ (!l q) = true) := by
      ext q
      cases h : l q <;> simp [s, h]
    have hpos : (s.filter fun q => l q = true) =
        (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ l q = true) := by
      ext q
      simp [s]
    rw [hpos, hneg, htot] at hpart
    have hb := hl.1 c
    change 2 * ((Finset.univ : Finset (Fin a.N)).filter
      (fun q => a.beads.get q = c ∧ (!l q) = true)).card = a.beads.count c
    omega
  · have heq : a.cuts (fun i => !l i) = a.cuts l := by
      ext q
      simp only [Necklace.cuts, Finset.mem_filter, Finset.mem_range]
      by_cases hq : q < a.N - 1
      · simp [hq, flip_lab a l q (by omega), flip_lab a l (q + 1) (by omega)]
      · simp [hq]
    rw [heq]
    exact hl.2

private theorem norm_split {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (l : Fin L.necklace.N → Bool) (hl : L.necklace.IsSplit l) :
    L.necklace.IsSplit (L.normLab l) ∧ L.necklace.lab (L.normLab l) 0 = false := by
  cases h : L.necklace.lab l 0 with
  | false => exact ⟨by simpa [Layout.normLab, h] using hl, by simp [Layout.normLab, h]⟩
  | true =>
    have h0 : 0 < L.necklace.N := by
      by_contra! hn
      simp [Necklace.lab, hn] at h
    refine ⟨by simpa [Layout.normLab, h] using flip_split L.necklace l hl, ?_⟩
    simp [Layout.normLab, h, flip_lab L.necklace l 0 h0]

private theorem segment_of_sensor {I : PCInst} {H : HalfSizes} (L : Layout I H)
    (c d : Fin (numColours I)) (i k : ℕ) (hi : 1 ≤ i) (him : i < mOf I H c)
    (good : ∀ i' s, s ∈ L.sig c i' → s.colour ≠ c)
    (hm : Slot.sensor d k ∈ L.sig c i) :
    InSegment L.necklace L.blocks c i (L.sensorPos d k) := by
  obtain ⟨p, t, hb, hcnt⟩ := block_shape L c good i hi him
  obtain ⟨pre, post, hs, hp⟩ := slots_split L c
  let P := (hitIndices (fun s => s.colour == c) p).map (pre.length + ·)
  have hP : P.length = i - 1 := by simp [P, hit_length, hcnt]
  have hhit : hitIndices (fun s => s.colour == c) (L.sig c i) = [] := by
    apply List.length_eq_zero_iff.mp
    rw [hit_length, List.countP_eq_zero]
    simpa using good i
  have hsingle : hitIndices (fun s : Slot (numColours I) => s.colour == c) [Slot.home c] = [0] := by
    simp [hitIndices]
  have hlist : ∃ tail, homeList L.necklace L.blocks c =
      P ++ [pre.length + p.length, pre.length + p.length + 1 + (L.sig c i).length] ++ tail := by
    rw [home_list_slice L c hs hp, hb]
    simp only [hit_append, hhit, hsingle, List.map_nil, List.append_nil, List.map_append, List.map_map,
      List.map_cons, List.length_append, List.length_singleton, Function.comp_def, Nat.add_zero]
    refine ⟨(hitIndices (fun s => s.colour == c) t).map
      (fun x => pre.length + (p.length + (1 + ((L.sig c i).length + (1 + x))))), ?_⟩
    simp [P, List.append_assoc, Nat.add_assoc]
  obtain ⟨tail, hlist⟩ := hlist
  have hl : home L.necklace L.blocks c i = pre.length + p.length := by
    change (homeList L.necklace L.blocks c).getD (i - 1) 0 = _
    rw [hlist, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp [hP]
  have hr : home L.necklace L.blocks c (i + 1) = pre.length + p.length + 1 + (L.sig c i).length := by
    change (homeList L.necklace L.blocks c).getD (i + 1 - 1) 0 = _
    rw [hlist, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    have hh : i - P.length = 1 := by omega
    simp [hh]
  let front := pre ++ p ++ [Slot.home c]
  have hframe : L.slots = front ++ L.sig c i ++ ([Slot.home c] ++ t ++ post) := by
    rw [hs, hb]
    simp [front, List.append_assoc]
  have hnot : Slot.sensor d k ∉ front := by
    intro h
    have nd := slots_sensors_nodup L
    rw [hframe, List.append_assoc, List.filter_append, List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_filter.mpr ⟨h, rfl⟩) _
      (List.mem_filter.mpr ⟨List.mem_append_left _ hm, rfl⟩) rfl
  have hidx : L.sensorPos d k = front.length + (L.sig c i).idxOf (Slot.sensor d k) := by
    rw [Layout.sensorPos, hframe, List.append_assoc, List.idxOf_append, if_neg hnot,
      List.idxOf_append, if_pos hm]
    omega
  have hidx' := List.idxOf_lt_length_iff.mpr hm
  have hfront : front.length = pre.length + p.length + 1 := by simp [front, Nat.add_assoc]
  have hcount : homeCount L.necklace L.blocks c = mOf I H c := by
    calc
      _ = (homeList L.necklace L.blocks c).length := home_count_eq_list L.necklace L.blocks c
      _ = _ := by
        rw [home_list_slice L c hs hp, List.length_map, hit_length]
        exact block_color_count L c (by omega) good
  exact ⟨hi, by omega, by omega, by omega⟩

end NecklacePPAD.Main

open NecklacePPAD.Main NecklacePPAD.Main.Blocks LpBallVI.Affine

theorem solution (H : HalfSizes) (hNOR : 5 ≤ H.bNOR) (hNP : 4 ≤ H.bNP) (hNOT : 3 ≤ H.bNOT)
    (I : PCInst) (hI : I.WellFormed) (L : Layout I H) (ℓ : Fin L.necklace.N → Bool)
    (hℓ : L.necklace.IsSplit ℓ) (d : Fin (numColours I)) (k : Fin (gad I d).inputs.length)
    (hy : L.val ℓ ((gad I d).inputs.get k) ≠ .bot) :
    PVal.ofBool (L.necklace.lab (L.normLab ℓ) (L.sensorPos d k.val)) =
      L.val ℓ ((gad I d).inputs.get k) := by
  have facts := gadget_facts I hI H hNOR hNP hNOT
  have good := sig_other_colour L (fun c p hp => (facts c).2 p hp |>.2.2)
  have hsize (c : Fin (numColours I)) : sOf I c < mOf I H c := by
    have h := (facts c).1
    unfold mOf
    omega
  have hParity : L.necklace.IsNecklace := by
    intro c
    have h := hℓ.1 c
    exact ⟨((Finset.univ : Finset (Fin L.necklace.N)).filter
      (fun q => L.necklace.beads.get q = c ∧ ℓ q = true)).card, by omega⟩
  have hRigid : L.necklace.IsRigid L.blocks := by
    refine ⟨?_, blocks_disjoint L, ?_⟩
    · intro c
      obtain ⟨pre, post, hs, hp⟩ := slots_split L c
      have hn : L.necklace.N = pre.length + (L.block c).length + post.length := by
        change (L.slots.map Slot.colour).length = _
        rw [hs]
        simp [Nat.add_assoc]
      have hn' : 0 < (L.block c).length := by simp [Layout.block]
      change (L.start c ≤ L.start c + (L.block c).length - 1) ∧
        L.start c + (L.block c).length - 1 < L.necklace.N
      omega
    · intro c
      obtain ⟨pre, post, hs, hp⟩ := slots_split L c
      have hpos : 0 < mOf I H c := by have := hsize c; omega
      have hh : homeCount L.necklace L.blocks c = mOf I H c := by
        calc
          _ = (homeList L.necklace L.blocks c).length := home_count_eq_list L.necklace L.blocks c
          _ = _ := by rw [home_list_slice L c hs hp, List.length_map, hit_length,
            block_color_count L c hpos (good c)]
      calc
        L.necklace.beads.count c ≤ mOf I H c + sOf I c := slots_color_le L c hpos
        _ < 2 * mOf I H c := by have := hsize c; omega
        _ = 2 * homeCount L.necklace L.blocks c := congrArg (2 * ·) hh.symm
  let y := (gad I d).inputs.get k
  change L.val ℓ y ≠ .bot at hy
  change _ = L.val ℓ y
  cases hhost : host I y with
  | none => simp [Layout.val, hhost] at hy
  | some c =>
    let i := seg I H L.ord y
    have hval : L.val ℓ y = reading L.necklace L.blocks (L.normLab ℓ) c i := by
      simp [Layout.val, hhost, i]
    have hth := (facts c).2 _ (threshold_output hhost)
    have hs := (facts c).1
    have hb : 1 ≤ i ∧ i < mOf I H c := by
      change 1 ≤ seg I H L.ord y ∧ seg I H L.ord y < mOf I H c
      simp only [seg, hhost, sigmaSeg, mOf]
      split <;> omega
    have hm : Slot.sensor d k.val ∈ L.sig c i := (sensor_mem_sig L).mpr ⟨k, rfl, hhost, rfl⟩
    have hin := segment_of_sensor L c d i k.val hb.1 hb.2 (good c) hm
    have hlr := block_endpoints L c
    have hnorm := norm_split L ℓ hℓ
    rw [hval] at hy ⊢
    exact (lemma_4_5 L.necklace L.blocks hParity hRigid (L.normLab ℓ) hnorm.1 hnorm.2 c
      hlr.1 hlr.2 i hin.1 hin.2.1).1 hy _ hin
