-- Prove2me | solution 1 for Plinko.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T23:24:07.648288+00:00
-- url     : https://prove2.me/submissions/bfe7d424-15e3-4a67-8a6c-514144d788f2

import Definitions.hex_b2.hex_a6.Def_Plinko

-- ===== Tree =====

namespace Plinko

open Finset

/-- generic unfolding -/
theorem descend_eq (κ : Splits) (g : Node → ℕ → Bool) (v : Node) :
    descend κ g v = if v.low < v.high then
      (if g v (min (κ v) v.count) then descend κ g (v.left (min (κ v) v.count))
        else descend κ g (v.right (min (κ v) v.count))) else v := by
  rw [descend]

/-- leaf bounds for any walk -/
theorem descend_bounds (κ : Splits) (g : Node → ℕ → Bool) :
    ∀ (k : ℕ) (v : Node), v.high - v.low = k → v.low ≤ v.high →
      v.low ≤ (descend κ g v).low ∧ (descend κ g v).low = (descend κ g v).high ∧
      (descend κ g v).high ≤ v.high ∧
      v.start ≤ (descend κ g v).start ∧
      (descend κ g v).start + (descend κ g v).count ≤ v.start + v.count := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hle
    rw [descend_eq]
    split_ifs with h1 h2
    · have hm1 : v.low ≤ v.mid := by unfold Node.mid; omega
      have hm2 : v.mid < v.high := by unfold Node.mid; omega
      have e1 : (v.left (min (κ v) v.count)).low = v.low := rfl
      have e2 : (v.left (min (κ v) v.count)).high = v.mid := rfl
      have e3 : (v.left (min (κ v) v.count)).start = v.start := rfl
      have e4 : (v.left (min (κ v) v.count)).count = min (κ v) v.count := rfl
      have := ih _ (by omega) (v.left (min (κ v) v.count)) rfl (by omega)
      have := min_le_right (κ v) v.count
      omega
    · have hm1 : v.low ≤ v.mid := by unfold Node.mid; omega
      have hm2 : v.mid < v.high := by unfold Node.mid; omega
      have e1 : (v.right (min (κ v) v.count)).low = v.mid + 1 := rfl
      have e2 : (v.right (min (κ v) v.count)).high = v.high := rfl
      have e3 : (v.right (min (κ v) v.count)).start = v.start + min (κ v) v.count := rfl
      have e4 : (v.right (min (κ v) v.count)).count = v.count - min (κ v) v.count := rfl
      have := ih _ (by omega) (v.right (min (κ v) v.count)) rfl (by omega)
      have := min_le_right (κ v) v.count
      omega
    · omega

/-- forward leaf of `x` is `y` iff `x` is in the backward leaf of `y` -/
theorem descend_fwd_bwd (κ : Splits) :
    ∀ (k : ℕ) (v : Node), v.high - v.low = k → v.low ≤ v.high →
      ∀ x y : ℕ, v.start ≤ x → x < v.start + v.count → v.low ≤ y → y ≤ v.high →
      ((descend κ (fun u s => decide (x < u.start + s)) v).low = y ↔
        ((descend κ (fun u _ => decide (y ≤ u.mid)) v).start ≤ x ∧
          x < (descend κ (fun u _ => decide (y ≤ u.mid)) v).start +
            (descend κ (fun u _ => decide (y ≤ u.mid)) v).count)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hle x y hx1 hx2 hy1 hy2
    rw [descend_eq κ (fun u s => decide (x < u.start + s)) v,
      descend_eq κ (fun u _ => decide (y ≤ u.mid)) v]
    by_cases hlt : v.low < v.high
    swap
    · simp only [hlt, if_false]; omega
    simp only [hlt, if_true]
    have hm1 : v.low ≤ v.mid := by unfold Node.mid; omega
    have hm2 : v.mid < v.high := by unfold Node.mid; omega
    set s := min (κ v) v.count with hs
    have hsc : s ≤ v.count := min_le_right _ _
    have l1 : (v.left s).low = v.low := rfl
    have l2 : (v.left s).high = v.mid := rfl
    have l3 : (v.left s).start = v.start := rfl
    have l4 : (v.left s).count = s := rfl
    have r1 : (v.right s).low = v.mid + 1 := rfl
    have r2 : (v.right s).high = v.high := rfl
    have r3 : (v.right s).start = v.start + s := rfl
    have r4 : (v.right s).count = v.count - s := rfl
    by_cases hxs : x < v.start + s <;> by_cases hym : y ≤ v.mid <;>
      simp only [hxs, hym, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    · exact ih _ (by omega) (v.left s) rfl (by omega)
        x y (by omega) (by omega)
        (by omega) (by omega)
    · have b1 := descend_bounds κ (fun u s => decide (x < u.start + s)) _ (v.left s) rfl
        (by omega)
      have b2 := descend_bounds κ (fun u _ => decide (y ≤ u.mid)) _ (v.right s) rfl
        (by omega)
      omega
    · have b1 := descend_bounds κ (fun u s => decide (x < u.start + s)) _ (v.right s) rfl
        (by omega)
      have b2 := descend_bounds κ (fun u _ => decide (y ≤ u.mid)) _ (v.left s) rfl
        (by omega)
      omega
    · exact ih _ (by omega) (v.right s) rfl (by omega)
        x y (by omega) (by omega)
        (by omega) (by omega)

theorem sampler_inverse' {n m : ℕ} [NeZero m] (κ : Splits) (y : Fin m) :
    (sampleInv κ y : Finset (Fin n)) = Finset.univ.filter (fun x => sample κ x = y) := by
  have hm := Nat.pos_of_neZero m
  ext x
  simp only [sampleInv, sample, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  have key := descend_fwd_bwd κ _ (root n m) rfl (by simp [root]) x.val y.val
    (by simp [root]) (by simp [root]) (by simp [root]) (by simp only [root]; omega)
  have b := descend_bounds κ (fun u s => decide (x.val < u.start + s)) _ (root n m) rfl
    (by simp [root])
  have r3 : (root n m).low = 0 := rfl
  have r4 : (root n m).high = m - 1 := rfl
  rw [show min (descend κ (fun v s => decide (x.val < v.start + s)) (root n m)).low (m - 1) =
    (descend κ (fun v s => decide (x.val < v.start + s)) (root n m)).low from
    min_eq_left (by omega)]
  exact key.symm

end Plinko

-- ===== Scheme =====

namespace Plinko

open Finset

variable {c w h : ℕ}

theorem two_eq_zero_bit (a : Bit) : a + a = 0 := by
  fin_cases a <;> decide

theorem parity_update (D : DB c w) (x : Idx c w) (d : Bit) (s : Finset (Fin c))
    (o : Fin c → Fin w) :
    parity (Function.update D x d) s o =
      parity D s o + (if x.1 ∈ s ∧ o x.1 = x.2 then d - D x else 0) := by
  classical
  unfold parity
  have : ∀ a ∈ s, Function.update D x d (a, o a) =
      D (a, o a) + (if a = x.1 then (if o x.1 = x.2 then d - D x else 0) else 0) := by
    intro a _
    show _ = D (a, o a) + (if a = x.1 then (if o x.1 = x.2 then d - D x else 0) else 0)
    by_cases hax : a = x.1
    · by_cases ho : o a = x.2
      · have e : (a, o a) = x := Prod.ext hax ho
        have ho' : o x.1 = x.2 := hax ▸ ho
        rw [e, Function.update_self, if_pos hax, if_pos ho']
        ring
      · have e : (a, o a) ≠ x := fun h => ho (congrArg Prod.snd h)
        have ho' : ¬ o x.1 = x.2 := fun h' => ho (hax ▸ h')
        rw [Function.update_of_ne e, if_pos hax, if_neg ho', add_zero]
    · have e : (a, o a) ≠ x := fun h => hax (congrArg Prod.fst h)
      rw [Function.update_of_ne e, if_neg hax, add_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hx : x.1 ∈ s <;> by_cases ho : o x.1 = x.2 <;> simp [hx, ho]

theorem parity_congr (D : DB c w) (s : Finset (Fin c)) (o o' : Fin c → Fin w)
    (h : ∀ a ∈ s, o a = o' a) : parity D s o = parity D s o' := by
  unfold parity
  exact Finset.sum_congr rfl (fun a ha => by rw [h a ha])

theorem parity_compl (D : DB c w) (s : Finset (Fin c)) (o : Fin c → Fin w) :
    parity D sᶜᶜ o = parity D s o := by rw [compl_compl]

theorem offInv_mem (O : Offsets c w h) (hO : O.Correct) (x : Idx c w) (j : Fin h) :
    j ∈ O.inv x.1 x.2 ↔ O.off x.1 j = x.2 := by
  rw [hO]; simp

/-- Consistency of one slot. `has y j` says the cache holds `y` with slot `j`. -/
def SlotOK (O : Offsets c w h) (D : DB c w) (has : Idx c w → Fin h → Prop) (j : Fin h) :
    Slot c w → Prop
  | .empty => True
  | .regular P p => p = parity D P (fun a => O.off a j)
  | .backup B p q => p = parity D B (fun a => O.off a j) ∧ q = parity D Bᶜ (fun a => O.off a j)
  | .promoted P y p => y.1 ∉ P ∧ p = parity D P (fun a => O.off a j) + D y ∧ has y j

def HasC (cache : Idx c w → Option (Bit × Fin h)) (y : Idx c w) (j : Fin h) : Prop :=
  ∃ a, cache y = some (a, j)

/-- The consistency invariant. -/
def Inv (O : Offsets c w h) (D : DB c w) (st : State c w h) : Prop :=
  (∀ j, SlotOK O D (HasC st.cache) j (st.slot j)) ∧ (∀ x a j, st.cache x = some (a, j) → a = D x)

def Slot.holds (x : Idx c w) : Slot c w → Prop
  | .promoted _ y _ => y = x
  | _ => False

theorem slotOK_mono (O : Offsets c w h) (D : DB c w) (has has' : Idx c w → Fin h → Prop)
    (hh : ∀ y j, has y j → has' y j) (j : Fin h) (s : Slot c w) :
    SlotOK O D has j s → SlotOK O D has' j s := by
  cases s <;> simp only [SlotOK] <;> tauto

/-- effect of the inversion loop on one slot -/
theorem slotOK_touch (O : Offsets c w h) (D : DB c w) (has : Idx c w → Fin h → Prop)
    (x : Idx c w) (d : Bit) (j : Fin h) (s : Slot c w) (hs : SlotOK O D has j s)
    (hnx : ¬ s.holds x) :
    SlotOK O (Function.update D x d) has j
      (if O.off x.1 j = x.2 then s.flip x (d - D x) else s) := by
  classical
  cases s with
  | empty => split_ifs <;> simp [Slot.flip, SlotOK]
  | regular P p =>
    simp only [SlotOK] at hs
    by_cases hoff : O.off x.1 j = x.2 <;> by_cases hxP : x.1 ∈ P <;>
      simp [Slot.flip, SlotOK, hoff, hxP, parity_update, hs]
  | backup B p q =>
    simp only [SlotOK] at hs
    obtain ⟨h1, h2⟩ := hs
    by_cases hoff : O.off x.1 j = x.2 <;> by_cases hxP : x.1 ∈ B <;>
      simp [Slot.flip, SlotOK, hoff, hxP, parity_update, h1, h2]
  | promoted P y p =>
    simp only [SlotOK] at hs
    simp only [Slot.holds] at hnx
    obtain ⟨hyP, hp, hh⟩ := hs
    have hne : y ≠ x := hnx
    by_cases hoff : O.off x.1 j = x.2 <;> by_cases hxP : x.1 ∈ P <;>
      simp [Slot.flip, SlotOK, hoff, hxP, hyP, parity_update, hp, hh,
        Function.update_of_ne hne] <;> ring

theorem holds_has (O : Offsets c w h) (D : DB c w) (st : State c w h) (j : Fin h)
    (hs : SlotOK O D (HasC st.cache) j (st.slot j)) (x : Idx c w) (hx : (st.slot j).holds x) :
    HasC st.cache x j := by
  cases h : st.slot j with
  | promoted P y p =>
    rw [h] at hs hx
    simp only [Slot.holds] at hx
    simp only [SlotOK] at hs
    exact hx ▸ hs.2.2
  | _ => rw [h] at hx; simp [Slot.holds] at hx

theorem inv_update (O : Offsets c w h) (hO : O.Correct) (D : DB c w) (st : State c w h)
    (hI : Inv O D st) (x : Idx c w) (d : Bit) :
    Inv O (Function.update D x d) (updateHint O st x (d - D x)) := by
  classical
  obtain ⟨hS, hC⟩ := hI
  have touchEq : ∀ j, (st.touch O x (d - D x)).slot j =
      if O.off x.1 j = x.2 then (st.slot j).flip x (d - D x) else st.slot j := by
    intro j
    simp only [State.touch]
    by_cases hoff : O.off x.1 j = x.2
    · rw [if_pos ((offInv_mem O hO x j).2 hoff), if_pos hoff]
    · rw [if_neg (fun h => hoff ((offInv_mem O hO x j).1 h)), if_neg hoff]
  unfold updateHint
  cases hcx : st.cache x with
  | none =>
    simp only
    refine ⟨fun j => ?_, fun y a j hy => ?_⟩
    · rw [touchEq]
      have hnx : ¬ (st.slot j).holds x := by
        intro hx
        obtain ⟨a, ha⟩ := holds_has O D st j (hS j) x hx
        rw [hcx] at ha; exact absurd ha (by simp)
      have := slotOK_touch O D (HasC st.cache) x d j _ (hS j) hnx
      exact slotOK_mono O _ _ _ (fun y j h => h) j _ this
    · have hy' : st.cache y = some (a, j) := hy
      have hyx : y ≠ x := by rintro rfl; rw [hcx] at hy'; simp at hy'
      rw [Function.update_of_ne hyx]
      exact hC y a j hy'
  | some aj =>
    obtain ⟨a, j1⟩ := aj
    simp only
    have hax : a = D x := hC x a j1 hcx
    have hasMono : ∀ y j, HasC st.cache y j →
        HasC (Function.update (st.touch O x (d - D x)).cache x (some (a + (d - D x), j1))) y j := by
      rintro y j ⟨b, hb⟩
      by_cases hyx : y = x
      · subst hyx
        rw [hcx] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        exact ⟨a + (d - D y), by simp [State.touch]⟩
      · exact ⟨b, by rw [Function.update_of_ne hyx]; exact hb⟩
    refine ⟨fun j => ?_, fun y b j hy => ?_⟩
    · simp only
      by_cases hj : j = j1
      · subst hj
        rw [Function.update_self, touchEq]
        cases hs : st.slot j with
        | promoted P y p =>
          have hsj := hS j
          rw [hs] at hsj
          simp only [SlotOK] at hsj
          obtain ⟨hyP, hp, hh⟩ := hsj
          by_cases hyx : y = x
          · subst hyx
            have hoffs : (if O.off y.1 j = y.2 then Slot.flip y (d - D y) (Slot.promoted P y p)
                else Slot.promoted P y p) = Slot.promoted P y p := by
              split_ifs <;> simp [Slot.flip, hyP]
            rw [hoffs]
            simp only [if_true]
            refine ⟨hyP, ?_, hasMono y j hh⟩
            rw [parity_update, if_neg (fun h => hyP h.1), hp]
            simp
            try ring
          · have hnx : ¬ (Slot.promoted P y p).holds x := by simp [Slot.holds, hyx]
            have := slotOK_touch O D (HasC st.cache) x d j (Slot.promoted P y p)
              (by rw [← hs]; exact hS j) hnx
            have := slotOK_mono O _ _ _ hasMono j _ this
            revert this
            by_cases hoff : O.off x.1 j = x.2 <;> by_cases hxP : x.1 ∈ P <;>
              simp [hoff, hxP, Slot.flip, hyx]
        | empty =>
          have := slotOK_mono O _ _ _ hasMono j _
            (slotOK_touch O D (HasC st.cache) x d j .empty (by rw [← hs]; exact hS j) (by simp [Slot.holds]))
          revert this; split_ifs <;> simp [Slot.flip]
        | regular P p =>
          have := slotOK_mono O _ _ _ hasMono j _
            (slotOK_touch O D (HasC st.cache) x d j (.regular P p) (by rw [← hs]; exact hS j) (by simp [Slot.holds]))
          revert this; split_ifs <;> simp only [Slot.flip] <;> (try split_ifs) <;> exact id
        | backup B p q =>
          have := slotOK_mono O _ _ _ hasMono j _
            (slotOK_touch O D (HasC st.cache) x d j (.backup B p q) (by rw [← hs]; exact hS j) (by simp [Slot.holds]))
          revert this; split_ifs <;> simp only [Slot.flip] <;> (try split_ifs) <;> exact id
      · rw [Function.update_of_ne hj, touchEq]
        have hnx : ¬ (st.slot j).holds x := by
          intro hx
          obtain ⟨b, hb⟩ := holds_has O D st j (hS j) x hx
          rw [hcx] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          exact hj hb.2.symm
        exact slotOK_mono O _ _ _ hasMono j _ (slotOK_touch O D (HasC st.cache) x d j _ (hS j) hnx)
    · simp only at hy
      by_cases hyx : y = x
      · subst hyx
        rw [Function.update_self] at hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, -⟩ := hy
        rw [hax]; simp
      · rw [Function.update_of_ne hyx] at hy
        rw [Function.update_of_ne hyx]
        exact hC y b j hy

theorem ans_correct (D : DB c w) (E : Finset (Fin c)) (o pad : Fin c → Fin w) (p : Bit)
    (i : Idx c w) (b : Bool) (hp : p = parity D E o) (hiE : i.1 ∈ E) (hoi : o i.1 = i.2) :
    p + (if b then parity D (if b then (E.erase i.1)ᶜ else E.erase i.1)ᶜ
          (fun a => if a ∈ E.erase i.1 then o a else pad a)
        else parity D (if b then (E.erase i.1)ᶜ else E.erase i.1)
          (fun a => if a ∈ E.erase i.1 then o a else pad a)) = D i := by
  have hS : parity D (E.erase i.1) (fun a => if a ∈ E.erase i.1 then o a else pad a) =
      parity D (E.erase i.1) o :=
    parity_congr D _ _ _ (fun a ha => by simp only [if_pos ha])
  have hr : (if b then parity D (if b then (E.erase i.1)ᶜ else E.erase i.1)ᶜ
          (fun a => if a ∈ E.erase i.1 then o a else pad a)
        else parity D (if b then (E.erase i.1)ᶜ else E.erase i.1)
          (fun a => if a ∈ E.erase i.1 then o a else pad a)) = parity D (E.erase i.1) o := by
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false, compl_compl, hS]
  rw [hr, hp]
  unfold parity
  rw [← Finset.sum_erase_add E _ hiE, hoi]
  have : (i.1, i.2) = i := rfl
  rw [this, add_comm (∑ x ∈ E.erase i.1, D (x, o x)) (D i), add_assoc, two_eq_zero_bit, add_zero]

theorem view_spec (O : Offsets c w h) (D : DB c w) (has : Idx c w → Fin h → Prop) (j : Fin h)
    (s : Slot c w) (hs : SlotOK O D has j s) (i : Idx c w) (hacc : s.accepts i = true)
    (hoff : O.off i.1 j = i.2) (E : Finset (Fin c)) (o : Fin c → Fin w) (p : Bit)
    (hv : s.view O j = some (E, o, p)) : p = parity D E o ∧ i.1 ∈ E ∧ o i.1 = i.2 := by
  classical
  cases s with
  | regular P q =>
    simp only [Slot.view, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp only [SlotOK] at hs
    simp only [Slot.accepts, decide_eq_true_eq] at hacc
    exact ⟨hs, hacc, hoff⟩
  | promoted P y q =>
    simp only [Slot.view, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp only [SlotOK] at hs
    obtain ⟨hyP, hq, -⟩ := hs
    simp only [Slot.accepts, decide_eq_true_eq] at hacc
    refine ⟨?_, ?_, ?_⟩
    · unfold parity
      rw [Finset.sum_insert hyP, Function.update_self, hq]
      unfold parity
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have : a ≠ y.1 := fun e => hyP (e ▸ ha)
      rw [Function.update_of_ne this]
    · rcases hacc with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h]; exact Finset.mem_insert_self _ _
    · rcases hacc with h | h
      · have : i.1 ≠ y.1 := fun e => hyP (e ▸ h)
        rw [Function.update_of_ne this]; exact hoff
      · subst h; simp
  | empty => simp [Slot.view] at hv
  | backup B q r => simp [Slot.view] at hv

theorem firstBackup_spec (st : State c w h) (j0 : Fin h) (h : firstBackup st = some j0) :
    (st.slot j0).isBackup = true := by
  unfold firstBackup at h
  simp only at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  subst h
  have := Finset.min'_mem _ hs
  simpa using this

theorem queryStep_spec (O : Offsets c w h) (hO : O.Correct) (D : DB c w) (st : State c w h)
    (hI : Inv O D st) (x : Idx c w) (κ : Coins c w h) :
    Inv O D (queryStep O st D x κ).2 ∧ ∀ a, (queryStep O st D x κ).1 = some a → a = D x := by
  classical
  obtain ⟨hS, hC⟩ := hI
  unfold queryStep
  dsimp only
  set i := (if (st.cache x).isSome = true then κ.fresh else x) with hi
  by_cases h1 : (st.cache i).isSome = true
  · rw [if_pos h1]; exact ⟨⟨hS, hC⟩, by simp⟩
  rw [if_neg h1]
  by_cases h2 : κ.hint ∈ O.inv i.1 i.2 ∧ (st.slot κ.hint).accepts i = true
  swap
  · rw [if_pos h2]; exact ⟨⟨hS, hC⟩, by simp⟩
  rw [if_neg (not_not_intro h2)]
  obtain ⟨hmem, hacc⟩ := h2
  have hoff : O.off i.1 κ.hint = i.2 := (offInv_mem O hO i κ.hint).1 hmem
  have hcn : st.cache i = none := by simpa using h1
  cases hv : (st.slot κ.hint).view O κ.hint with
  | none => simp only; exact ⟨⟨hS, hC⟩, by simp⟩
  | some v =>
    obtain ⟨E, o, p⟩ := v
    cases hf : firstBackup st with
    | none => exact ⟨⟨hS, hC⟩, by simp⟩
    | some j0 =>
      dsimp only
      obtain ⟨hp, hiE, hoi⟩ := view_spec O D _ κ.hint _ (hS κ.hint) i hacc hoff E o p hv
      have hans := ans_correct D E o κ.pad p i κ.b hp hiE hoi
      set ans := p + (if κ.b then parity D (if κ.b then (E.erase i.1)ᶜ else E.erase i.1)ᶜ
          (fun a => if a ∈ E.erase i.1 then o a else κ.pad a)
        else parity D (if κ.b then (E.erase i.1)ᶜ else E.erase i.1)
          (fun a => if a ∈ E.erase i.1 then o a else κ.pad a)) with hansdef
      have hb := firstBackup_spec st j0 hf
      have hne : κ.hint ≠ j0 := by
        intro e
        rw [e] at hacc
        cases hs : st.slot j0 <;> rw [hs] at hacc hb <;> simp [Slot.accepts, Slot.isBackup] at hacc hb
      have hasMono : ∀ y j, HasC st.cache y j →
          HasC (Function.update st.cache i (some (ans, j0))) y j := by
        rintro y j ⟨b, hb'⟩
        have : y ≠ i := by rintro rfl; rw [hcn] at hb'; simp at hb'
        exact ⟨b, by rw [Function.update_of_ne this]; exact hb'⟩
      refine ⟨⟨fun j => ?_, fun y b j hy => ?_⟩, fun a ha => ?_⟩
      · by_cases hj0 : j = j0
        · subst hj0
          simp only [Function.update_self]
          have hsj := hS j
          cases hs : st.slot j with
          | backup B q r =>
            rw [hs] at hsj
            simp only [SlotOK] at hsj
            obtain ⟨hq, hr⟩ := hsj
            simp only [promote]
            by_cases hiB : i.1 ∈ B
            · simp only [if_pos hiB, SlotOK]
              refine ⟨by simpa using hiB, by rw [hr, hans], ⟨ans, by simp⟩⟩
            · simp only [if_neg hiB, SlotOK]
              refine ⟨hiB, by rw [hq, hans], ⟨ans, by simp⟩⟩
          | _ => rw [hs] at hb; simp [Slot.isBackup] at hb
        · simp only [Function.update_of_ne hj0]
          by_cases hjh : j = κ.hint
          · subst hjh; simp [SlotOK]
          · simp only [Function.update_of_ne hjh]
            exact slotOK_mono O D _ _ hasMono j _ (hS j)
      · simp only at hy
        by_cases hyi : y = i
        · subst hyi
          rw [Function.update_self] at hy
          simp only [Option.some.injEq, Prod.mk.injEq] at hy
          rw [← hy.1, hans]
        · rw [Function.update_of_ne hyi] at hy
          exact hC y b j hy
      · simp only [Option.some.injEq] at ha
        rw [← ha]
        by_cases hix : i = x
        · rw [if_pos hix, hans, hix]
        · rw [if_neg hix]
          have hcx : (st.cache x).isSome = true := by
            by_contra hc
            apply hix
            rw [hi, if_neg hc]
          obtain ⟨⟨a', j'⟩, hx'⟩ := Option.isSome_iff_exists.1 hcx
          rw [hx']
          simp only [Option.map_some, Option.getD_some]
          exact hC x a' j' hx'

theorem touch_cache (O : Offsets c w h) (st : State c w h) (x : Idx c w) (u : Bit) :
    (st.touch O x u).cache = st.cache := rfl

theorem init_inv (O : Offsets c w h) (hO : O.Correct) (D : DB c w) :
    ∀ (L : List (Idx c w)) (st : State c w h) (Dp : DB c w), Inv O Dp st →
      (∀ y, st.cache y = none) → L.Nodup → (∀ y ∈ L, Dp y = 0) →
      Inv O (fun y => if y ∈ L then D y else Dp y)
        (L.foldl (fun st x => st.touch O x (D x)) st) ∧
      (∀ y, (L.foldl (fun st x => st.touch O x (D x)) st).cache y = none) := by
  classical
  intro L
  induction L with
  | nil =>
    intro st Dp hI hc _ _
    exact ⟨by simpa using hI, hc⟩
  | cons x L ih =>
    intro st Dp hI hc hnd hz
    rw [List.nodup_cons] at hnd
    have hupd : updateHint O st x (D x - Dp x) = st.touch O x (D x) := by
      unfold updateHint
      rw [hc x, hz x List.mem_cons_self, sub_zero]
    have hI1 := inv_update O hO Dp st hI x (D x)
    rw [hupd] at hI1
    have := ih (st.touch O x (D x)) (Function.update Dp x (D x)) hI1
      (fun y => by rw [touch_cache]; exact hc y) hnd.2
      (fun y hy => by
        have : y ≠ x := fun e => hnd.1 (e ▸ hy)
        rw [Function.update_of_ne this]; exact hz y (List.mem_cons_of_mem _ hy))
    simp only [List.foldl_cons]
    refine ⟨?_, this.2⟩
    convert this.1 using 1
    funext y
    by_cases hyL : y ∈ L
    · simp [hyL]
    · by_cases hyx : y = x
      · subst hyx; simp [hyL]
      · simp [hyL, hyx]

theorem corGame_inv (O : Offsets c w h) (hO : O.Correct) :
    ∀ (ops : List (Op c w h)) (D : DB c w) (st : State c w h), Inv O D st →
      corGame O D st ops = false := by
  intro ops
  induction ops with
  | nil => intro D st _; rfl
  | cons op ops ih =>
    intro D st hI
    cases op with
    | query x κ =>
      obtain ⟨hI', hans⟩ := queryStep_spec O hO D st hI x κ
      unfold corGame
      cases hq : queryStep O st D x κ with
      | mk a st' =>
        rw [hq] at hI' hans
        cases a with
        | none => exact ih D st' hI'
        | some a =>
          simp only
          rw [hans a rfl, ih D st' hI']
          simp
    | update x d =>
      unfold corGame
      exact ih _ _ (inv_update O hO D st hI x d)

theorem scheme_correct' {c w h : ℕ} (O : Offsets c w h) (hO : O.Correct) (nr : ℕ)
    (P : Fin h → Finset (Fin c)) (D : DB c w) (order : List (Idx c w)) (hnd : order.Nodup)
    (hall : ∀ x, x ∈ order) (ops : List (Op c w h)) :
    corGame O D (hintInit O nr P D order) ops = false := by
  classical
  apply corGame_inv O hO
  have h0 : Inv O (fun _ => 0) (⟨initSlots nr P, fun _ => none⟩ : State c w h) := by
    refine ⟨fun j => ?_, fun x a j hx => by simp at hx⟩
    simp only [initSlots]
    split_ifs <;> simp [SlotOK, parity]
  have := init_inv O hO D order _ _ h0 (fun _ => rfl) hnd (fun _ _ => rfl)
  unfold hintInit
  convert this.1 using 1
  funext y
  simp [hall y]

end Plinko

-- ===== Perm =====

namespace Plinko

open Finset

variable {n m : ℕ}

theorem loads_eq_card (f : Fin n → Fin m) (y : Fin m) :
    loads f y = Fintype.card {a // f a = y} := by
  rw [loads, Fintype.card_subtype]

theorem loads_comp_perm (g : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    loads (g ∘ σ) = loads g := by
  funext y
  rw [loads_eq_card, loads_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun a => by simp))

/-- number of permutations mapping `g` onto `f` -/
theorem card_perm_comp (g f : Fin n → Fin m) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = f)).card =
      if loads g = loads f then ∏ y, (loads f y).factorial else 0 := by
  classical
  split_ifs with hl
  · have e : ∀ c, {a // g a = c} ≃ {b // f b = c} := fun c =>
      Fintype.equivOfCardEq (by rw [← loads_eq_card, ← loads_eq_card, hl])
    set τ := Equiv.ofFiberEquiv e with hτ
    have hfτ : ∀ a, f (τ a) = g a := fun a => Equiv.ofFiberEquiv_map e a
    rw [← Fintype.card_subtype]
    have : Fintype.card {σ : Equiv.Perm (Fin n) // g ∘ σ = f} =
        Fintype.card {π : Equiv.Perm (Fin n) // f ∘ π = f} := by
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft τ) (fun σ => ?_))
      constructor
      · intro h; funext x; simp only [Function.comp, Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
        rw [hfτ]; exact congrFun h x
      · intro h; funext x
        have := congrFun h x
        simp only [Function.comp, Equiv.coe_mulLeft, Equiv.Perm.coe_mul] at this
        rw [hfτ] at this; exact this
    rw [this, DomMulAct.stabilizer_card]
    exact Finset.prod_congr rfl (fun y _ => by rw [loads_eq_card])
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    apply hl
    rw [← h, loads_comp_perm]

theorem card_orbit (f : Fin n → Fin m) :
    (univ.filter (fun f' : Fin n → Fin m => loads f' = loads f)).card *
      ∏ y, (loads f y).factorial = n.factorial := by
  classical
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ f' : Fin n → Fin m, (univ.filter (fun σ : Equiv.Perm (Fin n) => f ∘ σ = f')).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => f ∘ ⇑σ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1]
  simp_rw [card_perm_comp]
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (g := fun _ => ∏ y, (loads f y).factorial)
    (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const, smul_eq_mul]
  congr 2
  ext a
  simp [eq_comm]

theorem perm_compose_uniform' {K : Type*} [Fintype K] (S : K → Fin n → Fin m)
    (hS : ∀ l : Fin m → ℕ,
      prob (fun k : K => loads (S k) = l) = prob (fun f : Fin n → Fin m => loads f = l))
    (f : Fin n → Fin m) :
    prob (fun p : Equiv.Perm (Fin n) × K => (fun x => S p.2 (p.1 x)) = f) = 1 / (m : ℝ) ^ n := by
  classical
  have hS' := hS (loads f)
  unfold prob at hS' ⊢
  set A := (univ.filter (fun k : K => loads (S k) = loads f)).card with hA
  set N := (univ.filter (fun f' : Fin n → Fin m => loads f' = loads f)).card with hN
  set s := ∏ y, (loads f y).factorial with hs
  have hNs : N * s = n.factorial := card_orbit f
  have hcount : (univ.filter (fun p : Equiv.Perm (Fin n) × K =>
      (fun x => S p.2 (p.1 x)) = f)).card = A * s := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    have : ∀ k : K, (∑ σ : Equiv.Perm (Fin n), if (fun x => S k (σ x)) = f then 1 else 0) =
        if loads (S k) = loads f then s else 0 := by
      intro k
      rw [← Finset.card_filter]
      exact card_perm_comp (S k) f
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  convert_to ((A * s : ℕ) : ℝ) / ((n.factorial * Fintype.card K : ℕ) : ℝ) = 1 / (m : ℝ) ^ n
    using 2
  · congr 1; convert hcount
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  replace hS' : (A : ℝ) / (Fintype.card K : ℝ) = (N : ℝ) / ((m ^ n : ℕ) : ℝ) := by
    convert hS' using 3
    all_goals first
      | (rw [hA]; convert rfl)
      | (rw [hN]; convert rfl)
      | (rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨f, by simp⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hmn : ((m : ℝ) ^ n) ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (f ⟨0, hn⟩).isLt
      positivity
  have hNs' : (N : ℝ) * s = n.factorial := by exact_mod_cast hNs
  push_cast at hS' ⊢
  by_cases hK : (Fintype.card K : ℝ) = 0
  · exfalso
    rw [hK, div_zero, eq_comm, div_eq_zero_iff] at hS'
    rcases hS' with h | h
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    · exact hmn h
  · rw [div_eq_div_iff hK hmn] at hS'
    rw [div_eq_div_iff (mul_ne_zero hfac hK) hmn, ← hNs']
    linear_combination (s : ℝ) * hS'

end Plinko

-- ===== Indep =====

namespace Plinko

open Finset

theorem prob_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    prob P = (Nat.card {x // P x} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_and_indep {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (A : Set I) (P Q : (I → R) → Prop)
    (hP : ∀ F F' : I → R, (∀ i ∈ A, F i = F' i) → (P F ↔ P F'))
    (hQ : ∀ F F' : I → R, (∀ i ∉ A, F i = F' i) → (Q F ↔ Q F')) :
    prob (fun F => P F ∧ Q F) = prob P * prob Q := by
  classical
  obtain ⟨r0⟩ := ‹Nonempty R›
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ : I => R)
  let P' : ({i // i ∈ A} → R) → Prop := fun G => P (fun i => if h : i ∈ A then G ⟨i, h⟩ else r0)
  let Q' : ({i // i ∉ A} → R) → Prop := fun H => Q (fun i => if h : i ∈ A then r0 else H ⟨i, h⟩)
  have hP' : ∀ F, P F ↔ P' (e F).1 := fun F => hP _ _ (fun i hi => by simp [e, P', hi])
  have hQ' : ∀ F, Q F ↔ Q' (e F).2 := fun F => hQ _ _ (fun i hi => by simp [e, Q', hi])
  have cPQ : Nat.card {F // P F ∧ Q F} = Nat.card {G // P' G} * Nat.card {H // Q' H} := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact (Equiv.subtypeEquiv e (fun F => by rw [hP', hQ'])).trans
      (Equiv.subtypeProdEquivProd)
  have cP : Nat.card {F // P F} = Nat.card {G // P' G} * Nat.card ({i // i ∉ A} → R) := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact (Equiv.subtypeEquiv (p := fun F => P F) (q := fun x : ({i // i ∈ A} → R) × ({i // i ∉ A} → R) => P' x.1) e
      (fun F => hP' F)).trans
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  have cQ : Nat.card {F // Q F} = Nat.card ({i // i ∈ A} → R) * Nat.card {H // Q' H} := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact (Equiv.subtypeEquiv (p := fun F => Q F) (q := fun x : ({i // i ∈ A} → R) × ({i // i ∉ A} → R) => Q' x.2) e
      (fun F => hQ' F)).trans
      { toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
        invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  have cAll : Fintype.card (I → R) = Nat.card ({i // i ∈ A} → R) * Nat.card ({i // i ∉ A} → R) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_prod]
    exact Nat.card_congr e
  rw [prob_eq_card, prob_eq_card, prob_eq_card, cPQ, cP, cQ, cAll]
  have h1 : (Nat.card ({i // i ∈ A} → R) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := {i // i ∈ A} → R)).ne'
  have h2 : (Nat.card ({i // i ∉ A} → R) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := {i // i ∉ A} → R)).ne'
  push_cast
  field_simp

end Plinko

-- ===== Multi1 =====

namespace Plinko

open Finset

theorem descend_eq' (κ : Splits) (g : Node → ℕ → Bool) (v : Node) :
    descend κ g v = if v.low < v.high then
      (if g v (min (κ v) v.count) then descend κ g (v.left (min (κ v) v.count))
        else descend κ g (v.right (min (κ v) v.count))) else v := by
  rw [descend]

/-- `descend` only reads `κ` at internal nodes inside the bin range `[L, H]`. -/
theorem descend_local (κ κ' : Splits) (g : Node → ℕ → Bool) (L H : ℕ)
    (hag : ∀ w : Node, L ≤ w.low → w.low < w.high → w.high ≤ H → κ w = κ' w) :
    ∀ (k : ℕ) (v : Node), v.high - v.low = k → L ≤ v.low → v.high ≤ H →
      descend κ g v = descend κ' g v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hL hH
    rw [descend_eq' κ, descend_eq' κ']
    by_cases hlt : v.low < v.high
    · rw [if_pos hlt, if_pos hlt, hag v hL hlt hH]
      have hm1 : v.low ≤ v.mid := by unfold Node.mid; omega
      have hm2 : v.mid < v.high := by unfold Node.mid; omega
      have l1 : (v.left (min (κ' v) v.count)).low = v.low := rfl
      have l2 : (v.left (min (κ' v) v.count)).high = v.mid := rfl
      have r1 : (v.right (min (κ' v) v.count)).low = v.mid + 1 := rfl
      have r2 : (v.right (min (κ' v) v.count)).high = v.high := rfl
      split_ifs
      · exact ih _ (by omega) _ rfl (by omega) (by omega)
      · exact ih _ (by omega) _ rfl (by omega) (by omega)
    · rw [if_neg hlt, if_neg hlt]

/-- The leaf ball count reached by walking towards bin `y`. -/
def leafCnt (κ : Splits) (v : Node) (y : ℕ) : ℕ :=
  (descend κ (fun u _ => decide (y ≤ u.mid)) v).count

/-- The multinomial probability of the load vector `l` on the bins `S` for `c` balls. -/
noncomputable def mnp (c : ℕ) (S : Finset ℕ) (l : ℕ → ℕ) : ℝ :=
  if ∑ y ∈ S, l y = c then
    (c.factorial : ℝ) / (∏ y ∈ S, ((l y).factorial : ℝ)) / (S.card : ℝ) ^ c
  else 0

theorem prob_congr {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) (h : ∀ x, P x ↔ Q x) :
    prob P = prob Q := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) (h : ∀ x, P x) :
    prob P = 1 := by
  classical
  unfold prob
  rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem prob_false {Ω : Type*} [Fintype Ω] (P : Ω → Prop) (h : ∀ x, ¬ P x) :
    prob P = 0 := by
  classical
  unfold prob
  rw [Finset.filter_false_of_mem (fun x _ => h x)]
  simp

/-- probability of an event of a single coordinate -/
theorem prob_coord {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (i : I) (Q : R → Prop) :
    prob (fun F : I → R => Q (F i)) = prob Q := by
  classical
  unfold prob
  let e := Equiv.piSplitAt i (fun _ : I => R)
  have c1 : (univ.filter (fun F : I → R => Q (F i))).card =
      (univ.filter Q).card * Fintype.card ({j // j ≠ i} → R) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    exact Fintype.card_congr ((Equiv.subtypeEquiv (q := fun x : R × ({j // j ≠ i} → R) => Q x.1) e
      (fun F => by simp [e])).trans
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl })
  have c2 : Fintype.card (I → R) = Fintype.card R * Fintype.card ({j // j ≠ i} → R) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  rw [c1, c2]
  push_cast
  have h0 : (Fintype.card ({j // j ≠ i} → R) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ h0]

end Plinko

-- ===== Multi2 =====

namespace Plinko

open Finset

theorem mnp_split (c a b' : ℕ) (SL SR : Finset ℕ) (hd : Disjoint SL SR) (ha : SL.card = a)
    (hb : SR.card = b') (ha0 : 0 < a) (hb0 : 0 < b') (l : ℕ → ℕ) :
    ∑ s ∈ range (c + 1), ((c.choose s : ℝ) * ((a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ s *
        (1 - (a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ (c - s)) * mnp s SL l * mnp (c - s) SR l =
      mnp c (SL ∪ SR) l := by
  set sL := ∑ y ∈ SL, l y with hsL
  set sR := ∑ y ∈ SR, l y with hsR
  have hsum : ∑ y ∈ SL ∪ SR, l y = sL + sR := Finset.sum_union hd
  have hcard : (SL ∪ SR).card = a + b' := by rw [Finset.card_union_of_disjoint hd, ha, hb]
  have hprod : ∏ y ∈ SL ∪ SR, ((l y).factorial : ℝ) =
      (∏ y ∈ SL, ((l y).factorial : ℝ)) * ∏ y ∈ SR, ((l y).factorial : ℝ) := Finset.prod_union hd
  have hzero : ∀ s ∈ range (c + 1), s ≠ sL →
      ((c.choose s : ℝ) * ((a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ s *
        (1 - (a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ (c - s)) * mnp s SL l * mnp (c - s) SR l = 0 := by
    intro s _ hs
    unfold mnp
    rw [← hsL, if_neg (fun h => hs h.symm)]
    simp
  rw [Finset.sum_eq_single sL hzero]
  swap
  · intro hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  -- main case
  by_cases hc : sL ≤ c
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    unfold mnp
    rw [← hsL, ← hsR, hsum, if_neg (show ¬ sL + sR = c by omega)]
    simp
  unfold mnp
  rw [← hsL, ← hsR, hsum, if_pos rfl, hcard, hprod, ha, hb]
  by_cases h2 : sR = c - sL
  · rw [if_pos h2, if_pos (by omega)]
    have hfac : (c.choose sL : ℝ) * (sL.factorial : ℝ) * ((c - sL).factorial : ℝ) =
        (c.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hc
    have hq : 1 - (a : ℝ) / ((a + b' : ℕ) : ℝ) = (b' : ℝ) / ((a + b' : ℕ) : ℝ) := by
      push_cast
      have : (a : ℝ) + b' ≠ 0 := by positivity
      field_simp
      ring
    rw [hq]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hb' : (b' : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
    have hab : ((a + b' : ℕ) : ℝ) ≠ 0 := by positivity
    have hL : (∏ y ∈ SL, ((l y).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun y _ => by exact_mod_cast Nat.factorial_ne_zero _)
    have hR : (∏ y ∈ SR, ((l y).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun y _ => by exact_mod_cast Nat.factorial_ne_zero _)
    rw [← hfac]
    have hpow : ((a + b' : ℕ) : ℝ) ^ c = ((a + b' : ℕ) : ℝ) ^ sL * ((a + b' : ℕ) : ℝ) ^ (c - sL) := by
      rw [← pow_add, Nat.add_sub_cancel' hc]
    rw [hpow]
    field_simp
    rw [div_pow, div_pow]
    field_simp
  · rw [if_neg h2, if_neg (by omega)]
    simp

end Plinko

-- ===== Multi3 =====

namespace Plinko

open Finset

theorem binom_le {R : Type*} [Fintype R] {binom : ℕ → ℕ → ℕ → R → ℕ} {n m : ℕ}
    (hb : ExactBinomial R binom n m) {c a b : ℕ} (hc : c ≤ n) (ha : 0 < a) (hab : a < b)
    (hbm : b ≤ m) (r : R) : binom c a b r ≤ c := by
  classical
  by_contra h
  push Not at h
  have := hb c hc a b ha hab hbm (binom c a b r)
  rw [Nat.choose_eq_zero_of_lt h] at this
  simp only [Nat.cast_zero, zero_mul] at this
  unfold prob at this
  have hpos : 0 < (univ.filter (fun r' : R => binom c a b r' = binom c a b r)).card :=
    Finset.card_pos.2 ⟨r, by simp⟩
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1
  · have h1' : (univ.filter (fun r' : R => binom c a b r' = binom c a b r)).card = 0 := by
      have := h1; norm_cast at this; convert this
    omega
  · linarith

theorem prob_partition {Ω : Type*} [Fintype Ω] (g : Ω → ℕ) (c : ℕ) (hg : ∀ x, g x ≤ c)
    (P : Ω → Prop) :
    prob P = ∑ s ∈ range (c + 1), prob (fun x => g x = s ∧ P x) := by
  classical
  unfold prob
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := range (c + 1))
    (fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hg x)))]
  push_cast
  refine Finset.sum_congr rfl (fun s _ => ?_)
  congr 1
  rw [Finset.filter_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

variable {n m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Nonempty R] (binom : ℕ → ℕ → ℕ → R → ℕ)

theorem idx_low (v : Node) (h : v.low < m) : ((v.idx : NodeIdx n m).2.2.1 : ℕ) = v.low := by
  simp only [Node.idx]; omega

theorem idx_high (v : Node) (h : v.high < m) : ((v.idx : NodeIdx n m).2.2.2 : ℕ) = v.high := by
  simp only [Node.idx]; omega

theorem leafCnt_local (F F' : NodeIdx n m → R) (L H : ℕ) (hH : H < m)
    (hFF : ∀ i : NodeIdx n m, L ≤ (i.2.2.1 : ℕ) → (i.2.2.1 : ℕ) < i.2.2.2 → (i.2.2.2 : ℕ) ≤ H →
      F i = F' i)
    (u : Node) (hL : L ≤ u.low) (hu : u.high ≤ H) (y : ℕ) :
    leafCnt (idealSplits binom F) u y = leafCnt (idealSplits binom F') u y := by
  unfold leafCnt
  rw [descend_local (idealSplits binom F) (idealSplits binom F') _ L H
    (fun w h1 h2 h3 => by
      unfold idealSplits
      rw [hFF w.idx (by rw [idx_low w (by omega)]; exact h1)
        (by rw [idx_low w (by omega), idx_high w (by omega)]; exact h2)
        (by rw [idx_high w (by omega)]; exact h3)])
    _ u rfl hL hu]

theorem leafCnt_eq (κ : Splits) (v : Node) (y : ℕ) (hlt : v.low < v.high) :
    leafCnt κ v y = if y ≤ v.mid then leafCnt κ (v.left (min (κ v) v.count)) y
      else leafCnt κ (v.right (min (κ v) v.count)) y := by
  unfold leafCnt
  rw [descend_eq' κ _ v, if_pos hlt]
  by_cases hy : y ≤ v.mid
  · simp [hy]
  · simp [hy]

include binom in
theorem leaf_mn (hb : ExactBinomial R binom n m) :
    ∀ (k : ℕ) (v : Node), v.high - v.low = k → v.low ≤ v.high → v.high < m →
      v.start + v.count ≤ n → ∀ l : ℕ → ℕ,
      prob (fun F : NodeIdx n m → R =>
        ∀ y ∈ Icc v.low v.high, leafCnt (idealSplits binom F) v y = l y) =
        mnp v.count (Icc v.low v.high) l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hle hm hn l
    by_cases hlt : v.low < v.high
    swap
    · -- leaf
      have heq : v.low = v.high := by omega
      have hleaf : ∀ F : NodeIdx n m → R, ∀ y, leafCnt (idealSplits binom F) v y = v.count := by
        intro F y; unfold leafCnt; rw [descend_eq', if_neg hlt]
      rw [← heq, Finset.Icc_self]
      unfold mnp
      simp only [Finset.sum_singleton, Finset.prod_singleton, Finset.card_singleton,
        Nat.cast_one, one_pow, div_one]
      by_cases hl : l v.low = v.count
      · rw [if_pos hl, prob_true _ (fun F y hy => by
          rw [Finset.mem_singleton] at hy; rw [hy, hleaf, hl])]
        rw [hl]
        have : (v.count.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp
      · rw [if_neg hl, prob_false _ (fun F hF => hl (by rw [← hF v.low (Finset.mem_singleton_self _), hleaf]))]
    -- internal node
    have hm1 : v.low ≤ v.mid := by unfold Node.mid; omega
    have hm2 : v.mid < v.high := by unfold Node.mid; omega
    set c := v.count with hc
    set a := v.mid - v.low + 1 with ha
    set b' := v.high - v.mid with hb'
    have hab : v.high - v.low + 1 = a + b' := by omega
    let sF : (NodeIdx n m → R) → ℕ := fun F => binom c a (a + b') (F v.idx)
    have hsplit : ∀ F, min (idealSplits binom F v) v.count = sF F := by
      intro F
      unfold idealSplits
      rw [hab]
      exact min_eq_left (binom_le hb (by omega) (by omega) (by omega) (by omega) _)
    have hsle : ∀ F, sF F ≤ c := fun F =>
      binom_le hb (by omega) (by omega) (by omega) (by omega) _
    let E1 : ℕ → (NodeIdx n m → R) → Prop := fun s F =>
      ∀ y ∈ Icc v.low v.mid, leafCnt (idealSplits binom F) (v.left s) y = l y
    let E2 : ℕ → (NodeIdx n m → R) → Prop := fun s F =>
      ∀ y ∈ Icc (v.mid + 1) v.high, leafCnt (idealSplits binom F) (v.right s) y = l y
    have hEv : ∀ F, (∀ y ∈ Icc v.low v.high, leafCnt (idealSplits binom F) v y = l y) ↔
        E1 (sF F) F ∧ E2 (sF F) F := by
      intro F
      simp only [E1, E2, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have := h y ⟨hy.1, by omega⟩
          rw [leafCnt_eq _ _ _ hlt, if_pos hy.2, hsplit] at this; exact this
        · have := h y ⟨by omega, hy.2⟩
          rw [leafCnt_eq _ _ _ hlt, if_neg (by omega), hsplit] at this; exact this
      · rintro ⟨h1, h2⟩ y hy
        rw [leafCnt_eq _ _ _ hlt, hsplit]
        by_cases hyc : y ≤ v.mid
        · rw [if_pos hyc]; exact h1 y ⟨hy.1, hyc⟩
        · rw [if_neg hyc]; exact h2 y ⟨by omega, hy.2⟩
    -- dependence sets
    let AL : Set (NodeIdx n m) := {i | v.low ≤ (i.2.2.1 : ℕ) ∧ (i.2.2.1 : ℕ) < i.2.2.2 ∧
      (i.2.2.2 : ℕ) ≤ v.mid}
    let AR : Set (NodeIdx n m) := {i | v.mid + 1 ≤ (i.2.2.1 : ℕ) ∧ (i.2.2.1 : ℕ) < i.2.2.2 ∧
      (i.2.2.2 : ℕ) ≤ v.high}
    have hvL : (v.idx : NodeIdx n m) ∉ AL := by
      intro h; have := h.2.2; rw [idx_high v hm] at this; omega
    have hvR : (v.idx : NodeIdx n m) ∉ AR := by
      intro h; have := h.1; rw [idx_low v (by omega)] at this; omega
    have hE1 : ∀ s F F', (∀ i ∈ AL, F i = F' i) → (E1 s F ↔ E1 s F') := by
      intro s F F' hFF
      simp only [E1]
      have := fun y => leafCnt_local binom F F' v.low v.mid (by omega)
        (fun i h1 h2 h3 => hFF i ⟨h1, h2, h3⟩) (v.left s) le_rfl le_rfl y
      simp only [this]
    have hE2 : ∀ s F F', (∀ i ∈ AR, F i = F' i) → (E2 s F ↔ E2 s F') := by
      intro s F F' hFF
      simp only [E2]
      have := fun y => leafCnt_local binom F F' (v.mid + 1) v.high hm
        (fun i h1 h2 h3 => hFF i ⟨h1, h2, h3⟩) (v.right s) le_rfl le_rfl y
      simp only [this]
    rw [prob_congr _ _ hEv, prob_partition sF c hsle]
    have hterm : ∀ s ∈ range (c + 1),
        prob (fun F => sF F = s ∧ (E1 (sF F) F ∧ E2 (sF F) F)) =
          ((c.choose s : ℝ) * ((a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ s *
            (1 - (a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ (c - s)) *
          mnp s (Icc v.low v.mid) l * mnp (c - s) (Icc (v.mid + 1) v.high) l := by
      intro s hs
      have hs' : s ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      rw [prob_congr _ (fun F => E1 s F ∧ (sF F = s ∧ E2 s F))
        (fun F => by constructor <;> rintro ⟨h1, h2, h3⟩ <;> [exact ⟨h1 ▸ h2, h1, h1 ▸ h3⟩;
          exact ⟨h2, h2 ▸ h1, h2 ▸ h3⟩])]
      rw [prob_and_indep AL _ _ (hE1 s)
        (fun F F' hFF => by
          have hv : F v.idx = F' v.idx := hFF _ hvL
          have hR : ∀ i ∈ AR, F i = F' i := fun i hi => hFF i (fun h => by
            have := h.2.2; have := hi.1; have := hi.2.1; omega)
          simp only [sF, hv, hE2 s F F' hR])]
      rw [prob_and_indep ({v.idx} : Set (NodeIdx n m)) (fun F => sF F = s) (E2 s)
        (fun F F' hFF => by simp only [sF, hFF v.idx rfl])
        (fun F F' hFF => hE2 s F F' (fun i hi => hFF i (fun h => hvR (by
          rw [Set.mem_singleton_iff] at h; rw [← h]; exact hi))))]
      have hbin : prob (fun F : NodeIdx n m → R => sF F = s) =
          (c.choose s : ℝ) * ((a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ s *
            (1 - (a : ℝ) / ((a + b' : ℕ) : ℝ)) ^ (c - s) := by
        rw [prob_coord v.idx (fun r => binom c a (a + b') r = s)]
        exact hb c (by omega) a (a + b') (by omega) (by omega) (by omega) s
      have h1 := ih _ (by simp only [Node.left]; omega) (v.left s) rfl
        (by simp only [Node.left]; omega) (by simp only [Node.left]; omega)
        (by simp only [Node.left]; omega) l
      have h2 := ih _ (by simp only [Node.right]; omega) (v.right s) rfl
        (by simp only [Node.right]; omega) (by simp only [Node.right]; omega)
        (by simp only [Node.right]; omega) l
      simp only [Node.left, Node.right] at h1 h2
      rw [hbin]
      simp only [E1, E2, Node.left, Node.right]
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [mnp_split c a b' (Icc v.low v.mid) (Icc (v.mid + 1) v.high)
      (Finset.disjoint_left.2 (fun x h1 h2 => by
        rw [Finset.mem_Icc] at h1 h2; omega))
      (by simp; omega) (by simp; omega) (by omega) (by omega) l]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega

end Plinko

-- ===== Final =====

namespace Plinko

open Finset

theorem card_interval {n : ℕ} (st cnt : ℕ) (h : st + cnt ≤ n) :
    (univ.filter (fun x : Fin n => st ≤ x.val ∧ x.val < st + cnt)).card = cnt := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (univ.filter (fun x : Fin n => st ≤ x.val ∧ x.val < st + cnt)).map Fin.valEmbedding =
      Finset.Ico st (st + cnt) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [this, Nat.card_Ico]
  omega

theorem sampleInv_card {n m : ℕ} [NeZero m] (κ : Splits) (y : Fin m) :
    (sampleInv κ y : Finset (Fin n)).card = leafCnt κ (root n m) y.val := by
  unfold sampleInv leafCnt
  have b := descend_bounds κ (fun u _ => decide (y.val ≤ u.mid)) _ (root n m) rfl
    (by simp [root])
  have r1 : (root n m).start = 0 := rfl
  have r2 : (root n m).count = n := rfl
  exact card_interval _ _ (by omega)

theorem sum_loads {n m : ℕ} (f : Fin n → Fin m) : ∑ y, loads f y = n := by
  classical
  unfold loads
  have := Finset.card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset (Fin n)))
    (t := univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  convert this.symm

theorem sampler_multinomial' {n m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) (hb : ExactBinomial R binom n m) (l : Fin m → ℕ) :
    prob (fun F : NodeIdx n m → R =>
        (fun y : Fin m => (sampleInv (idealSplits binom F) y : Finset (Fin n)).card) = l) =
      prob (fun f : Fin n → Fin m => loads f = l) := by
  classical
  have hm := Nat.pos_of_neZero m
  set L : ℕ → ℕ := fun y => if h : y < m then l ⟨y, h⟩ else 0 with hL
  have hIcc : Icc 0 (m - 1) = range m := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hev : ∀ F : NodeIdx n m → R,
      (fun y : Fin m => (sampleInv (idealSplits binom F) y : Finset (Fin n)).card) = l ↔
      ∀ y ∈ Icc (root n m).low (root n m).high, leafCnt (idealSplits binom F) (root n m) y = L y := by
    intro F
    have r1 : (root n m).low = 0 := rfl
    have r2 : (root n m).high = m - 1 := rfl
    rw [r1, r2, hIcc]
    constructor
    · intro h y hy
      rw [Finset.mem_range] at hy
      have := congrFun h ⟨y, hy⟩
      rw [sampleInv_card] at this
      simp only [hL, dif_pos hy]
      exact this
    · intro h
      funext y
      rw [sampleInv_card, h y.val (Finset.mem_range.2 y.isLt)]
      simp [hL]
  rw [prob_congr _ _ hev]
  have hmn := leaf_mn binom hb _ (root n m) rfl (by simp [root]) (by simp [root]; omega)
    (by simp [root]) L
  rw [hmn]
  have r1 : (root n m).low = 0 := rfl
  have r2 : (root n m).high = m - 1 := rfl
  have r3 : (root n m).count = n := rfl
  rw [r1, r2, r3, hIcc]
  have hsumL : ∑ y ∈ range m, L y = ∑ y, l y := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [hL]
  have hprodL : ∏ y ∈ range m, ((L y).factorial : ℝ) = ∏ y, ((l y).factorial : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range (fun y => ((L y).factorial : ℝ))]
    simp [hL]
  unfold mnp
  rw [hsumL, hprodL, Finset.card_range]
  by_cases hs : ∑ y, l y = n
  · rw [if_pos hs]
    -- existence of a function with loads l, via the sampler
    have hpos : 0 < mnp n (range m) L := by
      unfold mnp
      rw [hsumL, if_pos hs, hprodL, Finset.card_range]
      have : (0 : ℝ) < ∏ y, ((l y).factorial : ℝ) :=
        Finset.prod_pos (fun y _ => by exact_mod_cast Nat.factorial_pos _)
      positivity
    have hex : ∃ F : NodeIdx n m → R,
        ∀ y ∈ Icc (root n m).low (root n m).high,
          leafCnt (idealSplits binom F) (root n m) y = L y := by
      by_contra hne
      push Not at hne
      have := prob_false (fun F : NodeIdx n m → R => ∀ y ∈ Icc (root n m).low (root n m).high,
          leafCnt (idealSplits binom F) (root n m) y = L y) (fun F hF => by
        obtain ⟨y, hy, hne'⟩ := hne F
        exact hne' (hF y hy))
      rw [hmn, r1, r2, r3, hIcc] at this
      linarith
    obtain ⟨F, hF⟩ := hex
    set f0 : Fin n → Fin m := sample (idealSplits binom F) with hf0
    have hf0l : loads f0 = l := by
      funext y
      unfold loads
      rw [← sampler_inverse', sampleInv_card]
      rw [r1, r2, hIcc] at hF
      rw [hF y.val (Finset.mem_range.2 y.isLt)]
      simp [hL]
    have horb := card_orbit f0
    rw [hf0l] at horb
    unfold prob
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hP : (∏ y, ((l y).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun y _ => by exact_mod_cast Nat.factorial_ne_zero _)
    have hN : ((univ.filter (fun f : Fin n → Fin m => loads f = l)).card : ℝ) *
        ∏ y, ((l y).factorial : ℝ) = n.factorial := by
      have := horb
      rw [← Nat.cast_prod] 
      exact_mod_cast (by convert this using 3)
    push_cast
    rw [← hN]
    field_simp
    convert rfl
  · rw [if_neg hs]
    symm
    apply prob_false
    intro f hf
    apply hs
    rw [← hf, sum_loads]

theorem iprf_uniform' {n m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) (hb : ExactBinomial R binom n m) (f : Fin n → Fin m) :
    prob (fun p : Equiv.Perm (Fin n) × (NodeIdx n m → R) =>
        iF p.1 (idealSplits binom p.2) = f) = 1 / (m : ℝ) ^ n := by
  have := perm_compose_uniform' (fun F : NodeIdx n m → R => (sample (idealSplits binom F) : Fin n → Fin m))
    (fun l => by
      rw [← sampler_multinomial' binom hb l]
      apply prob_congr
      intro F
      have : loads (sample (idealSplits binom F) : Fin n → Fin m) =
          fun y => (sampleInv (idealSplits binom F) y : Finset (Fin n)).card := by
        funext y; unfold loads; rw [sampler_inverse']
      rw [this]) f
  rw [← this]
  rfl

theorem iFinv_correct {h w : ℕ} [NeZero w] (σ : Equiv.Perm (Fin h)) (κ : Splits) (y : Fin w) :
    iFinv σ κ y = Finset.univ.filter (fun x => iF σ κ x = y) := by
  ext x
  rw [Finset.mem_filter]
  unfold iFinv
  rw [Finset.mem_map_equiv, Equiv.symm_symm, sampler_inverse', Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

theorem main' {c w h : ℕ} [NeZero w] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) :
    (∀ (σ : Equiv.Perm (Fin h)) (κ : Splits) (y : Fin w),
        iFinv σ κ y = Finset.univ.filter (fun x => iF σ κ x = y)) ∧
    (ExactBinomial R binom h w → ∀ f : Fin h → Fin w,
        prob (fun p : Equiv.Perm (Fin h) × (NodeIdx h w → R) =>
          iF p.1 (idealSplits binom p.2) = f) = 1 / (w : ℝ) ^ h) ∧
    (∀ (K : Fin c → Equiv.Perm (Fin h) × Splits) (nr : ℕ) (P : Fin h → Finset (Fin c))
        (D : DB c w) (order : List (Idx c w)), order.Nodup → (∀ x, x ∈ order) →
        ∀ ops : List (Op c w h), corGame (iprfOffsets K) D (hintInit (iprfOffsets K) nr P D order) ops = false) := by
  refine ⟨fun σ κ y => iFinv_correct σ κ y, fun hb f => iprf_uniform' binom hb f, ?_⟩
  intro K nr P D order hnd hall ops
  exact scheme_correct' _ (fun α β => iFinv_correct (K α).1 (K α).2 β) nr P D order hnd hall ops

end Plinko


open Plinko

theorem solution {c w h : ℕ} [NeZero w] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) :
    (∀ (σ : Equiv.Perm (Fin h)) (κ : Splits) (y : Fin w),
        iFinv σ κ y = Finset.univ.filter (fun x => iF σ κ x = y)) ∧
    (ExactBinomial R binom h w → ∀ f : Fin h → Fin w,
        prob (fun p : Equiv.Perm (Fin h) × (NodeIdx h w → R) =>
          iF p.1 (idealSplits binom p.2) = f) = 1 / (w : ℝ) ^ h) ∧
    (∀ (K : Fin c → Equiv.Perm (Fin h) × Splits) (nr : ℕ) (P : Fin h → Finset (Fin c))
        (D : DB c w) (order : List (Idx c w)), order.Nodup → (∀ x, x ∈ order) →
        ∀ ops : List (Op c w h), corGame (iprfOffsets K) D (hintInit (iprfOffsets K) nr P D order) ops = false) :=
  Plinko.main' binom 
