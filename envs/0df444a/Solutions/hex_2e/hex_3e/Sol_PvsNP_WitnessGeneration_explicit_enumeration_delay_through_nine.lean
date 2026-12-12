-- Prove2me | solution 1 for PvsNP.WitnessGeneration.explicit_enumeration_delay_through_nine
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T06:45:34.137548+00:00
-- url     : https://prove2.me/submissions/eab300cc-ba80-465b-b695-f4278bc4ef77

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

/-!
# A finite delay in the two-index enumeration

The decoder accepts every bit string. The raw input length estimates below
do not assume that the input is the canonical description of its decoding.
The enumeration has 2^148 pairs, so we count its image by a structural
analysis of the transition tables, without evaluating that finite set.
-/

namespace PvsNP.Many
abbrev Str := List Bool
def snapshot (w : Str) (T : ℕ) (p : ℕ × ℕ) :=
  simulate (decodeDesc p.1.bits.dropLast)
    ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T

def sample (w : Str) (T : ℕ) : Finset Str :=
  (((Finset.range T ×ˢ Finset.range T).filter
    (fun p => (snapshot w T p).2 = true)).image
      (fun p => (snapshot w T p).1.map (fun a => decide (a = 1))))

def candidates (B : ℕ) : Finset Str :=
  (Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)

def solutions (x : Str) (B : ℕ) : Finset Str :=
  (candidates B).filter (fun y => y.length ≤ B ∧
    simulate (decodeDesc (unframe x)) ((frame x ++ y).map Bool.toNat) B = ([1],true))

theorem index (a : Str) :
    ∃ j : ℕ, j.bits.dropLast = a ∧ j < 2^(a.length+1) := by
  let j := ofBits (a ++ [true])
  have bits : j.bits = a ++ [true] := by unfold j; rw [bits_ofBits,List.rdropWhile_append]; rfl
  exact ⟨j,by simp [bits], Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,bits]; simp)⟩


theorem solutions_iff (x y : Str) (B : ℕ) :
    y ∈ solutions x B ↔ y.length ≤ B ∧ simulate (decodeDesc (unframe x))
      ((frame x ++ y).map Bool.toNat) B = ([1],true) := by
  rw [solutions,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨j,eq,lt⟩ := index y
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
    (lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h.1))),eq⟩

theorem halted_output {d : Desc} {w : List ℕ} {t T : ℕ} {o : List ℕ}
    (le : t ≤ T) (out : simulate d w t = (o,true)) :
    simulate d w T = (o,true) := by
  let c := (stepOut d w)^[t] (init d, [])
  have stopped : c.1.state = none := Option.isNone_iff_eq_none.mp (congrArg Prod.snd out)
  have fixed : stepOut d w c = c := by simp [stepOut,Universal.step,stopped]
  have eq : (stepOut d w)^[T] (init d, []) = c := by
    rw [← Nat.sub_add_cancel le, Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  unfold simulate
  rw [eq]
  exact out

end PvsNP.Many

/- GapRawKeys -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def stream (d : Desc) (x : List ℕ) (c : SCfg) : ℕ → List ℕ
  | 0 => []
  | t+1 => (Universal.step d x c).2.toList ++ stream d x (Universal.step d x c).1 t

theorem stream_eq (d : Desc) (x : List ℕ) (c : SCfg) (out : List ℕ) (t : ℕ) :
    ((stepOut d x)^[t] (c,out)).2 = out ++ stream d x c t := by
  induction t generalizing c out with
  | zero => simp [stream]
  | succ t ih =>
    rw [Function.iterate_succ_apply,stepOut,ih,List.append_assoc,stream]

theorem stopped (d : Desc) (x : List ℕ) (c : SCfg) (h : c.state = none) (t : ℕ) :
    stream d x c t = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stream,Universal.step,h,ih]

theorem occurs (d : Desc) (x : List ℕ) (c : SCfg) (t b : ℕ)
    (mem : b ∈ stream d x c t) : ∃ r ∈ d.table, r.2.output = some b := by
  induction t generalizing c with
  | zero => simp [stream] at mem
  | succ t ih =>
    rw [stream,List.mem_append] at mem
    rcases mem with now | later
    · simp only [Option.mem_toList] at now
      unfold Universal.step at now
      split at now
      · contradiction
      split at now
      · contradiction
      rename_i r hr
      exact ⟨r,List.mem_of_find?_eq_some hr,now⟩
    · exact ih _ later

theorem first_row (d : Desc) (x : List ℕ) (c : SCfg) (t b : ℕ) (tail : List ℕ)
    (emit : ∀ r ∈ d.table, r.2.output ≠ none) (run : stream d x c t = b :: tail) :
    ∃ (q : ℕ) (r : Key × Act), r ∈ d.table ∧ r.1 = c.key x q ∧
      d.table.find? (·.1 = c.key x q) = some r ∧ c.state = some q ∧ r.2.output = some b ∧ stream d x (r.2.apply x c) (t-1) = tail := by
  cases t with
  | zero => simp [stream] at run
  | succ t =>
    rw [stream] at run
    rcases h : c.state with _ | q
    · simp [Universal.step,h,stopped _ _ _ h] at run
    rcases f : d.table.find? (·.1 = c.key x q) with _ | r
    · have z : stream d x { c with state := none } t = [] := stopped _ _ _ rfl _
      simp [Universal.step,h,f,z] at run
    have mem := List.mem_of_find?_eq_some f
    have key := List.find?_some f
    simp only [decide_eq_true_eq] at key
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (emit r mem)
    simp [Universal.step,h,f,hv] at run
    exact ⟨q,r,mem,key,f,rfl,hv.trans (congrArg some run.1),run.2⟩

end PvsNP.RawCost

namespace PvsNP.RawCost

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal


abbrev Row := Key × Act
def width (o : Option ℕ) := (eSym o).length
def payload (r : Row) := 4*width r.2.output
theorem remove (f : Row → ℕ) {l : List Row} {r : Row} (h : r ∈ l) :
    ∃ m : List Row, (l.map f).sum = f r + (m.map f).sum ∧ l.length = m.length + 1 ∧
      ∀ s ∈ l, s ≠ r → s ∈ m := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  refine ⟨u ++ v, ?_,?_,fun s hs ne => ?_⟩
  · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  · simp only [List.length_append,List.length_cons]
    omega
  · simp only [List.mem_append,List.mem_cons] at *
    tauto

theorem pair_le (f : Row → ℕ) {l : List Row} {r s : Row}
    (hr : r ∈ l) (hs : s ∈ l) (ne : s ≠ r) :
    2 ≤ l.length ∧ f r + f s ≤ (l.map f).sum := by
  obtain ⟨m,eq,len,rest⟩ := remove f hr
  obtain ⟨u,eq',len',_⟩ := remove f (rest s hs ne)
  omega

theorem emitted {d : Desc} {x : List ℕ} {t n : ℕ} (h : n ∈ (simulate d x t).1) :
    ∃ r ∈ d.table, r.2.output = some n := by
  change n ∈ ((stepOut d x)^[t] (init d, [])).2 at h
  induction t with
  | zero => simp at h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [stepOut,List.mem_append,Option.mem_toList] at h
    rcases h with old | new
    · exact ih old
    unfold Universal.step at new
    split at new
    · contradiction
    split at new
    · contradiction
    rename_i r hr
    exact ⟨r,List.mem_of_find?_eq_some hr,new⟩

theorem tapes_eq (ts : List Tape) (as : List TapeAct) :
    (applyTapes ts as).length = ts.length := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts ih => cases as <;> simp [applyTapes,ih]

theorem no_more {d : Desc} {x : List ℕ} {c : SCfg} (z : c.state = none)
    (o : List ℕ) (t : ℕ) : ((stepOut d x)^[t] (c,o)).2 = o := by
  have same : stepOut d x (c,o) = (c,o) := by simp [stepOut,Universal.step,z]
  rw [Function.iterate_fixed same]

theorem key_ne_state {u v : Key} (ne : u ≠ v)
    (wi : u.work.length = 0) (wj : v.work.length = 0) (eq : u.input = v.input) :
    u.state ≠ v.state := by
  intro h
  apply ne
  have uw := List.length_eq_zero_iff.mp wi
  have vw := List.length_eq_zero_iff.mp wj
  cases u
  cases v
  simp_all

/-- Distinguish the original run from a run retaining only two transitions. -/
def Diff (d : Desc) (x : List ℕ) (r s : Row) (t : ℕ) (c : SCfg) (o : List ℕ) :=
  ((stepOut d x)^[t] (c,o)).2 ≠ ((stepOut {d with table := [r,s]} x)^[t] (c,o)).2

theorem must_go {d : Desc} {x : List ℕ} {r s : Row} {t : ℕ} {c : SCfg} {o : List ℕ}
    (hr : r ∈ d.table) (hs : s ∈ d.table) (diff : Diff d x r s t c o) :
    ∃ q a, c.state = some q ∧ d.table.find? (·.1 = c.key x q) = some a := by
  cases t with
  | zero => exact absurd rfl diff
  | succ t =>
    unfold Diff at diff
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at diff
    rcases hc : c.state with _ | q
    · simp [stepOut,Universal.step,hc,no_more hc] at diff
    rcases h : d.table.find? (·.1 = c.key x q) with _ | a
    · have h' : [r,s].find? (·.1 = c.key x q) = none := by
        apply List.find?_eq_none.mpr
        intro i hi
        apply List.find?_eq_none.mp h
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hr
        · rw [List.mem_singleton.mp hi]
          exact hs
      have stop (D : Desc) (f : D.table.find? (·.1 = c.key x q) = none) :
          stepOut D x (c,o) = ({ c with state := none },o) := by
        simp [stepOut,Universal.step,hc,f]
      rw [stop _ h,stop _ h',no_more rfl,no_more rfl] at diff
      contradiction
    exact ⟨q,a,rfl,h⟩

theorem follow {d : Desc} {x : List ℕ} {r s a : Row} {q t : ℕ} {c : SCfg}
    {o : List ℕ} (diff : Diff d x r s t c o) (state : c.state = some q)
    (found : d.table.find? (·.1 = c.key x q) = some a)
    (kept : [r,s].find? (·.1 = c.key x q) = some a) :
    Diff d x r s (t-1) (a.2.apply x c) (o ++ a.2.output.toList) := by
  cases t with
  | zero => exact absurd rfl diff
  | succ t =>
    unfold Diff at diff
    have go (D : Desc) (f : D.table.find? (·.1 = c.key x q) = some a) :
        stepOut D x (c,o) = (a.2.apply x c,o ++ a.2.output.toList) := by
      simp [stepOut,Universal.step,state,f]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,go _ found,go _ kept] at diff
    exact diff

theorem no_loop {d : Desc} {x : List ℕ} {r s : Row} {q t : ℕ} {c : SCfg}
    {o : List ℕ} (diff : Diff d x r s t c o) (state : c.state = some q)
    (found : d.table.find? (·.1 = c.key x q) = some s)
    (kept : [r,s].find? (·.1 = c.key x q) = some s)
    (work : c.workTapes.length = 0) (stay : s.2.inputTape = .zero)
    (same : s.2.state = some q) : False := by
  have fixed : s.2.apply x c = c := by
    cases c
    dsimp only at work
    simp only [Act.apply,stay,moveInput,same,← state,List.length_eq_zero_iff.mp work,applyTapes]
  induction t generalizing o with
  | zero => exact absurd rfl diff
  | succ t ih =>
    have next := follow diff state found kept
    rw [fixed] at next
    exact ih next

theorem third_key {d : Desc} {x : List ℕ} {r s : Row} {t : ℕ} {c : SCfg} {o : List ℕ}
    (hr : d.table.find? (·.1 = r.1) = some r)
    (hs : d.table.find? (·.1 = s.1) = some s) (ne : s.1 ≠ r.1)
    (diff : Diff d x r s t c o) (work : c.workTapes.length = d.tapes)
    (prev : c.state = r.2.state ∨ c.state = s.2.state) :
    ∃ u : Row, d.table.find? (·.1 = u.1) = some u ∧ u.1 ≠ r.1 ∧ u.1 ≠ s.1 ∧ u.1.work.length = d.tapes ∧
      (u.2.state ≠ none ∨ u.2.output ≠ none) ∧
      (r.2.state = some u.1.state ∨ s.2.state = some u.1.state) := by
  induction t generalizing c o with
  | zero => exact absurd rfl diff
  | succ t ih =>
    obtain ⟨q,a,hq,ha⟩ := must_go (List.mem_of_find?_eq_some hr)
      (List.mem_of_find?_eq_some hs) diff
    have key : a.1 = c.key x q := by simpa using List.find?_some ha
    by_cases f : a.1 = r.1
    · have same : a = r := Option.some.inj (ha.symm.trans (by rw [← key,f,hr]))
      subst a
      have kept : [r,s].find? (·.1 = c.key x q) = some r :=
        List.find?_cons_of_pos (by simp [key])
      exact ih (follow diff hq ha kept) (by simp [Act.apply,tapes_eq,work]) (.inl rfl)
    by_cases g : a.1 = s.1
    · have same : a = s := Option.some.inj (ha.symm.trans (by rw [← key,g,hs]))
      subst a
      have kept : [r,s].find? (·.1 = c.key x q) = some s := by
        rw [← key,List.find?_cons_of_neg (by simp [Ne.symm ne])]
        exact List.find?_cons_of_pos (by simp)
      exact ih (follow diff hq ha kept) (by simp [Act.apply,tapes_eq,work]) (.inr rfl)
    refine ⟨a,by rw [key,ha],f,g,by simp [key,SCfg.key,work],?_,?_⟩
    · by_contra! dead
      have miss : [r,s].find? (·.1 = c.key x q) = none := by
        rw [← key]
        simp [Ne.symm f,Ne.symm g]
      have one : stepOut d x (c,o) = (a.2.apply x c,o) := by
        simp [stepOut,Universal.step,hq,ha,dead.2]
      have two : stepOut { d with table := [r,s] } x (c,o) = ({ c with state := none },o) := by
        simp [stepOut,Universal.step,hq,miss]
      apply diff
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,one,two,
        no_more (show (a.2.apply x c).state = none from dead.1),no_more rfl]
    rw [key]
    exact prev.imp (fun h => h.symm.trans hq) (fun h => h.symm.trans hq)

structure Visits (d : Desc) (x : List ℕ) (r s u : Row) : Prop where
  fr : d.table.find? (·.1 = r.1) = some r
  fs : d.table.find? (·.1 = s.1) = some s
  fu : d.table.find? (·.1 = u.1) = some u
  sr : s.1 ≠ r.1
  ur : u.1 ≠ r.1
  us : u.1 ≠ s.1
  initial : r.1 = (init d).key x d.q₀
  sw : s.1.work.length = d.tapes
  uw : u.1.work.length = d.tapes
  rs : r.2.state = some s.1.state
  cont : ∃ a ∈ d.table, s.2.state = some a.1.state
  useful : u.2.state ≠ none ∨ u.2.output ≠ none
  arrival : r.2.state = some u.1.state ∨ s.2.state = some u.1.state
  move : r.2.inputTape = .zero → s.1.input = x.head?
  leave : d.tapes = 0 → s.2.inputTape = .zero → s.2.state ≠ some s.1.state

theorem second_key {d : Desc} {x : List ℕ} {r : Row} {t : ℕ} {c : SCfg} {o : List ℕ}
    (fr : d.table.find? (·.1 = r.1) = some r)
    (initial : r.1 = (init d).key x d.q₀)
    (diff : ∀ s ∈ d.table, Diff d x r s t c o) (work : c.workTapes.length = d.tapes)
    (prev : c.state = r.2.state)
    (move : r.2.inputTape = .zero → inputSymbol x c.inputPos = x.head?) :
    ∃ s u, Visits d x r s u := by
  have hr := List.mem_of_find?_eq_some fr
  induction t generalizing c o with
  | zero => exact absurd rfl (diff r hr)
  | succ t ih =>
    obtain ⟨q,s,hq,hs⟩ := must_go hr hr (diff r hr)
    have key : s.1 = c.key x q := by simpa using List.find?_some hs
    by_cases ne : s.1 = r.1
    · have same : s = r := Option.some.inj (hs.symm.trans (by rw [← key,ne,fr]))
      subst s
      refine ih (c := r.2.apply x c) (o := o ++ r.2.output.toList) (fun b hb =>
        follow (diff b hb) hq hs (List.find?_cons_of_pos (by simp [key])))
        (by simp [Act.apply,tapes_eq,work]) rfl ?_
      intro stay
      simpa only [Act.apply,stay,moveInput] using move stay
    have fs : d.table.find? (·.1 = s.1) = some s := by rw [key,hs]
    have kept : [r,s].find? (·.1 = c.key x q) = some s := by
      rw [← key,List.find?_cons_of_neg (by simp [Ne.symm ne])]
      exact List.find?_cons_of_pos (by simp)
    have next := follow (diff s (List.mem_of_find?_eq_some hs)) hq hs kept
    obtain ⟨q',a,hq',ha⟩ := must_go hr (List.mem_of_find?_eq_some fs) next
    obtain ⟨u,fu,ur,us,uw,useful,arrival⟩ := third_key fr fs ne next
      (by simp [Act.apply,tapes_eq,work]) (.inr rfl)
    refine ⟨s,u,fr,fs,fu,ne,ur,us,initial,by simp [key,SCfg.key,work],uw,?_,?_,useful,arrival,?_,?_⟩
    · rw [key]
      exact prev.symm.trans hq
    · have ka : a.1 = (s.2.apply x c).key x q' := by simpa using List.find?_some ha
      exact ⟨a,List.mem_of_find?_eq_some ha,by rw [ka]; exact hq'⟩
    · intro stay
      rw [key]
      exact move stay
    · intro empty stay same
      rw [key] at same
      exact no_loop (diff s (List.mem_of_find?_eq_some hs)) hq hs kept (work.trans empty) stay same

theorem triple_le (f : Row → ℕ) {d : Desc} {x : List ℕ} {r s u : Row}
    (h : Visits d x r s u) :
    3 ≤ d.table.length ∧ f r + f s + f u ≤ (d.table.map f).sum := by
  obtain ⟨m,eq,len,rest⟩ := remove f (List.mem_of_find?_eq_some h.fr)
  have hs := rest s (List.mem_of_find?_eq_some h.fs) (fun e => h.sr (congrArg Prod.fst e))
  have hu := rest u (List.mem_of_find?_eq_some h.fu) (fun e => h.ur (congrArg Prod.fst e))
  obtain ⟨a,b⟩ := pair_le f hs hu (fun e => h.us (congrArg Prod.fst e))
  omega

theorem width_some (q : ℕ) : width (some q) = q+1 := by simp [width,eSym]

theorem width_zero (o : Option ℕ) (h : width o = 0) : o = none := by
  cases o with
  | none => rfl
  | some n => simp [width_some] at h

theorem sign_zero (m : SignType) (h : (encSign m).length = 0) : m = .zero := by
  cases m <;> first | rfl | contradiction

end PvsNP.RawCost
end

/- GapRawLength -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
abbrev Bits := List Bool

theorem front (w : Bits) : 2*(unframe w).length ≤ w.length := by
  match w with
  | [] => decide
  | [true] => decide
  | false :: ws => simp [unframe]
  | true :: b :: ws =>
    have := front ws
    simp only [unframe,List.length_cons]
    omega

theorem split (w : Bits) (nonempty : dropFrame w ≠ []) :
    2*(unframe w).length + 1 + (dropFrame w).length ≤ w.length := by
  match w with
  | [] | [true] => contradiction
  | false :: ws => simp [unframe,dropFrame,Nat.add_comm]
  | true :: b :: ws =>
    have := split ws nonempty
    simp only [unframe,dropFrame,List.length_cons]
    omega

theorem sym_width (w : Bits) : width (symDecoder.decode w) = w.length := by
  cases w with
  | nil => rfl
  | cons b w => exact width_some w.length

theorem sign_width (w : Bits) : (encSign (signDecoder.decode w)).length ≤ w.length := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> exact Nat.succ_le_succ (Nat.zero_le _)

def kcost (k : Key) : ℕ := 2*k.state + 2*width k.input +
  (if k.work ≠ [] then 3 else if k.input ≠ none then 1 else 0)

theorem keys (w : Bits) : kcost (keyDecoder.decode w) ≤ w.length := by
  let a := dropFrame w
  let u := dropFrame a
  let k := keyDecoder.decode w
  have ks : k.state = (unframe w).length := rfl
  have ki : width k.input = (unframe a).length := sym_width _
  have u1 (h : k.work ≠ []) : u ≠ [] := by
    intro z
    apply h
    change (frames u).map symDecoder.decode = []
    simp [z]
  change kcost k ≤ _
  rw [kcost,ks,ki]
  split_ifs with hw hi
  · have nn := u1 hw
    have np := List.length_pos_of_ne_nil nn
    have b := split a nn
    change 2*(unframe a).length+1+u.length ≤ a.length at b
    have al : 0 < a.length := by omega
    have c := split w (List.ne_nil_of_length_pos al)
    change 2*(unframe w).length + 1 + a.length ≤ _ at c
    omega
  · have pos : 0 < width k.input := Nat.pos_of_ne_zero (fun h => hi (width_zero _ h))
    have b := front a
    have al : 0 < a.length := by omega
    have c := split w (List.ne_nil_of_length_pos al)
    change 2*(unframe w).length + 1 + a.length ≤ _ at c
    omega
  · simp only [not_not] at hi
    have p : (unframe a).length = 0 := by rw [← ki,hi]; rfl
    simpa [p] using front w

def overhead (r : Row) : ℕ :=
  if r.2.state ≠ none ∨ r.2.output ≠ none then
    3 + 4*kcost r.1 + 4*(encSign r.2.inputTape).length +
      (if r.2.state ≠ none then 6 + 2*width r.2.state else 4)
  else 0

theorem actions (w : Bits) (active : (actDecoder.decode w).state ≠ none ∨
    (actDecoder.decode w).output ≠ none) :
    let r := actDecoder.decode w
    2*(encSign r.inputTape).length + 2*width r.output +
      (if r.state ≠ none then 3 + width r.state else 2) ≤ w.length ∧ w ≠ [] := by
  intro r
  let a := dropFrame w
  let b := dropFrame a
  let c := dropFrame b
  have st : width r.state = c.length := sym_width _
  have ou : width r.output = (unframe b).length := sym_width _
  have sg : (encSign r.inputTape).length ≤ (unframe w).length := sign_width _
  have bp : b ≠ [] := by
    intro e
    change symDecoder.decode (dropFrame b) ≠ none ∨ symDecoder.decode (unframe b) ≠ none at active
    rw [e] at active
    exact active.elim (fun h => h rfl) (fun h => h rfl)
  have small : 2*(unframe b).length + (if r.state ≠ none then 1+width r.state else 0) ≤ b.length := by
    split_ifs with ne
    · have pos : 0 < width r.state := Nat.pos_of_ne_zero (fun h => ne (width_zero _ h))
      have cp : c ≠ [] := List.ne_nil_of_length_pos (by omega)
      have d := split b cp
      change 2*(unframe b).length + 1 + c.length ≤ _ at d
      omega
    · simpa using front b
  have mid : 2*(unframe a).length + 1 + b.length ≤ a.length := split _ bp
  have ah : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have top : 2*(unframe w).length + 1 + a.length ≤ w.length := split _ ah
  refine ⟨?_,List.ne_nil_of_length_pos (by omega)⟩
  split_ifs at * <;> omega

abbrev decodeRow := (Decoder.pair keyDecoder actDecoder).decode

theorem per_row (w : Bits) :
    overhead (decodeRow w) + payload (decodeRow w) ≤ 2*w.length+1 := by
  let k := keyDecoder.decode (unframe w)
  let a := actDecoder.decode (dropFrame w)
  change overhead (k,a) + payload (k,a) ≤ _
  simp only [overhead,payload]
  split_ifs with active cont
  · have key : kcost k ≤ (unframe w).length := keys _
    obtain ⟨bound,nz⟩ := actions (dropFrame w) active
    have total := split w nz
    change 2*(encSign a.inputTape).length + 2*width a.output +
      (if a.state ≠ none then 3 + width a.state else 2) ≤ _ at bound
    rw [if_pos cont] at bound
    omega
  · have key : kcost k ≤ (unframe w).length := keys _
    obtain ⟨bound,nz⟩ := actions (dropFrame w) active
    have total := split w nz
    change 2*(encSign a.inputTape).length + 2*width a.output +
      (if a.state ≠ none then 3 + width a.state else 2) ≤ _ at bound
    rw [if_neg cont] at bound
    omega
  · push Not at active
    rw [active.2,show width none = 0 by rfl]
    omega


abbrev readRows (w : Bits) := (frames w).map decodeRow

theorem rows_cost (w : Bits) :
    ((readRows w).map overhead).sum + ((readRows w).map payload).sum ≤ w.length + 1 := by
  by_cases empty : w = []
  · simp [empty,readRows]
  have step : readRows w = decodeRow (unframe w) :: readRows (dropFrame w) := by
    simp only [readRows,frames_of_ne_nil empty,List.map_cons]
  rw [step,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  have cost := per_row (unframe w)
  by_cases last : dropFrame w = []
  · rw [last]
    simp only [readRows,frames_nil,List.map_nil,List.sum_nil,Nat.add_zero]
    exact cost.trans (Nat.add_le_add_right (front w) 1)
  have desc := rows_cost (dropFrame w)
  have budget := split w last
  omega
termination_by w.length
decreasing_by exact length_dropFrame_lt empty

theorem desc_length (w : Bits) (nonempty : (decodeDesc w).table ≠ []) :
    let d := decodeDesc w
    (d.table.map overhead).sum + (d.table.map payload).sum + 1 + 2*d.tapes ≤ w.length := by
  intro d
  let a := dropFrame w
  let b := dropFrame a
  have tb : d.table = readRows b := rfl
  have nb : b ≠ [] := by
    intro e
    apply nonempty
    rw [show (decodeDesc w).table = readRows b from rfl,e]
    simp [readRows]
  have n : 2*(unframe a).length + 1 + b.length ≤ a.length := split _ nb
  have h : 2*(unframe w).length + 1 + a.length ≤ w.length :=
    split _ (List.ne_nil_of_length_pos (by change 0 < a.length; omega))
  have ht : d.tapes = (unframe w).length := rfl
  rw [tb,ht]
  have := rows_cost b
  omega

end PvsNP.RawCost
end

/- GapRawBound -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem mixed_cost {d : Desc} {x : List ℕ} {t z : ℕ}
    (a : 1 ∈ (simulate d x t).1) (b : z ∈ (simulate d x t).1) (nz : z ≠ 1) :
    12 ≤ (d.table.map payload).sum := by
  obtain ⟨r,hr,or⟩ := emitted b
  obtain ⟨s,hs,os⟩ := emitted a
  have ne : s ≠ r := by rintro rfl; exact nz (Option.some.inj (or.symm.trans os))
  have le := (pair_le payload hr hs ne).2
  simp [payload,or,os,width_some] at le
  unfold payload at *
  omega

theorem cont_lb (r : Row) (go : r.2.state ≠ none) :
    11 + 4*kcost r.1 + 4*(encSign r.2.inputTape).length ≤ overhead r := by
  have pos : 0 < width r.2.state := Nat.pos_of_ne_zero (fun h => go (width_zero _ h))
  rw [overhead,if_pos (Or.inl go),if_pos go]
  omega

theorem act_lb (r : Row) (go : r.2.state ≠ none ∨ r.2.output ≠ none) :
    7 + 4*kcost r.1 ≤ overhead r := by
  rw [overhead,if_pos go]
  split <;> omega

theorem first_cost (r : Key) (h : r.input = some 1) : 5 ≤ kcost r := by
  rw [kcost,h,width_some]; split_ifs <;> first | omega | contradiction

theorem cheap_key (r : Key) (h : kcost r < 2) :
    r.state = 0 ∧ r.input = none ∧ r.work = [] := by
  have lo : 2*r.state + 2*width r.input ≤ kcost r := by unfold kcost; omega
  exact ⟨by omega,width_zero _ (by omega),by
    by_contra b
    rw [kcost,if_pos b] at h
    omega⟩

theorem distinct_keys (s u : Key) (ne : u ≠ s) : 2 ≤ kcost s + kcost u := by
  by_contra! bad
  obtain ⟨ss,si,sw⟩ := cheap_key s (by omega)
  obtain ⟨us,ui,uw⟩ := cheap_key u (by omega)
  apply ne
  cases u; cases s; simp_all

theorem raw_lower {v : Bits} {x : List ℕ} {r s u : Row} (head : x.head? = some 1)
    (vis : Visits (decodeDesc v) x r s u)
    (pay : 12 ≤ ((decodeDesc v).table.map payload).sum) : 74 ≤ v.length := by
  obtain ⟨len,sum⟩ := triple_le overhead vis
  have cost := desc_length v (List.ne_nil_of_length_pos (by omega))
  dsimp only at cost
  have rc := cont_lb r (by rw [vis.rs]; simp)
  obtain ⟨i,_,q⟩ := vis.cont
  have sc := cont_lb s (by rw [q]; simp)
  have uc := act_lb u vis.useful
  have first : r.1.input = some 1 := by simp [vis.initial,SCfg.key,init,inputSymbol,head]
  have fc := first_cost _ first
  have rest := distinct_keys _ _ vis.us
  by_cases stay : (encSign r.2.inputTape).length = 0
  · have both := first_cost _ ((vis.move (sign_zero _ stay)).trans head)
    omega
  omega

/-- The raw code need not be canonical. On a mixed output, two
transition rules from the table suffice to reproduce all output symbols. -/
theorem pair_replay {v : Bits} {x : List ℕ} {z t : ℕ}
    (short : v.length ≤ 73) (head : x.head? = some 1) (nz : z ≠ 1)
    (one : 1 ∈ (simulate (decodeDesc v) x t).1)
    (other : z ∈ (simulate (decodeDesc v) x t).1) :
    let d := decodeDesc v
    ∃ r ∈ d.table, ∃ s ∈ d.table, r.1 = (init d).key x d.q₀ ∧
      d.table.find? (·.1 = r.1) = some r ∧
      (simulate { d with table := [r,s] } x t).1 = (simulate d x t).1 := by
  intro d
  have initial : ∃ r ∈ d.table, r.1 = (init d).key x d.q₀ ∧
      d.table.find? (·.1 = r.1) = some r := by
    cases t with
    | zero => exact absurd one (by simp [simulate])
    | succ t =>
      cases e : d.table.find? (·.1 = (init d).key x d.q₀) with
      | none =>
        have halt : stepOut d x (init d,[]) = ({init d with state := none},[]) := by
          simp only [stepOut,Universal.step,show (init d).state = some d.q₀ from rfl,e]
          rfl
        change 1 ∈ ((stepOut d x)^[t+1] (init d,[])).2 at one
        rw [Function.iterate_succ_apply,halt,no_more rfl] at one
        contradiction
      | some r =>
        have eq : r.1 = (init d).key x d.q₀ := by simpa using List.find?_some e
        exact ⟨r,List.mem_of_find?_eq_some e,eq,by rw [eq,e]⟩
  obtain ⟨r,hr,key,fr⟩ := initial
  refine ⟨r,hr,?_⟩
  by_contra! fail
  have diff (s : Row) (hs : s ∈ d.table) : Diff d x r s t (init d) [] :=
    fun eq => fail s hs key fr eq.symm
  have fx : d.table.find? (·.1 = (init d).key x d.q₀) = some r := by rw [← key,fr]
  obtain ⟨s,u,h⟩ := second_key (t := t-1) (c := r.2.apply x (init d))
    (o := [] ++ r.2.output.toList) fr key (fun s hs => follow (diff s hs) rfl fx
      (List.find?_cons_of_pos (by simp [key]))) (by simp [Act.apply,tapes_eq,init]) rfl
      (fun stay => by simp [Act.apply,stay,init,moveInput,inputSymbol])
  have lb := raw_lower head h (mixed_cost one other nz)
  omega

end PvsNP.RawCost
end

/- GapRawPair -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem length_work (d : Desc) (x : List ℕ) (t : ℕ) :
    ((stepOut d x)^[t] (init d,[])).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [init]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepOut, Universal.step]
    split
    · exact ih
    split
    · exact ih
    simp only [Act.apply,tapes_eq,ih]

theorem found {d : Desc} {x : List ℕ} {t n : ℕ} (h : n ∈ (simulate d x t).1) :
    ∃ r ∈ d.table, d.table.find? (·.1 = r.1) = some r ∧ r.1.work.length = d.tapes ∧ r.2.output = some n := by
  change n ∈ ((stepOut d x)^[t] (init d, [])).2 at h
  induction t with
  | zero => simp at h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [stepOut,List.mem_append,Option.mem_toList] at h
    rcases h with old | new
    · exact ih old
    unfold Universal.step at new
    split at new
    · contradiction
    split at new
    · contradiction
    rename_i r hr
    have he := List.find?_some hr
    simp only [decide_eq_true_eq] at he
    refine ⟨r,List.mem_of_find?_eq_some hr,by rw [he]; exact hr,?_,new⟩
    rw [he]
    simp only [SCfg.key,List.length_map,length_work]

/-- Properties of the first two keys in a short mixed-output computation. -/
structure PairRun (d : Desc) (x : List ℕ) (r s : Row) (b c : ℕ) : Prop where
  tab : d.table = [r,s]
  first : r.1 = (init d).key x d.q₀
  rkey : r.1.input = some 1
  skey : s.1.input ≠ some 1
  ro : r.2.output = some b
  so : s.2.output = some c
  live : s.2.state ≠ none → r.2.inputTape ≠ .zero →
    d.tapes = 0 ∧ (s.1.input ≠ none → s.2.inputTape = .zero)

theorem no_twin (r s : Key) (ne : r ≠ s) (i : r.input = some 1) (j : s.input = some 1) :
    11 ≤ kcost r + kcost s := by
  by_contra! bad
  have a := first_cost _ i
  have b := first_cost _ j
  have eq (k : Key) (h : k.input = some 1) (l : kcost k ≤ 5) : k = ⟨0,some 1,[]⟩ := by
    rw [kcost,h,width_some] at l
    split_ifs at l with w hi
    · omega
    · have ks : k.state = 0 := by omega
      simp only [not_not] at w
      cases k; simp_all
    · contradiction
  exact ne ((eq _ i (by omega)).trans (eq _ j (by omega)).symm)

theorem projected_pair {v : Bits} {x : List ℕ} {z t : ℕ}
    (short : v.length ≤ 73) (head : x.head? = some 1) (nz : z ≠ 1)
    (one : 1 ∈ (simulate (decodeDesc v) x t).1)
    (other : z ∈ (simulate (decodeDesc v) x t).1) :
    ∃ (D : Desc) (r s : Row) (b c : ℕ), PairRun D x r s b c ∧
      (simulate D x t).1 = (simulate (decodeDesc v) x t).1 := by
  let d := decodeDesc v
  obtain ⟨r,hr,s,hs,key,fr,out⟩ := pair_replay short head nz one other
  let D := {d with table := [r,s]}
  have one' : 1 ∈ (simulate D x t).1 := out.symm ▸ one
  have other' : z ∈ (simulate D x t).1 := out.symm ▸ other
  obtain ⟨u,hu,fu,wu,ou⟩ := found one'
  obtain ⟨a,ha,fa,wa,oa⟩ := found other'
  have neq : u.1 ≠ a.1 := by
    intro e
    rw [e,fa] at fu
    have h := Option.some.inj fu
    exact nz (Option.some.inj (oa.symm.trans (congrArg (fun r : Row => r.2.output) h |>.trans ou)))
  change u ∈ [r,s] at hu
  change a ∈ [r,s] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu ha
  have data : r.1 ≠ s.1 ∧ (∃ b, r.2.output = some b) ∧ (∃ c, s.2.output = some c) := by
    rcases hu with rfl|rfl <;> rcases ha with ha|ha
    · exact absurd (congrArg Prod.fst ha.symm) neq
    · subst s; exact ⟨neq,⟨_,ou⟩,_,oa⟩
    · subst r; exact ⟨Ne.symm neq,⟨_,oa⟩,_,ou⟩
    · exact absurd (congrArg Prod.fst ha.symm) neq
  obtain ⟨ne,⟨b,rb⟩,⟨c,sc⟩⟩ := data
  have k1 : r.1.input = some 1 := by simp [key,SCfg.key,init,inputSymbol,head]
  have rn : r.2.state ≠ none := by
    intro dead
    cases t with
    | zero => exact absurd one (by simp [simulate])
    | succ t =>
      have start : stepOut d x (init d,[]) = (r.2.apply x (init d),[b]) := by
        have use : d.table.find? (·.1 = (init d).key x d.q₀) = some r := by rw [← key]; exact fr
        simp only [stepOut,Universal.step,show (init d).state = some d.q₀ from rfl,use,rb]
        rfl
      have small : (simulate d x (t+1)).1 = [b] := by
        change ((stepOut d x)^[t+1] (init d,[])).2 = _
        rw [Function.iterate_succ_apply,start,no_more
          (show (r.2.apply x (init d)).state = none from dead)]
      rw [show (simulate (decodeDesc v) x (t+1)).1 = [b] from small] at one other
      simp at one other
      omega
  have costs := desc_length v (List.ne_nil_of_mem hr)
  dsimp only at costs
  have pair := (pair_le overhead hr hs (fun e => ne (congrArg Prod.fst e.symm))).2
  have mixed := mixed_cost one other nz
  have rc := cont_lb r rn
  have used := act_lb s (.inr (by rw [sc]; simp))
  have k2 : s.1.input ≠ some 1 := by
    intro e
    have twins := no_twin _ _ ne k1 e
    omega
  refine ⟨D,r,s,b,c,⟨rfl,key,k1,k2,rb,sc,?_⟩,out⟩
  intro sn move
  have sct := cont_lb s sn
  have pos : 0 < (encSign r.2.inputTape).length :=
    Nat.pos_of_ne_zero (fun e => move (sign_zero _ e))
  have fc := first_cost _ k1
  have empty : (decodeDesc v).tapes = 0 := by
    by_contra! tapes
    have rcost : 7 ≤ kcost r.1 := by
      have nw : r.1.work ≠ [] := by simp [key,SCfg.key,init,tapes]
      rw [kcost,k1,width_some,if_pos nw]; omega
    have sec : 3 ≤ kcost s.1 := by
      have wk : s.1.work.length = (decodeDesc v).tapes := by
        rcases hu with h|h
        · rcases ha with eq|eq
          · exact (neq (congrArg Prod.fst (h.trans eq.symm))).elim
          · rw [← eq]; exact wa
        · rw [← h]; exact wu
      rw [kcost,if_pos (List.ne_nil_of_length_pos (wk.symm ▸ Nat.pos_of_ne_zero tapes))]
      omega
    omega
  refine ⟨empty,?_⟩
  intro h
  have il : 3 ≤ kcost s.1 := by
    have lw : 0 < width s.1.input := Nat.pos_of_ne_zero (fun z => h (width_zero _ z))
    rw [kcost]
    split_ifs <;> omega
  exact sign_zero _ (by omega)

end PvsNP.RawCost
end

/- GapRawPaths -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {d : Desc} {x : List ℕ} {r s : Row} {b c : ℕ}

def VisitsAt (d : Desc) (x : List ℕ) (p : SCfg) (u : Row) :=
  ∃ q, p.state = some q ∧ d.table.find? (·.1 = p.key x q) = some u

theorem VisitsAt.read {p : SCfg} {u : Row} (h : VisitsAt d x p u) :
    u.1.input = inputSymbol x p.inputPos := by
  obtain ⟨q,_,e⟩ := h
  have m : u.1 = p.key x q := by simpa using List.find?_some e
  rw [m]; rfl

theorem VisitsAt.unique {p q : SCfg} {u : Row} (a : VisitsAt d x p u)
    (b : VisitsAt d x q u) (pos : p.inputPos = q.inputPos) (tape : p.workTapes = q.workTapes) :
    p = q := by
  obtain ⟨i,pi,ps⟩ := a
  obtain ⟨j,qj,qs⟩ := b
  have h1 : u.1 = p.key x i := by simpa using List.find?_some ps
  have h2 : u.1 = q.key x j := by simpa using List.find?_some qs
  have same : i = j := congrArg Key.state (h1.symm.trans h2)
  cases p; cases q; simp_all

theorem VisitsAt.out {p : SCfg} {u : Row} {n : ℕ} (h : VisitsAt d x p u)
    (e : u.2.output = some n) (t : ℕ) :
    stream d x p (t+1) = n :: stream d x (u.2.apply x p) t := by
  obtain ⟨q,state,find⟩ := h
  simp [stream,Universal.step,state,find,e]

theorem repeat1 {p : SCfg} {u : Row} {n : ℕ} (h : VisitsAt d x p u)
    (o : u.2.output = some n) (same : u.2.apply x p = p) (t : ℕ) :
    (stream d x p t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [h.out o,same,List.length_cons,ih]

theorem repeat2 {p q : SCfg} {u v : Row} {i j : ℕ} (h : VisitsAt d x p u)
    (g : VisitsAt d x q v) (ou : u.2.output = some i) (ov : v.2.output = some j)
    (toQ : u.2.apply x p = q) (toP : v.2.apply x q = p) (t : ℕ) :
    (stream d x p t).length = t ∧ (stream d x q t).length = t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => rw [h.out ou,g.out ov,toP,toQ,List.length_cons,List.length_cons,ih.1,ih.2]; simp

theorem PairRun.nextStep (h : PairRun d x r s b c) {p : SCfg} {t i : ℕ} {ys : List ℕ}
    (eq : stream d x p t = i :: ys) :
    (VisitsAt d x p r ∧ b = i ∧ stream d x (r.2.apply x p) (t-1) = ys) ∨
    (VisitsAt d x p s ∧ c = i ∧ stream d x (s.2.apply x p) (t-1) = ys) := by
  have emits (u) (mem : u ∈ d.table) : u.2.output ≠ none := by
    rw [h.tab] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp [h.ro,h.so]
  obtain ⟨q,u,mem,_,f,state,o,next⟩ := first_row _ _ _ _ _ _ emits eq
  rw [h.tab] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Or.inl ⟨⟨q,state,f⟩,Option.some.inj (h.ro.symm.trans o),next⟩
  · exact Or.inr ⟨⟨q,state,f⟩,Option.some.inj (h.so.symm.trans o),next⟩

/-- A visit to the other key must be the last emission. If the input
symbol is blank, this visit is at the left blank. A return to the first
position can only repeat the previous two positions indefinitely. -/
theorem PairRun.last (h : PairRun d x r s b c) {p : SCfg} {t : ℕ}
    (use : VisitsAt d x p s) (mem : p.workTapes.length = d.tapes)
    (prev : p.state = r.2.state) (mv : r.2.inputTape ≠ .zero)
    (blank : s.1.input = none → p.inputPos = 0 ∧ r.2.inputTape = .neg)
    (limit : (stream d x p (t+1)).length < t+1) :
    stream d x (s.2.apply x p) t = [] := by
  let q := s.2.apply x p
  generalize eq : stream d x (s.2.apply x p) t = ys
  cases ys with
  | nil => rfl
  | cons z tail =>
    have sn : s.2.state ≠ none := by
      intro dead
      rw [stopped _ _ _ (show (s.2.apply x p).state = none from dead)] at eq
      contradiction
    obtain ⟨empty,still⟩ := h.live sn mv
    have nil : p.workTapes = [] := List.length_eq_zero_iff.mp (mem.trans empty)
    have nilq : q.workTapes = [] := by simp [q,Act.apply,nil,applyTapes]
    have pos : q.inputPos = p.inputPos ∨
        (q.inputPos = 1 ∧ p.inputPos = 0 ∧ r.2.inputTape = .neg) := by
      by_cases e : s.1.input = none
      · obtain ⟨p0,neg⟩ := blank e
        cases m : s.2.inputTape <;> simp [q,Act.apply,p0,neg,m,moveInput]
      · left; simp [q,Act.apply,still e,moveInput]
    obtain next|next := h.nextStep eq
    · obtain ⟨rr,_,_⟩ := next
      change VisitsAt d x q r at rr
      rcases pos with same|⟨q1,p0,m⟩
      · exact (h.skey (use.read.trans (by rw [← same,← rr.read,h.rkey]))).elim
      have back : r.2.apply x q = p := by
        have pst : (r.2.apply x q).state = p.state := prev.symm
        have pp : (r.2.apply x q).inputPos = p.inputPos := by
          simp [Act.apply,q1,p0,m,moveInput]
        have pt : (r.2.apply x q).workTapes = p.workTapes := by
          simp only [Act.apply,nilq,applyTapes,nil]
        generalize r.2.apply x q = z at pst pp pt ⊢
        cases z; cases p
        simp only at pst pp pt; rw [pst,pp,pt]
      exact absurd (repeat2 use rr h.so h.ro rfl back (t+1)).1 limit.ne
    · obtain ⟨ss,_,_⟩ := next
      change VisitsAt d x q s at ss
      have same : q.inputPos = p.inputPos := by
        rcases pos with a|⟨q1,_,_⟩
        · exact a
        · have at1 : inputSymbol x 1 = some 1 := by
            have eq1 := h.rkey
            rw [h.first] at eq1
            exact eq1
          exact (h.skey (ss.read.trans (by rw [q1,at1]))).elim
      have fixed := ss.unique use same (nilq.trans nil.symm)
      exact absurd (repeat1 use h.so fixed (t+1)) limit.ne

end PvsNP.RawCost
end

/- GapRawShape -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
variable {d : Desc} {x : List ℕ} {r s : Row} {b c : ℕ}

def route (x : List ℕ) (r : Row) : ℕ → ℕ → Prop
  | p,0 => inputSymbol x p ≠ some 1 ∧
    (inputSymbol x p = none → p = 0 ∧ r.2.inputTape = .neg)
  | p,n+1 => inputSymbol x p = some 1 ∧ route x r (moveInput p (some 1) r.2.inputTape) n

theorem PairRun.follows (h : PairRun d x r s b c) (mv : r.2.inputTape ≠ .zero)
    (k : ℕ) (p : SCfg) (t : ℕ) (ys : List ℕ)
    (tr : route x r p.inputPos k) (len : p.workTapes.length = d.tapes)
    (pr : k = 0 → p.state = r.2.state)
    (eq : stream d x p t = ys) (small : ys.length < t)
    (mixed : ∃ j ∈ ys, j ≠ b) : ys = List.replicate k b ++ [c] := by
  induction k generalizing p t ys with
  | zero =>
    cases ys with
    | nil => simp at mixed
    | cons a ys =>
      rw [route] at tr
      rcases h.nextStep eq with ⟨vis,_,_⟩ | ⟨vis,rfl,rest⟩
      · exact (tr.1 (vis.read.symm.trans h.rkey)).elim
      cases t with
      | zero => omega
      | succ t =>
        have stop := h.last (t := t) vis len (pr rfl) mv (fun z => tr.2 (vis.read.symm.trans z))
          (eq.symm ▸ small)
        rw [Nat.add_sub_cancel,stop] at rest
        rw [← rest]; rfl
  | succ k ih =>
    cases ys with
    | nil => simp at mixed
    | cons a ys =>
      rw [route] at tr
      rcases h.nextStep eq with ⟨vis,rfl,rest⟩ | ⟨vis,_,_⟩
      · have path : route x r (r.2.apply x p).inputPos k := by
          simp only [Act.apply,tr.1]
          exact tr.2
        have mm : ∃ j ∈ ys, j ≠ b := by
          obtain ⟨j,hj,ne⟩ := mixed
          exact ⟨j,(List.mem_cons.mp hj).resolve_left ne,ne⟩
        have tail := ih _ (t-1) ys path (by simp [Act.apply,tapes_eq,len])
          (fun _ => rfl) rest (by simp at small; omega) mm
        rw [tail,List.replicate_succ,List.cons_append]
      exact (h.skey (vis.read.trans tr.1)).elim

theorem PairRun.zero_impossible (h : PairRun d x r s b c) (mv : r.2.inputTape = .zero)
    (p : SCfg) (t : ℕ) (ys : List ℕ) (head : inputSymbol x p.inputPos = some 1)
    (eq : stream d x p t = ys) (mixed : ∃ j ∈ ys, j ≠ b) : False := by
  induction ys generalizing p t with
  | nil => simp at mixed
  | cons a ys ih =>
    rcases h.nextStep eq with ⟨_,rfl,rest⟩ | ⟨vis,_,_⟩
    · obtain ⟨j,hj,ne⟩ := mixed
      exact ih _ _ (by simpa only [Act.apply,mv,moveInput] using head) rest
        ⟨j,(List.mem_cons.mp hj).resolve_left ne,ne⟩
    exact h.skey (vis.read.trans head)

def pref (xs : List ℕ) := 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: xs

theorem shape {v : Bits} {xs : List ℕ} {z t : ℕ} {ys : List ℕ}
    (short : v.length ≤ 73) (nz : z ≠ 1)
    (one : 1 ∈ ys) (other : z ∈ ys) (small : ys.length < t)
    (out : (simulate (decodeDesc v) (pref xs) t).1 = ys) :
    ∃ (b c : ℕ) (m : ℕ), (m = 1 ∨ m = 7) ∧ ys = List.replicate m b ++ [c] := by
  obtain ⟨D,r,s,b,c,h,eq⟩ := projected_pair (x := pref xs) (t := t) short rfl nz
    (by rw [out]; exact one) (by rw [out]; exact other)
  have run : stream D (pref xs) (init D) t = ys := by
    have u := eq.trans out
    change ((stepOut D (pref xs))^[t] (init D,[])).2 = ys at u
    rwa [stream_eq,List.nil_append] at u
  have mixed : ∃ j ∈ ys, j ≠ b := by
    by_cases e : b = 1
    · exact ⟨z,other,e.symm ▸ nz⟩
    exact ⟨1,one,Ne.symm e⟩
  have mv : r.2.inputTape ≠ .zero := fun e => h.zero_impossible e _ t _ rfl run mixed
  obtain ⟨m,hm,tr⟩ : ∃ m, (m = 1 ∨ m = 7) ∧ route (pref xs) r 1 m := by
    cases e : r.2.inputTape with
    | zero => contradiction
    | neg => exact ⟨1,.inl rfl,by simp [route,e,moveInput,pref,inputSymbol]⟩
    | pos => exact ⟨7,.inr rfl,by simp [route,e,moveInput,pref,inputSymbol]⟩
  exact ⟨b,c,m,hm,h.follows mv m _ t ys tr (by simp [init]) (by intro; omega) run small mixed⟩

end PvsNP.RawCost
end

/- GapRawCounter -/
section
set_option autoImplicit false
namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def a : Desc := ⟨0,0,[(⟨0,some 1,[]⟩,⟨.zero,[],some 1,none⟩)]⟩
def x := frame (eDesc a)
def w := frame x ++ List.replicate 68 true
def half (k : ℕ) := (frame (List.replicate k true)).dropLast
def r1 := frame (false :: half 2) ++ frame [true] ++ frame [] ++ frame [] ++ [true]
def r0 (k : ℕ) := frame (false :: half 1) ++ frame [true] ++ frame [] ++ frame (List.replicate (k+1) true) ++ [true]
def raw (k : ℕ) := [false,false] ++ frame r1 ++ (frame (r0 k)).dropLast
def zc (k : ℕ) : Desc := ⟨0,0,[(⟨0,some 1,[]⟩,⟨.pos,[],none,some 0⟩),
 (⟨0,some 0,[]⟩,⟨.pos,[],some k,some 0⟩)]⟩

theorem raw_ok (k : ℕ) (h : k = 0 ∨ k = 1) : decodeDesc (raw k) = zc k := by
  have rows : frames (dropFrame (dropFrame (raw k))) = [r1,r0 k] := by
    change frames (frame r1 ++ (frame (r0 k)).dropLast) = _
    rw [frames_frame_append,frames_of_ne_nil (by rcases h with rfl|rfl <;> decide)]
    have stop : dropFrame (frame (r0 k)).dropLast = [] := by rcases h with rfl|rfl <;> rfl
    rw [stop,frames_nil]
    rcases h with rfl|rfl <;> rfl
  change (⟨0,0,(frames (dropFrame (dropFrame (raw k)))).map
    (Decoder.pair keyDecoder actDecoder).decode⟩ : Desc) = _
  rw [rows]
  have act1 : (Decoder.pair keyDecoder actDecoder).decode r1 =
      (⟨0,some 1,[]⟩,⟨.pos,[],none,some 0⟩) := by
    change ((⟨0,some 1,(frames []).map symDecoder.decode⟩ : Key),
      (⟨.pos,(frames []).map tapeActDecoder.decode,none,some 0⟩ : Act)) = _
    rw [frames_nil]; rfl
  have act0 : (Decoder.pair keyDecoder actDecoder).decode (r0 k) =
      (⟨0,some 0,[]⟩,⟨.pos,[],some k,some 0⟩) := by
    rcases h with rfl|rfl
    · change ((⟨0,some 0,(frames []).map symDecoder.decode⟩ : Key),
        (⟨.pos,(frames []).map tapeActDecoder.decode, some 0,some 0⟩ : Act)) = _
      rw [frames_nil]; rfl
    · change ((⟨0,some 0,(frames []).map symDecoder.decode⟩ : Key),
        (⟨.pos,(frames []).map tapeActDecoder.decode, some 1,some 0⟩ : Act)) = _
      rw [frames_nil]; rfl
  simp only [List.map_cons,List.map_nil,act1,act0]
  rfl

end PvsNP.RawCost
end

/- GapCounterHits -/
section
set_option autoImplicit false
namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

private def cursor (p : ℕ) (out : List ℕ) : SCfg × List ℕ := (⟨some 0,p+1,[]⟩,out)

private theorem scan (k : ℕ) (v : List ℕ) (s : List Bool) (p : ℕ) (out : List ℕ)
    (rest : v.drop p = s.map Bool.toNat) :
    (stepOut (zc k) v)^[s.length+1] (cursor p out) =
      (⟨none,p+s.length+1,[]⟩,out ++ List.replicate (s.count false) k) := by
  induction s generalizing p out with
  | nil =>
    have eof : inputSymbol v (p+1) = none := by simp [inputSymbol,rest]
    rw [List.length_nil,Function.iterate_one]
    simp only [stepOut,cursor,step_eq_stepWith,eof]
    simp [stepWith,zc]
  | cons b s ih =>
    have read : inputSymbol v (p+1) = some b.toNat := by simp [inputSymbol,rest]
    have drop : v.drop (p+1) = s.map Bool.toNat := by
      rw [← List.drop_drop,rest]
      rfl
    rw [List.length_cons,Function.iterate_succ_apply]
    cases b with
    | false =>
      have step : stepOut (zc k) v (cursor p out) = cursor (p+1) (out ++ [k]) := by
        simp only [stepOut,cursor,step_eq_stepWith,read]
        rfl
      rw [step,ih _ _ drop]
      simp [List.replicate_succ,Nat.add_assoc,Nat.add_comm 1]
    | true =>
      have step : stepOut (zc k) v (cursor p out) = cursor (p+1) out := by
        simp only [stepOut,cursor,step_eq_stepWith,read]
        change cursor (p+1) (out ++ []) = _
        rw [List.append_nil]
        rfl
      rw [step,ih _ _ drop]
      simp [Nat.add_assoc,Nat.add_comm 1]

theorem zero_count_run (k : ℕ) (s : List Bool) :
    simulate (zc k) (s.map Bool.toNat) (s.length+1) =
      (List.replicate (s.count false) k,true) := by
  have line := scan k (s.map Bool.toNat) s 0 [] (by simp)
  change (stepOut (zc k) (s.map Bool.toNat))^[s.length+1] (init (zc k),[]) = _ at line
  unfold simulate
  rw [line]
  rfl

private theorem raw_intro {machine advice y input : List Bool} {T : ℕ}
    (small : machine.length+1 ≤ 72) (short : advice.length+1 ≤ 72) (big : 2^72 ≤ T)
    (run : simulate (decodeDesc machine) ((frame input ++ advice).map Bool.toNat) T =
      (y.map Bool.toNat,true)) : y ∈ PvsNP.Many.sample input T := by
  obtain ⟨p,ep,lp⟩ := Many.index machine
  obtain ⟨q,eq,lq⟩ := Many.index advice
  have out : snapshot input T (p,q) = (y.map Bool.toNat,true) := by
    simp only [snapshot,ep,eq,run]
  have hp : p < T := lp.trans_le ((Nat.pow_le_pow_right (by decide) small).trans big)
  have hq : q < T := lq.trans_le ((Nat.pow_le_pow_right (by decide) short).trans big)
  refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp,Finset.mem_range.mpr hq⟩,by rw [out]⟩,?_⟩
  simp [out,List.map_map,Function.comp_def]

theorem sample_repeat (v : List Bool) (T z : ℕ) (size : (frame v).length ≤ 487)
    (zeros : (frame v).count false = z) (big : 2^72 ≤ T)
    (b : Bool) (i : ℕ) (hi : i < 57) :
    List.replicate (z+i) b ∈ PvsNP.Many.sample v T := by
  let advice := List.replicate i false
  have small : (raw b.toNat).length+1 ≤ 72 := by cases b <;> decide
  have short : advice.length+1 ≤ 72 := by simp only [advice,List.length_replicate]; omega
  have fuel : (frame v ++ advice).length+1 ≤ T := by
    simp only [advice,List.length_append,List.length_replicate]
    omega
  have num : (frame v ++ advice).count false = z+i := by
    simp [advice,List.count_append,zeros]
  refine raw_intro (input := v) (y := List.replicate (z+i) b) small short big ?_
  rw [raw_ok b.toNat (by cases b <;> decide)]
  apply halted_output fuel
  rw [zero_count_run,num,List.map_replicate]

theorem hit_count (A B : Finset (List Bool)) (z r L : ℕ) (pos : 0 < z) (cap : z+r ≤ L+1)
    (accept : ∀ y : List Bool, y.length ≤ L → y ∈ A)
    (found : ∀ (b : Bool) (i : ℕ), i < r → List.replicate (z+i) b ∈ B) :
    2*r ≤ (A ∩ B).card := by
  let f := fun p : Bool × Fin r => List.replicate (z+p.2.val) p.1
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have len := congrArg List.length h
    simp only [f,List.length_replicate] at len
    have same := Fin.ext (show i.val = j.val by omega)
    subst j
    have heads := congrArg List.head? h
    simp [f,List.head?_replicate,pos.ne'] at heads
    exact Prod.ext heads rfl
  have sub : Finset.univ.image f ⊆ A ∩ B := by
    intro y hy
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_inter.mpr ⟨accept _ ?_,found b i i.isLt⟩
    simp only [f,List.length_replicate]
    omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at bound
  exact bound

end PvsNP.RawCost
end

/- GapCompact -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

/-- Omit terminators of the last frames at three different depths.
The total decoder treats a trailing partial frame as closed. -/
def tinyRow := frame (false :: half 2) ++ [false,false] ++ half 2
def tinyDesc := [false,false] ++ (frame tinyRow).dropLast
def compact := (frame tinyDesc).dropLast
def inst := frame compact ++ List.replicate 44 true

theorem compact_verifies : decodeDesc (unframe compact) = a := by
  change (⟨0,0,(frames (frame tinyRow).dropLast).map
    (Decoder.pair keyDecoder actDecoder).decode⟩ : Desc) = _
  rw [frames_of_ne_nil (by decide),show dropFrame (frame tinyRow).dropLast = [] by rfl,frames_nil]
  have node : (Decoder.pair keyDecoder actDecoder).decode tinyRow =
      (⟨0,some 1,[]⟩,⟨.zero,[],some 1,none⟩) := by
    change ((⟨0,some 1,(frames []).map symDecoder.decode⟩ : Key),
      (⟨.zero,(frames []).map tapeActDecoder.decode,some 1,none⟩ : Act)) = _
    rw [frames_nil]; rfl
  rw [show unframe (frame tinyRow).dropLast = tinyRow by rfl,List.map_cons,node]
  rfl

theorem compact_all (y : List Bool) (h : y.length ≤ 44) : y ∈ solutions compact 44 := by
  rw [solutions_iff,compact_verifies]
  exact ⟨h,halted_output (show 1 ≤ 44 by decide) (by rfl)⟩

set_option maxRecDepth 4096 in
theorem compact_size : compact.length = 72 ∧ inst.length = 189 ∧
    (frame inst).count false = 8 := by exact ⟨rfl,rfl,rfl⟩

end PvsNP.RawCost
end

/- GapCensusBound -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

def bit (i : ℕ) := decide (i = 1)
def pureWords (B : ℕ) : Finset Bits :=
  (Finset.univ : Finset (Bool × Fin (B+1))).image (fun p => List.replicate p.2.val p.1)
def mixedWords : Finset Bits :=
  (Finset.univ : Finset (Bool × Bool × Bool)).image (fun p =>
    List.replicate (if p.1 then 1 else 7) p.2.1 ++ [p.2.2])

theorem pure_card (B : ℕ) : (pureWords B ∪ mixedWords).card ≤ 2*(B+1)+8 := by
  apply le_trans (Finset.card_union_le _ _)
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

theorem to_pure {B : ℕ} (ys : List ℕ) (h : ys.length ≤ B) (b : Bool)
    (same : ∀ a ∈ ys, bit a = b) : ys.map bit ∈ pureWords B := by
  refine Finset.mem_image.mpr ⟨(b,⟨ys.length,by omega⟩),Finset.mem_univ _,?_⟩
  change List.replicate ys.length b = ys.map bit
  rw [List.map_congr_left (g := fun _ => b) same,List.map_const']

theorem pool {v : Bits} {xs ys : List ℕ} {B t : ℕ}
    (short : v.length ≤ 73) (fit : ys.length ≤ B) (large : B < t)
    (out : (simulate (decodeDesc v) (pref xs) t).1 = ys) :
    ys.map bit ∈ pureWords B ∪ mixedWords := by
  rw [Finset.mem_union]
  by_cases one : 1 ∈ ys
  · by_cases other : ∃ z ∈ ys, z ≠ 1
    · obtain ⟨z,hz,nz⟩ := other
      obtain ⟨b,c,m,split,eq⟩ := shape short nz one hz (fit.trans_lt large) out
      right
      refine Finset.mem_image.mpr ⟨(decide (m = 1),bit b,bit c),Finset.mem_univ _,?_⟩
      rcases split with rfl|rfl <;> simp [eq]
    push Not at other
    exact Or.inl (to_pure _ fit true (fun a ha => by simp [bit,other a ha]))
  exact Or.inl (to_pure _ fit false (fun a ha => by
    have : a ≠ 1 := fun e => one (e ▸ ha)
    simp [bit,this]))

theorem census_bound (u v : Bits) (B T : ℕ)
    (head : ∀ a : Bits, ∃ xs : List ℕ, (frame v ++ a).map Bool.toNat = pref xs)
    (limit : T ≤ 2^74) (large : B < T) :
    (solutions u B ∩ sample v T).card ≤ 2*(B+1)+8 := by
  apply le_trans _ (pure_card B)
  apply Finset.card_le_card
  intro y hy
  obtain ⟨h,m⟩ := Finset.mem_inter.mp hy
  have size := (Finset.mem_filter.mp h).2.1
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp m
  have lt : i < T := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
  have short : i.bits.dropLast.length ≤ 73 := by
    have l := Nat.size_le.mpr (lt.trans_le limit)
    rw [List.length_dropLast,Nat.size_eq_bits_len]
    omega
  obtain ⟨xs,eq⟩ := head j.bits.dropLast
  rw [List.length_map] at size
  exact pool (xs := xs) short size large (by simp only [snapshot,eq])

theorem full (u : Bits) (B : ℕ) (ok : ∀ y : Bits, y.length ≤ B → y ∈ solutions u B) :
    2^B ≤ (solutions u B).card := by
  let all := Finset.univ.image (List.ofFn : (Fin B → Bool) → Bits)
  have count : all.card = 2^B := by
    simp only [all,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← count]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hy
  exact ok _ List.length_ofFn.le

def Delayed (k : ℕ) (u : Bits) (B T : ℕ) : Prop :=
  let v := frame u ++ List.replicate B true
  let s := (solutions u B ∩ sample v T).card
  u.length+2 ≤ s ∧ s < (solutions u B).card ∧ (v.length+2+s)^k < T

end PvsNP.RawCost
end

/- GapCensusNine -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

private theorem lower_compact (u v : Bits) (T : ℕ)
    (ok : ∀ y : Bits, y.length ≤ 44 → y ∈ solutions u 44)
    (sz : v.length = 189) (zeros : (frame v).count false = 8) (big : 2^72 ≤ T) :
    74 ≤ (solutions u 44 ∩ sample v T).card := by
  apply hit_count _ _ 8 37 44 (by decide) le_rfl ok
  exact fun b i hi => sample_repeat v T 8 (by simp [sz]) zeros big b i (by omega)

theorem compact_hits : 74 ≤ (solutions compact 44 ∩ sample inst (2^74)).card :=
  lower_compact compact inst (2^74) compact_all compact_size.2.1 compact_size.2.2 (by decide)

theorem compact_top : (solutions compact 44 ∩ sample inst (2^74)).card ≤ 98 := by
  refine census_bound compact inst 44 _ ?_ le_rfl (by decide)
  intro a
  exact ⟨((frame inst ++ a).map Bool.toNat).drop 8,by rfl⟩

private theorem cutoff (k s total m n : ℕ) (xlen : m = 72) (wlen : n = 189)
    (lower : 74 ≤ s) (upper : s ≤ 98) (abundant : 2^44 ≤ total) :
    (m+2 ≤ s ∧ s < total ∧ (n+2+s)^k < 2^74) ↔ k ≤ 9 := by
  rw [xlen,wlen]
  constructor
  · rintro ⟨_,_,time⟩
    by_contra! big
    have lo : 265^10 ≤ (189+2+s)^k :=
      (Nat.pow_le_pow_left (by omega : 265 ≤ 189+2+s) 10).trans (Nat.pow_le_pow_right (by omega) big)
    exact (show ¬265^10 < (2:ℕ)^74 by decide) (lo.trans_lt time)
  · intro small
    refine ⟨by omega,by omega,?_⟩
    exact lt_of_le_of_lt ((Nat.pow_le_pow_left (by omega : 189+2+s ≤ 289) k).trans
      (Nat.pow_le_pow_right (by omega) small)) (by decide)

private theorem via_count (k : ℕ) (u v : Bits) (B T : ℕ)
    (vw : v = frame u ++ List.replicate B true)
    (xlen : u.length = 72) (wlen : v.length = 189) (tv : T = 2^74)
    (lower : 74 ≤ (solutions u B ∩ sample v T).card)
    (upper : (solutions u B ∩ sample v T).card ≤ 98)
    (abundant : 2^44 ≤ (solutions u B).card) :
    Delayed k u B T ↔ k ≤ 9 := by
  subst v T
  exact cutoff _ _ _ _ _ xlen wlen lower upper abundant

theorem range_nine (k : ℕ) : Delayed k compact 44 (2^74) ↔ k ≤ 9 :=
  via_count k compact inst 44 (2^74) rfl compact_size.1 compact_size.2.1 rfl
    compact_hits compact_top (full compact 44 compact_all)

end PvsNP.RawCost
end

open PvsNP.RawCost
set_option maxRecDepth 4096 in
theorem solution :
    ∃ x : List Bool,
      let B := 44
      let T : ℕ := 2^74
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let s := (answers ∩ outputs).card
      x.length = 72 ∧ w.length = 189 ∧ 74 ≤ s ∧ s ≤ 98 ∧ 2^44 ≤ answers.card ∧
        ∀ k : ℕ, (x.length+2 ≤ s ∧ s < answers.card ∧ (w.length+2+s)^k < T) ↔ k ≤ 9 := by
  have h : ∃ u : Bits,
      u.length = 72 ∧ (frame u ++ List.replicate 44 true).length = 189 ∧
      74 ≤ (PvsNP.Many.solutions u 44 ∩ PvsNP.Many.sample
        (frame u ++ List.replicate 44 true) (2^74)).card ∧
      (PvsNP.Many.solutions u 44 ∩ PvsNP.Many.sample
        (frame u ++ List.replicate 44 true) (2^74)).card ≤ 98 ∧
      2^44 ≤ (PvsNP.Many.solutions u 44).card ∧
      ∀ k : ℕ, Delayed k u 44 (2^74) ↔ k ≤ 9 :=
    ⟨compact,compact_size.1,compact_size.2.1,compact_hits,compact_top,
      full compact 44 compact_all,range_nine⟩
  exact h
