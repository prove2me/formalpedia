-- Prove2me | solution 1 for DynApproxIdx.Main.delayed_dyadic_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:40:31.123061+00:00
-- url     : https://prove2.me/submissions/50e9a5c8-71b1-4030-83eb-6ebcdce5bf90

import Definitions.hex_8b.hex_57.Def_DynApproxIdx_Main_DyadicCatchup
open DynApproxIdx.Main.DelayedDyadic

private theorem bounds (n l : ℕ) :
    2*ready n (l+1) ≤ ready n l ∧ ready n l ≤ 2*ready n (l+1)+3 := by
  simp only [ready,pow_succ,←Nat.div_div_eq_div_mul]
  omega

private theorem expand_blocks (l j m : ℕ) :
    ((List.range' j m).map fun i => (l,i)).flatMap entries =
      List.range' (j*2^l) (m*2^l) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ]
    simp only [List.map_cons,List.flatMap_cons,entries]
    rw [ih,show (j+1)*2^l=j*2^l+2^l by ring,List.range'_append_1]
    congr 1
    ring

private theorem join_prefix (m n : ℕ) :
    List.range' 0 m ++ List.range' m n = List.range' 0 (m+n) := by
  simpa only [Nat.zero_add] using (@List.range'_append_1 0 m n)

private theorem expand_row (n l : ℕ) :
    List.range' 0 (ready n (l+1)*2^(l+1)) ++ (row n l).flatMap entries =
      List.range' 0 (ready n l*2^l) := by
  rw [row,expand_blocks]
  have e : 2*ready n (l+1)*2^l=ready n (l+1)*2^(l+1) := by rw [pow_succ];ring
  rw [e,join_prefix]
  congr 1
  rw [←e,←Nat.add_mul]
  rw [Nat.add_sub_of_le (bounds n l).1]

private theorem expand_levels (n l d : ℕ) :
    List.range' 0 (ready n (l+d)*2^(l+d)) ++ (levels n l d).flatMap entries =
      List.range' 0 (ready n l*2^l) := by
  induction d generalizing l with
  | zero => simp [levels]
  | succ d ih =>
    simp only [levels,List.flatMap_append,←List.append_assoc]
    rw [show l+(d+1)=(l+1)+d by omega,ih,expand_row]

private theorem admissible (n l d : ℕ) :
    (levels n l d).length ≤ 3*d ∧
    ∀ b∈levels n l d, (b.2+3)*2^b.1 ≤ n := by
  induction d generalizing l with
  | zero => simp [levels]
  | succ d ih =>
    obtain ⟨len,old⟩ := ih (l+1)
    have ⟨lo,hi⟩ := bounds n l
    constructor
    · simp only [levels,List.length_append,row,List.length_map,List.length_range']
      omega
    · intro b h
      rcases List.mem_append.mp h with h|h
      · exact old b h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have hmem := (List.mem_range'_1.mp hj).2
        have hlt : j < ready n l := by omega
        have hq : j+3 ≤ n / 2^l := by unfold ready at hlt; omega
        exact (Nat.le_div_iff_mul_le (by positivity)).mp hq

private theorem cover_all (n : ℕ) :
    (blocks n).flatMap entries ++ recent n = List.range n ∧
    (blocks n).length ≤ 3*(Nat.log 2 n + 1) ∧ (recent n).length ≤ 2 ∧
    ∀ b ∈ blocks n, (b.2+3)*2^b.1 ≤ n := by
  have hh : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hr : ready n (Nat.log 2 n+1)=0 := by simp [ready,Nat.div_eq_of_lt hh]
  have exp := expand_levels n 0 (Nat.log 2 n+1)
  simp only [Nat.zero_add,hr,Nat.zero_mul,List.range'_zero,List.nil_append,pow_zero,Nat.mul_one] at exp
  have H := admissible n 0 (Nat.log 2 n+1)
  refine ⟨?_,H.1,?_,H.2⟩
  · rw [blocks,exp,recent,join_prefix]
    rw [List.range_eq_range'];congr 1; simp [ready]
  · simp [recent,ready];omega

open DynApproxIdx.Main DynApproxIdx.Main.DyadicCatchup

private theorem next (s : State) (e : Event) (hs : Inv s)
    (he : match e with | .tick => True | .erase i => i∈visible s) :
    Inv (step s e) ∧ visible (step s e) = update (visible s) e ∧
    RRValidFrom s.physical (command s e) ∧
    (command s e).foldl (fun (T : Set ℕ) o => o.apply T) s.physical = (step s e).physical ∧
    (command s e).length ≤ 1 ∧
    (step s e).pending.length = s.pending.length - ticks [e] := by
  rcases s with ⟨S,js⟩
  obtain ⟨nd,alive⟩ := hs
  cases e with
  | erase i =>
    obtain ⟨hS,hjs⟩ := he
    refine ⟨⟨nd,?_⟩,?_,⟨hS,trivial⟩,rfl,by simp [command],by simp [step,ticks]⟩
    · intro j hj
      exact ⟨alive j hj,fun h => hjs (by rwa [←(Set.mem_singleton_iff.mp h)])⟩
    · ext
      simp only [visible,step,update,Set.mem_ofPred_eq,Set.mem_sdiff]
      tauto
  | tick =>
    cases js with
    | nil =>
      exact ⟨⟨nd,alive⟩,rfl,trivial,rfl,by simp [command],rfl⟩
    | cons j js =>
      obtain ⟨hj,nd⟩ := List.nodup_cons.mp nd
      refine ⟨⟨nd,?_⟩,?_,⟨alive j (.head _),trivial⟩,rfl,by simp [command],rfl⟩
      · intro i hi
        exact ⟨alive i (.tail _ hi),fun h => hj (by rwa [←(Set.mem_singleton_iff.mp h)])⟩
      · ext
        simp only [visible,step,update,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_singleton_iff,List.mem_cons,not_or]
        tauto

private theorem rr_append (S : Set ℕ) (as bs : List RROp) (ha : RRValidFrom S as)
    (hb : RRValidFrom (as.foldl (fun (T : Set ℕ) o => o.apply T) S) bs) :
    RRValidFrom S (as++bs) := by
  induction as generalizing S with
  | nil => exact hb
  | cons a as ih => exact ⟨ha.1,ih _ ha.2 hb⟩

private theorem simulate (s : State) (es : List Event) (hs : Inv s) (hv : valid (visible s) es) :
    let t := es.foldl step s
    Inv t ∧ visible t = es.foldl update (visible s) ∧
    RRValidFrom s.physical (commands s es) ∧
    ((commands s es).foldl (fun (T : Set ℕ) o => o.apply T) s.physical = t.physical) ∧
    (commands s es).length ≤ es.length ∧ t.pending.length = s.pending.length - ticks es := by
  induction es generalizing s with
  | nil => exact ⟨hs,rfl,trivial,rfl,by simp [commands],by simp [ticks]⟩
  | cons e es ih =>
    obtain ⟨inv,vis,v,eq,c,p⟩ := next s e hs hv.1
    obtain ⟨inv',vis',v',eq',c',p'⟩ := ih (step s e) inv (vis.symm ▸ hv.2)
    refine ⟨inv',by simpa only [List.foldl_cons,vis] using vis',rr_append _ _ _ v (eq.symm ▸ v'),?_,?_,?_⟩
    · simpa only [commands,List.foldl_append,eq,List.foldl_cons] using eq'
    · simp only [commands,List.length_append,List.length_cons];omega
    · simp only [List.foldl_cons,p',p]
      cases e <;> simp only [ticks] <;> omega

open DynApproxIdx.Main DynApproxIdx.Main.DelayedDyadic DynApproxIdx.Main.DyadicCatchup

theorem solution (n : ℕ) :
    ((blocks n).flatMap entries ++ recent n = List.range n ∧
     (blocks n).length ≤ 3*(Nat.log 2 n + 1) ∧ (recent n).length ≤ 2 ∧
     ∀ b∈blocks n, (b.2+3)*2^b.1 ≤ n) ∧
    (∀ (select : ℕ → List ℕ),
      ((blocks n).flatMap (fun b => (entries b).flatMap select)) ++ (recent n).flatMap select =
        (List.range n).flatMap select) ∧
    (∀ (s : State) (es : List Event), Inv s → valid (visible s) es →
      let t := es.foldl step s
      RRValidFrom s.physical (commands s es) ∧
      (commands s es).foldl (fun (T : Set ℕ) o => o.apply T) s.physical = t.physical ∧
      (commands s es).length ≤ es.length ∧
      (∀ j, (command ((es.take j).foldl step s) (es[j]?.getD .tick)).length ≤ 1) ∧
      t.pending.length = s.pending.length - ticks es ∧
      (s.pending.length ≤ ticks es → t.physical = es.foldl update (visible s))) := by
  have C := cover_all n
  refine ⟨C,?_,?_⟩
  · intro select
    simpa only [List.flatMap_append,List.flatMap_assoc] using congrArg (List.flatMap select) C.1
  · intro s es hs hv
    obtain ⟨inv,vis,v,eq,c,p⟩ := simulate s es hs hv
    refine ⟨v,eq,c,?_,p,?_⟩
    · intro j
      generalize (es.take j).foldl step s = s'
      generalize es[j]?.getD Event.tick = e
      cases e <;> simp [command]
    · intro ht
      have empty : (es.foldl step s).pending = [] := List.length_eq_zero_iff.mp
        (p.trans (Nat.sub_eq_zero_of_le ht))
      rw [←vis]
      ext i
      simp [visible,empty]
