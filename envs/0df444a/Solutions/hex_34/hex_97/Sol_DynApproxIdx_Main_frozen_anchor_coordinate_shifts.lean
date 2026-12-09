-- Prove2me | solution 1 for DynApproxIdx.Main.frozen_anchor_coordinate_shifts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:34:15.649763+00:00
-- url     : https://prove2.me/submissions/d9ced170-2b52-47d4-aa6a-dce6ec5f0bd4

import Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.MeasuredSequence
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega

private theorem mass_cons (g : Gap) (gs : List Gap) : mass (g::gs)=g.delta+mass gs := by simp [mass]
private theorem mass_append (a b : List Gap) : mass (a++b)=mass a+mass b := by simp [mass]
private theorem observed_append (x : ℕ) (a b : List Gap) :
    observed x (a++b)=observed x a++observed (x+mass a) b := by
  induction a generalizing x with
  | nil => simp [observed,mass]
  | cons g a ih => simp [observed,ih,mass_cons,Nat.add_assoc]

private theorem observed_length (x : ℕ) (g : List Gap) : (observed x g).length=g.length := by
  induction g generalizing x with
  | nil => rfl
  | cons g gs ih => simp [observed,ih]

private theorem measure_sum (h : ℕ) (t : Node) (good : Good operations h t) : t.measure.1=mass t.contents := by
  induction good with
  | leaf g => simp [tip,Tree.measure,Tree.contents,operations,mass]
  | @two h a b ga gb ia ib =>
    change a.measure.1+b.measure.1=mass (a.contents++b.contents);rw [ia,ib,mass_append]
  | @three h a b c ga gb gc ia ib ic =>
    change a.measure.1+b.measure.1+c.measure.1=mass (a.contents++b.contents++c.contents);rw [ia,ib,ic,mass_append,mass_append]

private def editList (insert : Bool) (pivot : ℕ) : List Gap → List Gap
  | []=>[]
  | g::gs=>if pivot< g.delta then shiftGap insert g::gs else g::editList insert (pivot-g.delta) gs

private theorem edit_parts (insert : Bool) (a b : List Gap) (p : ℕ) :
    editList insert p (a++b)=if p< mass a then editList insert p a++b else a++editList insert (p-mass a) b := by
  induction a generalizing p with
  | nil => simp [mass]
  | cons g gs ih =>
    by_cases crossed : p< g.delta
    · have h : p< g.delta+mass gs := by omega
      simp [editList,mass_cons,crossed,h]
    · have form : (p< g.delta+mass gs) ↔ (p-g.delta< mass gs) := by omega
      have off : p-g.delta-mass gs=p-(g.delta+mass gs) := by omega
      simp only [List.cons_append,editList,if_neg crossed,mass_cons,ih,form,off]
      split <;> simp

private theorem shifted (h : ℕ) (t : Node) (g : Good operations h t) (ins : Bool) (p : ℕ) :
    let z:=shiftTree ins p t
    Good operations h z.1 ∧ z.1.contents=editList ins p t.contents ∧ z.2=h+1 := by
  induction g generalizing p with
  | leaf x =>
    simp only [tip,shiftTree,Tree.contents,editList]
    by_cases ok : p< x.delta
    · simp only [if_pos ok];exact ⟨Good.leaf _,by trivial,by trivial⟩
    · simp only [if_neg ok];exact ⟨Good.leaf _,by trivial,by trivial⟩
  | @two h a b ga gb ia ib =>
    have ma:=measure_sum h a ga
    simp only [pair,shiftTree,Tree.contents,edit_parts,ma]
    by_cases hit : p< mass a.contents
    · obtain ⟨g,e,c⟩:=ia p
      simp only [if_pos hit]
      exact ⟨Good.two g gb,by simp [Tree.contents,e],by omega⟩
    · obtain ⟨g,e,c⟩:=ib (p-mass a.contents)
      simp only [if_neg hit]
      exact ⟨Good.two ga g,by simp [Tree.contents,e],by omega⟩
  | @three h a b c ga gb gc ia ib ic =>
    have ma:=measure_sum h a ga
    have mb:=measure_sum h b gb
    simp only [triple,shiftTree,Tree.contents,edit_parts,mass_append,ma,mb]
    by_cases left : p< mass a.contents
    · have pair : p< mass a.contents+mass b.contents := by omega
      obtain ⟨g,e,cost⟩:=ia p
      simp only [if_pos left,if_pos pair]
      exact ⟨Good.three g gb gc,by simp [Tree.contents,e],by omega⟩
    · by_cases mid : p< mass a.contents+mass b.contents
      · obtain ⟨g,e,cost⟩:=ib (p-mass a.contents)
        simp only [if_neg left,if_pos mid]
        exact ⟨Good.three ga g gc,by simp [Tree.contents,e],by omega⟩
      · obtain ⟨g,e,cost⟩:=ic (p-(mass a.contents+mass b.contents))
        simp only [if_neg left,if_neg mid]
        exact ⟨Good.three ga gb g,by simp [Tree.contents,e],by omega⟩

private theorem translate_tail (ins : Bool) (p : ℕ) (gs : List Gap) (off : ℕ) (cut : p< off) :
    (observed off gs).map (fun d=>(FrozenAnchorCoordinates.translate ins p d.1,d.2))=observed (FrozenAnchorCoordinates.translate ins p off) gs := by
  induction gs generalizing off with
  | nil=>rfl
  | cons g gs ih =>
    have hi : p< off+g.delta := by omega
    simp only [observed,List.map_cons,ih (off+g.delta) hi]
    have eq : FrozenAnchorCoordinates.translate ins p (off+g.delta)=FrozenAnchorCoordinates.translate ins p off+g.delta := by
      cases ins <;> simp [FrozenAnchorCoordinates.translate,cut,hi] <;> omega
    rw [eq]

private theorem edit_positions (ins : Bool) (gs : List Gap) (off p : ℕ) :
    observed off (editList ins p gs)=(observed off gs).map (fun d=>(FrozenAnchorCoordinates.translate ins (off+p) d.1,d.2)) := by
  induction gs generalizing p off with
  | nil=>rfl
  | cons g gs ih =>
    by_cases crossed : p< g.delta
    · have H : off+p< off+g.delta := by omega
      have middle : off+(shiftGap ins g).delta=FrozenAnchorCoordinates.translate ins (off+p) (off+g.delta) := by
        cases ins <;> simp [shiftGap,FrozenAnchorCoordinates.translate,H] <;> omega
      rw [editList,if_pos crossed]
      simp only [observed,List.map_cons,translate_tail ins (off+p) gs (off+g.delta) H,middle]
      rfl
    · have H : ¬off+p< off+g.delta := by omega
      rw [editList,if_neg crossed]
      simp only [observed,List.map_cons,ih]
      have eq : off+g.delta+(p-g.delta)=off+p := by omega
      rw [eq]
      simp [FrozenAnchorCoordinates.translate,H]

private theorem ordinal (h : ℕ) (t : Node) (good : Good operations h t) (off rank : ℕ) (valid : rank< t.count) :
    (readTree off rank t).1=(observed off t.contents)[rank]'(by rw [observed_length,←(cache good).2.1];exact valid) ∧
    (readTree off rank t).2=h+1 := by
  induction good generalizing off rank with
  | leaf g =>
    have zero : rank=0 := by change rank<1 at valid;omega
    simp [zero,readTree,tip,Tree.contents,observed]
  | @two h a b ga gb ia ib =>
    change rank< a.count+b.count at valid
    have ca : a.count=a.contents.length := (cache ga).2.1
    have ma:=measure_sum h a ga
    have l : (observed off a.contents).length=a.count := by rw [observed_length,ca]
    simp only [pair,readTree,Tree.contents,observed_append,ma]
    by_cases small : rank< a.count
    · have h : rank<(observed off a.contents).length := by omega
      rw [if_pos small,List.getElem_append_left h]
      obtain ⟨eq,c⟩:=ia off rank small
      simp [eq,c]
    · have h : (observed off a.contents).length≤ rank := by omega
      rw [if_neg small,List.getElem_append_right h]
      obtain ⟨eq,c⟩:=ib (off+mass a.contents) (rank-a.count) (by omega)
      simp [eq,c,l]
  | @three h a b c ga gb gc ia ib ic =>
    change rank< a.count+b.count+c.count at valid
    have ca : a.count=a.contents.length := (cache ga).2.1
    have cb : b.count=b.contents.length := (cache gb).2.1
    have ma:=measure_sum h a ga
    have mb:=measure_sum h b gb
    have la : (observed off a.contents).length=a.count := by rw [observed_length,ca]
    have lb : (observed (off+mass a.contents) b.contents).length=b.count := by rw [observed_length,cb]
    simp only [triple,readTree,Tree.contents,List.append_assoc,observed_append,ma,mb]
    by_cases small : rank< a.count
    · have h : rank<(observed off a.contents).length := by omega
      rw [if_pos small,List.getElem_append_left h]
      obtain ⟨eq,c⟩:=ia off rank small;simp [eq,c]
    · have h : (observed off a.contents).length≤ rank := by omega
      rw [if_neg small,List.getElem_append_right h]
      by_cases mid : rank< a.count+b.count
      · have hb : rank-(observed off a.contents).length<(observed (off+mass a.contents) b.contents).length := by omega
        rw [if_pos mid,List.getElem_append_left hb]
        obtain ⟨eq,c⟩:=ib (off+mass a.contents) (rank-a.count) (by omega);simp [eq,c,la]
      · have hb : (observed (off+mass a.contents) b.contents).length≤ rank-(observed off a.contents).length := by omega
        rw [if_neg mid,List.getElem_append_right hb]
        obtain ⟨eq,cost⟩:=ic (off+mass a.contents+mass b.contents) (rank-(a.count+b.count)) (by omega)
        simp only [eq,cost,la,lb,Nat.sub_sub,true_and]

private theorem shift_ok (s : Store) (ok : Sound operations s) (ins : Bool) (p : ℕ) :
    let t:=shift s ins p
    Sound operations t.1 ∧ levels t.1=levels s ∧
    observed 0 (flatten t.1)=(observed 0 (flatten s)).map (fun d=>(FrozenAnchorCoordinates.translate ins p d.1,d.2)) ∧ t.2≤ levels s+1 := by
  cases s with
  | none => simp [shift,Sound,levels,flatten,observed]
  | some t =>
    obtain ⟨g,e,c⟩:=shifted t.height t (ok t rfl) ins p
    have h:=(cache g).1
    dsimp only [shift]
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha;obtain rfl:=Option.mem_some_iff.mp ha;rw [h];exact g
    · simpa only [levels,Option.map_some,Option.getD_some] using h
    · simp [flatten,e,edit_positions]
    · simpa only [levels,Option.map_some,Option.getD_some] using c.le

private theorem shifts_ok (s : Store) (ok : Sound operations s) (edits : List (Bool×ℕ)) :
    let t:=shifts s edits
    Sound operations t.1 ∧ levels t.1=levels s ∧
    observed 0 (flatten t.1)=(observed 0 (flatten s)).map (fun d=>(moved edits d.1,d.2)) ∧ t.2≤ edits.length*(levels s+1) := by
  induction edits generalizing s with
  | nil=>simp [shifts,moved,ok]
  | cons ed es ih =>
    obtain ⟨ins,p⟩:=ed
    let x:=shift s ins p
    have ⟨good,h,layout,c⟩:=shift_ok s ok ins p
    change Sound operations x.1 at good
    change levels x.1=levels s at h
    change observed 0 (flatten x.1)=_ at layout
    change x.2≤_ at c
    obtain ⟨good',h',layout',cost⟩:=ih x.1 good
    refine ⟨good',h'.trans h,?_,?_⟩
    · change observed 0 (flatten (shifts x.1 es).1)=_
      rw [layout',layout,List.map_map];rfl
    · change x.2+(shifts x.1 es).2≤(es.length+1)*(levels s+1)
      rw [h] at cost
      rw [Nat.add_mul,one_mul];omega

private theorem decode_gaps (xs : List (ℕ×Bool)) (off : ℕ) (sorted : xs.Pairwise (fun a b=>a.1≤ b.1))
    (base : ∀ a∈xs,off≤ a.1) : observed off (distances off xs)=xs := by
  induction xs generalizing off with
  | nil=>rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩:=x
    have le:=base (a,b) (by simp)
    obtain ⟨head,sort⟩:=List.pairwise_cons.mp sorted
    simp only [distances,observed,show off+(a-off)=a by omega]
    rw [ih a sort head]

theorem solution (s : Store) (ok : Sound operations s) (xs : List (ℕ×Bool))
    (sorted : xs.Pairwise (fun a b=>a.1≤ b.1)) (source : flatten s=distances 0 xs) (edits : List (Bool×ℕ)) :
    let z:=shifts s edits
    Sound operations z.1 ∧ levels z.1=levels s ∧
    observed 0 (flatten z.1)=xs.map (fun d=>(moved edits d.1,d.2)) ∧
    z.2≤ edits.length*(levels s+1) ∧ levels s≤ Nat.clog 2 (xs.length+1) ∧
    ∀ q (valid : q< xs.length), (read z.1 q).1=(moved edits xs[q].1,xs[q].2) ∧ (read z.1 q).2=levels s+1 := by
  intro z
  obtain ⟨good,h,layout,cost⟩:=shifts_ok s ok edits
  have original : observed 0 (flatten s)=xs := by rw [source,decode_gaps xs 0 sorted (by simp)]
  rw [original] at layout
  change Sound operations z.1 at good
  change levels z.1=levels s at h
  change observed 0 (flatten z.1)=_ at layout
  have size := congrArg List.length original
  rw [observed_length] at size
  refine ⟨good,h,layout,cost,?_,?_⟩
  · cases s with
    | none => simp [levels]
    | some t =>
      have data:=cache (ok t rfl)
      simp [flatten] at size
      change t.height≤_
      by_contra! contra
      have gt:=Nat.pow_lt_pow_right (by decide : 1<2) contra
      have le:=Nat.le_pow_clog (by decide : 1<2) (xs.length+1)
      omega
  · intro q valid
    cases eq : z.1 with
    | none =>
      have contra:=congrArg List.length layout
      rw [eq] at contra
      simp [flatten,observed] at contra
      omega
    | some t =>
      have g:=good t eq
      rw [eq] at h layout
      simp [flatten] at layout
      have gcount:=(cache g).2.1
      have length:=congrArg List.length layout
      simp only [observed_length,List.length_map] at length
      obtain ⟨item,time⟩:=ordinal t.height t g 0 q (by omega)
      have index : q < (observed 0 t.contents).length := by rw [observed_length];omega
      have evt := congrArg (fun ys : List (ℕ×Bool)=>ys[q]?) layout
      simp only [List.getElem?_eq_getElem index,List.getElem?_map,List.getElem?_eq_getElem valid,Option.map_some,Option.some.injEq] at evt
      change t.height=levels s at h
      exact ⟨item.trans evt,time.trans (congrArg (·+1) h)⟩
