-- Prove2me | Definitions.hex_b7.hex_c5.Def_B66P0302Tables
-- name    : B66P0302Tables
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T07:25:33.175477+00:00
-- url     : https://prove2.me/theorems/b7c5a46e-c72d-5ffc-8c9e-44433f54a59f
-- title:
--   Exact tables for zero-sum four-point rows
-- statement:
--   Compiles four-point row conditions and proves that tabulated row lookup preserves the parity-span computation.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_af.hex_a1.Def_B66P0302Normalization
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

theorem uniform_support_false (xs : List RawPoint) (l : ℕ)
    (L : ∀ p∈xs,p.2=l) : crossRepairs xs=false := by
  have allowed (i : ℕ) : allows (some l) (rawPointAt xs i)=true := by
    unfold rawPointAt
    cases E : (rawBase++xs)[i]? with
    | none => rfl
    | some p =>
      rcases List.mem_append.1 (List.mem_of_getElem? E) with B|X
      · have z : p.2=0 := by simp [rawBase] at B; rcases B with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
        simp [allows,z]
      · simp [allows,L p X]
  have R : repairs xs (some l)=repairs xs none := by
    unfold repairs rawRows
    congr 3
    apply List.filter_congr
    intro t _
    obtain ⟨i,j,k,z⟩ := t
    simp only [allInLayer,allowed,Bool.and_true]
    simp [allows]
  cases xs with
  | nil => decide
  | cons p tail =>
    unfold crossRepairs
    cases E : repairs (p::tail) none with
    | false => rfl
    | true =>
      have S : hasSingleLayerRepair (p::tail)=true := by
        unfold hasSingleLayerRepair
        exact List.any_eq_true.2 ⟨p,List.mem_cons_self ..,by rw [L p (List.mem_cons_self ..),R,E]⟩
      rw [S]
      rfl

def uniformLabel (p : Pattern) : Bool :=
  match p.2 with
  | [] => true
  | (l,_)::tl => tl.all (fun a=>a.1==l)

theorem uniform_payload (p : Pattern) (U : uniformLabel p=true) (xs : List RawPoint)
    (H : xs∈payload p.2) : crossRepairs xs=false := by
  obtain ⟨r,x⟩ := p
  cases x with
  | nil =>
    have E : xs=[] := by simpa [payload] using H
    subst xs
    decide
  | cons h t =>
    obtain ⟨l,f⟩ := h
    have U' : t.all (fun a=>a.1==l)=true := U
    apply uniform_support_false xs l
    intro p P
    have M : p.2∈xs.map Prod.snd := List.mem_map.2 ⟨p,P,rfl⟩
    rw [payload_labels (⟨l,f⟩::t) xs H] at M
    rcases List.mem_cons.1 M with e|e
    · exact e
    · obtain ⟨a,A,eq⟩ := List.mem_map.1 e
      exact eq.symm.trans (beq_iff_eq.1 (List.all_eq_true.1 U' a A))

def smallCheck (p : Pattern) : Bool :=
  if uniformLabel p then true else
    let proto := p.2.map (fun (l,_)=>((0:ℕ),l))
    let main := readyQuads proto none
    let single := (proto.map Prod.snd).map (fun l=>readyQuads proto (some l))
    (payload p.2).all (fun xs=> !decide xs.Nodup || !(crossWith proto main single xs))

theorem smallCheck_sound (p : Pattern) (C : smallCheck p=true) (xs : List RawPoint)
    (X : xs∈payload p.2) (D : xs.Nodup) : crossRepairs xs=false := by
  by_cases h : uniformLabel p=true
  · exact uniform_payload p h xs X
  · simp only [smallCheck,if_neg h] at C
    have G := List.all_eq_true.1 C xs X
    have F : xs.map Prod.snd=((p.2.map fun (l,_)=>((0:ℕ),l)).map Prod.snd) := by
      rw [payload_labels p.2 xs X,List.map_map]
      rfl
    simpa only [decide_eq_true D,Bool.not_true,Bool.false_or,crossWith_correct _ xs F,Bool.not_eq_true'] using G

theorem checked_short (n : Fin 5) : (patterns n.val).all smallCheck=true := by
  fin_cases n <;> decide +kernel

/-- No support of fewer than five distinct exterior points repairs the
six-point relation without already repairing it inside a single layer. -/
theorem no_short_cross_repair (xs : List RawPoint) (ext : ∀ p∈xs,p.1<16 ∧ 0<p.2)
    (D : xs.Nodup) (S : xs.length<5) : crossRepairs xs=false := by
  obtain ⟨r,F,ys,N,H⟩ := normalize_list xs ext
  have W := (normalized_bounded N).2
  have ysD : ys.Nodup := List.Nodup.of_map F.decode (H.symm ▸ D)
  have len : ys.length<5 := by rw [←H,List.length_map] at S; exact S
  obtain ⟨p,P,X⟩ := normalized_pattern N
  have C := List.all_eq_true.1 (checked_short ⟨ys.length,len⟩) (r,p) P
  rw [←H,crossRepairs_normalized F ys (fun p h=>(W p h).2.2)]
  exact smallCheck_sound (r,p) C ys X ysD

/-- An explicit five-point witness, whose labels already fit in any
quotient of dimension at least two. -/
theorem reference_cross_repair : crossRepairs [(0,1),(1,1),(0,2),(6,2),(8,3)]=true := by decide +kernel

end P0302

namespace P0302

theorem uniform_shape_false (xs : List RawPoint) (l : ℕ) (L : ∀ p∈xs,p.2=l) :
    goodSupportShape xs=false := by
  cases xs with
  | nil => rfl
  | cons p ts =>
    have pL : p.2=l := L p (List.mem_cons_self ..)
    have E : ((p::ts).map Prod.snd).eraseDups=[l] := by
      rw [List.map_cons,List.eraseDups_cons,pL]
      have F : ((ts.map Prod.snd).filter (fun b=> !(b==l)))=[] := by
        apply List.filter_eq_nil_iff.2
        intro x M
        obtain ⟨v,V,rfl⟩ := List.mem_map.1 M
        simp [L v (List.mem_cons_of_mem _ V)]
      rw [F]
      rfl
    unfold goodSupportShape layerGroups
    rw [E]
    simp only [List.map_cons,List.map_nil]
    generalize List.filter (fun p : RawPoint => p.2==l) (p::ts) = g
    by_cases a : (g.length==2)=true <;> by_cases b : (g.length==1)=true <;>
      simp only [List.filter_cons,List.filter_nil,a,b,if_pos,if_neg] <;> rfl

theorem uniform_payload_shape (p : Pattern) (U : uniformLabel p=true) (xs : List RawPoint)
    (H : xs∈payload p.2) : goodSupportShape xs=false := by
  obtain ⟨r,x⟩ := p
  cases x with
  | nil =>
    have E : xs=[] := by simpa [payload] using H
    subst xs
    rfl
  | cons h t =>
    obtain ⟨l,f⟩ := h
    have U' : t.all (fun a=>a.1==l)=true := U
    apply uniform_shape_false xs l
    intro p P
    have M : p.2∈xs.map Prod.snd := List.mem_map.2 ⟨p,P,rfl⟩
    rw [payload_labels (⟨l,f⟩::t) xs H] at M
    rcases List.mem_cons.1 M with e|e
    · exact e
    · obtain ⟨a,A,eq⟩ := List.mem_map.1 e
      exact eq.symm.trans (beq_iff_eq.1 (List.all_eq_true.1 U' a A))

end P0302

namespace P0302

abbrev OffsetRow := ℕ × List ℕ × ℕ
abbrev UseSchedule := List OffsetRow × List (List OffsetRow)

def constantOffsets : List ℕ := [0,1,2,4,8,15]

def rowInput (q : Quad) : List ℕ := [q.1,q.2.1,q.2.2.1,q.2.2.2]

def fixedSum (q : Quad) : ℕ :=
  ((rowInput q).map fun j=>constantOffsets[j]?.getD 0).foldr (·^^^·) 0

def variableSlots (p : Pattern) (q : Quad) : List ℕ :=
  ((rowInput q).filter (fun j=>6≤j && !((p.2[j-6]?).getD (0,true)).2)).map (·-6)

def compileRow (p : Pattern) (q : Quad) : OffsetRow := (fixedSum q,variableSlots p q,quadMask q)

def protoLabels (p : Pattern) : List RawPoint := p.2.map (fun (l,_)=>((0:ℕ),l))

def compileSchedules (p : Pattern) : UseSchedule :=
  let proto := protoLabels p
  ((readyQuads proto none).map (compileRow p),
   (proto.map Prod.snd).eraseDups.map (fun l=>(readyQuads proto (some l)).map (compileRow p)))

theorem payload_fixed (p : List (ℕ×Bool)) (xs : List RawPoint) (H : xs∈payload p) (i : ℕ)
    (F : ((p[i]?).getD (0,true)).2=true) : (((xs[i]?).getD (0,0)).1)=0 := by
  induction p generalizing xs i with
  | nil =>
    have E : xs=[] := by simpa [payload] using H
    simp [E]
  | cons head tail ih =>
    rcases head with ⟨l,b⟩
    cases b
    · obtain ⟨ys,MS,MY⟩ := List.mem_flatMap.1 H
      obtain ⟨a,_,rfl⟩ := List.mem_map.1 MY
      cases i with
      | zero => simp at F
      | succ n => exact ih ys MS n F
    · obtain ⟨ys,S,rfl⟩ := List.mem_map.1 H
      cases i with
      | zero => rfl
      | succ n => exact ih ys S n F

theorem raw_base_lookup (xs : List RawPoint) (i : ℕ) :
    (rawPointAt xs i).1 = constantOffsets[i]?.getD 0 ^^^
      (if 6≤i then ((xs[i-6]?).getD (0,0)).1 else 0) := by
  by_cases j : i<6
  · rw [if_neg (by omega),Nat.xor_zero]
    interval_cases i <;> rfl
  · have J : 6≤i := by omega
    have N : constantOffsets[i]? = none := List.getElem?_eq_none (show constantOffsets.length≤i from J)
    have L : rawBase.length=6 := rfl
    unfold rawPointAt
    rw [List.getElem?_append_right (L.symm ▸ J),L,N,if_pos J,Option.getD_none,Nat.zero_xor]

def atOffset (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

def matchesRow (xs : List ℕ) (r : OffsetRow) : Bool :=
  (r.2.1.map (atOffset xs)).foldr (·^^^·) 0 == r.1

theorem atOffset_map (xs : List RawPoint) (i : ℕ) :
    atOffset (xs.map Prod.fst) i=(xs[i]?.getD (0,0)).1 := by
  unfold atOffset
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

theorem compiled_term (p : Pattern) (xs : List RawPoint) (X : xs∈payload p.2) (i : ℕ) :
    (rawPointAt xs i).1 = constantOffsets[i]?.getD 0 ^^^
      (if 6≤i && !((p.2[i-6]?).getD (0,true)).2 then atOffset (xs.map Prod.fst) (i-6) else 0) := by
  rw [raw_base_lookup,atOffset_map]
  by_cases I : 6≤i
  · cases L : ((p.2[i-6]?).getD (0,true)).2
    · simp [I,L]
    · simp [I,L,payload_fixed p.2 xs X _ L]
  · simp [I]

theorem separateSums (p : Pattern) (xs : List ℕ) (is : List ℕ) :
    ((is.map fun j =>constantOffsets[j]?.getD 0 ^^^
        (if 6≤j && !((p.2[j-6]?).getD (0,true)).2 then atOffset xs (j-6) else 0)).foldr (·^^^·) 0) =
      ((is.map fun j => constantOffsets[j]?.getD 0).foldr (·^^^·) 0) ^^^
      ((((is.filter (fun j=>6≤j && !((p.2[j-6]?).getD (0,true)).2)).map (·-6)).map (atOffset xs)).foldr (·^^^·) 0) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.foldr_cons,ih,List.filter_cons]
    split <;> simp only [List.map_cons,List.foldr_cons,Nat.xor_zero] <;> ac_rfl

theorem compiled_row (p : Pattern) (xs : List RawPoint) (X : xs∈payload p.2) (q : Quad) :
    ((quadSum (rawPointAt xs) q).1==0)=matchesRow (xs.map Prod.fst) (compileRow p q) := by
  have E : (quadSum (rawPointAt xs) q).1=((rowInput q).map (fun j=>(rawPointAt xs j).1)).foldr (·^^^·) 0 := by
    obtain ⟨i,j,k,l⟩ := q
    simp only [quadSum,pointXor,rowInput,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Nat.xor_zero]
    ac_rfl
  rw [E,show ((rowInput q).map (fun j=>(rawPointAt xs j).1)) = _ from List.map_congr_left (fun i _=>compiled_term p xs X i),separateSums]
  apply Bool.eq_iff_iff.2
  change (_ == _) = true ↔ (_ == _) = true
  simp only [beq_iff_eq,matchesRow,compileRow,fixedSum,variableSlots]
  generalize ((rowInput q).map (fun j=>constantOffsets[j]?.getD 0)).foldr (·^^^·) 0 = a
  generalize (List.map (atOffset (xs.map Prod.fst)) (List.map (·-6)
    (List.filter (fun j=>6≤j && !((p.2[j-6]?).getD (0,true)).2) (rowInput q)))).foldr (·^^^·) 0 = b
  constructor
  · intro Z
    have H := congrArg (a^^^·) Z
    simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using H
  · rintro rfl
    exact Nat.xor_self _

def useSchedule (xs : List ℕ) (s : List OffsetRow) : Bool :=
  (subsetParities ((s.filter (matchesRow xs)).map (fun r=>r.2.2))).contains 63

theorem useSchedule_eq (p : Pattern) (xs : List RawPoint) (X : xs∈payload p.2) (s : List Quad) :
    useSchedule (xs.map Prod.fst) (s.map (compileRow p))=usingQuads xs s := by
  unfold useSchedule usingQuads
  rw [List.filter_map,List.map_map]
  congr 3
  apply List.filter_congr
  intro q _
  exact (compiled_row p xs X q).symm

def fastCross (xs : List RawPoint) (s : UseSchedule) : Bool :=
  let offs := xs.map Prod.fst
  useSchedule offs s.1 && !(s.2.any (useSchedule offs))

theorem fastCross_eq (p : Pattern) (xs : List RawPoint) (X : xs∈payload p.2) :
    fastCross xs (compileSchedules p)=crossRepairs xs := by
  have E : xs.map Prod.snd=(protoLabels p).map Prod.snd := by
    rw [payload_labels p.2 xs X,protoLabels,List.map_map]
    rfl
  simp only [fastCross,compileSchedules,useSchedule_eq p xs X,List.any_map,Function.comp_def]
  rw [←crossWith_correct (protoLabels p) xs E]
  simp only [crossWith,List.any_map,Function.comp_def]
  congr 1
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true,List.mem_eraseDups]
  constructor
  · rintro ⟨l,L,R⟩
    obtain ⟨v,V,rfl⟩ := List.mem_map.1 L
    exact ⟨v,V,R⟩
  · rintro ⟨v,V,R⟩
    exact ⟨v.2,List.mem_map.2 ⟨v,V,rfl⟩,R⟩

def scheduledCheck (p : Pattern) (s : UseSchedule) : Bool :=
  if uniformLabel p then true else
    (payload p.2).all fun xs=> !decide xs.Nodup || (fastCross xs s == goodSupportShape xs)

theorem scheduledCheck_valid (p : Pattern) (s : UseSchedule) (E : s=compileSchedules p)
    (C : scheduledCheck p s=true) (xs : List RawPoint) (H : xs∈payload p.2) (D : xs.Nodup) :
    crossRepairs xs=goodSupportShape xs := by
  by_cases U : uniformLabel p=true
  · rw [uniform_payload p U xs H,uniform_payload_shape p U xs H]
  · have K := List.all_eq_true.1 (by simpa only [scheduledCheck,if_neg U] using C) xs H
    simpa only [E,decide_eq_true D,Bool.not_true,Bool.false_or,beq_iff_eq,fastCross_eq p xs H] using K

end P0302

namespace P0302

theorem xor_closed (rs : List ℕ) {x y : ℕ} (X : x∈subsetParities rs) (Y : y∈subsetParities rs) :
    x^^^y∈subsetParities rs := by
  induction rs generalizing x y with
  | nil => simp [subsetParities] at *; simp [X,Y]
  | cons a tail ih =>
    simp only [subsetParities,List.mem_append,List.mem_map] at X Y ⊢
    rcases X with X|⟨u,U,rfl⟩ <;> rcases Y with Y|⟨v,V,rfl⟩
    · exact Or.inl (ih X Y)
    · exact Or.inr ⟨x^^^v,ih X V,by ac_rfl⟩
    · exact Or.inr ⟨u^^^y,ih U Y,by ac_rfl⟩
    · have E : (u^^^a)^^^(v^^^a)=(u^^^v)^^^(a^^^a) := by ac_rfl
      rw [E,Nat.xor_self,Nat.xor_zero]
      exact Or.inl (ih U V)

theorem span_has_zero (rs : List ℕ) : 0∈subsetParities rs := by
  induction rs with
  | nil => simp [subsetParities]
  | cons a rs IH => exact List.mem_append_left _ IH

theorem span_has_row (rs : List ℕ) {r : ℕ} (H : r∈rs) : r∈subsetParities rs := by
  induction rs with
  | nil => simp at H
  | cons a rs IH =>
    rcases List.mem_cons.1 H with rfl|H
    · apply List.mem_append_right
      exact List.mem_map.2 ⟨0,span_has_zero rs,Nat.zero_xor _⟩
    · exact List.mem_append_left _ (IH H)

theorem span_mono (rs ss : List ℕ) (H : ∀ r∈rs,r∈ss) {x : ℕ} (X : x∈subsetParities rs) :
    x∈subsetParities ss := by
  induction rs generalizing x with
  | nil =>
    have E : x=0 := by simpa [subsetParities] using X
    rw [E]
    exact span_has_zero ss
  | cons a rs ih =>
    have I : ∀ r∈rs,r∈ss := fun r R=>H r (List.mem_cons_of_mem _ R)
    simp only [subsetParities,List.mem_append,List.mem_map] at X
    rcases X with X|⟨u,U,rfl⟩
    · exact ih I X
    · exact xor_closed ss (ih I U) (span_has_row ss (H a (List.mem_cons_self ..)))

abbrev OffsetTable := List ℕ × (List (List ℕ))
abbrev TableSchedule := List OffsetTable × List (List OffsetTable)

def tabulateRows (rs : List OffsetRow) : List OffsetTable :=
  (rs.map (fun r => r.2.1)).eraseDups.map fun slots =>
    (slots,(List.range 16).map fun n=>((rs.filter (fun r=>r.2.1==slots && r.1==n)).map (fun r=>r.2.2)))

def tabulateSchedule (s : UseSchedule) : TableSchedule :=
  (tabulateRows s.1,s.2.map tabulateRows)

def slotSum (xs : List ℕ) (slots : List ℕ) : ℕ := (slots.map (atOffset xs)).foldr (·^^^·) 0

def lookupTables (xs : List ℕ) (s : List OffsetTable) : List ℕ :=
  s.flatMap fun (slots,t)=>t[slotSum xs slots]?.getD []

theorem all_offsets_bounded (p : List (ℕ×Bool)) (xs : List RawPoint) (H : xs∈payload p) :
    ∀ v∈xs,v.1<16 := by
  induction p generalizing xs with
  | nil => simp [payload] at H; simp [H]
  | cons c p ih =>
    obtain ⟨u,v⟩ := c
    cases v
    · obtain ⟨ys,Y,V⟩ := List.mem_flatMap.1 H
      obtain ⟨n,N,rfl⟩ := List.mem_map.1 V
      intro v V
      rcases List.mem_cons.1 V with rfl|V
      · exact List.mem_range.1 N
      · exact ih ys Y v V
    · obtain ⟨ys,Y,rfl⟩ := List.mem_map.1 H
      intro v V
      rcases List.mem_cons.1 V with rfl|V
      · simp
      · exact ih ys Y v V

theorem atOffset_lt (xs : List ℕ) (X : ∀ i∈xs,i<16) (i : ℕ) : atOffset xs i<16 := by
  unfold atOffset
  cases E : xs[i]? with
  | none => decide
  | some x => exact X x (List.mem_of_getElem? E)

theorem slotSum_lt (xs : List ℕ) (X : ∀ i∈xs,i<16) (is : List ℕ) : slotSum xs is<16 := by
  induction is with
  | nil => simp [slotSum]
  | cons j is IH =>
    exact Nat.xor_lt_two_pow (n:=4) (atOffset_lt xs X j) IH

theorem tables_have_rows (xs : List ℕ) (X : ∀ i∈xs,i<16) (s : List OffsetRow) (r : ℕ) :
    r∈lookupTables xs (tabulateRows s) ↔ r∈(s.filter (matchesRow xs)).map (fun q=>q.2.2) := by
  unfold lookupTables tabulateRows
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨q,Q,H⟩
    obtain ⟨is,I,rfl⟩ := List.mem_map.1 Q
    simp only [List.getElem?_map,List.getElem?_range,slotSum_lt xs X is,if_pos,Option.map_some,Option.getD_some] at H
    obtain ⟨w,W,rfl⟩ := List.mem_map.1 H
    obtain ⟨A,B⟩ := List.mem_filter.1 W
    simp only [Bool.and_eq_true,beq_iff_eq] at B
    exact List.mem_map.2 ⟨w,List.mem_filter.2 ⟨A,beq_iff_eq.2 (B.1.symm ▸ B.2.symm)⟩,rfl⟩
  · intro H
    obtain ⟨w,W,rfl⟩ := List.mem_map.1 H
    obtain ⟨A,B⟩ := List.mem_filter.1 W
    let is := w.2.1
    have J : is∈(s.map (fun r=>r.2.1)).eraseDups := List.mem_eraseDups.2 (List.mem_map.2 ⟨w,A,rfl⟩)
    refine ⟨_,List.mem_map.2 ⟨is,J,rfl⟩,?_⟩
    simp only [List.getElem?_map,List.getElem?_range,slotSum_lt xs X is,if_pos,Option.map_some,Option.getD_some]
    exact List.mem_map.2 ⟨w,List.mem_filter.2 ⟨A,Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl,beq_iff_eq.2 (beq_iff_eq.1 B).symm⟩⟩,rfl⟩

def tableRepairs (xs : List ℕ) (s : List OffsetTable) : Bool :=
  (subsetParities (lookupTables xs s)).contains 63

theorem tbl_repairs_eq (xs : List ℕ) (X : ∀ i∈xs,i<16) (s : List OffsetRow) :
    tableRepairs xs (tabulateRows s)=useSchedule xs s := by
  apply Bool.eq_iff_iff.2
  simp only [tableRepairs,useSchedule,List.contains_iff_mem]
  exact ⟨span_mono _ _ (fun r=>(tables_have_rows xs X s r).1),
    span_mono _ _ (fun r=>(tables_have_rows xs X s r).2)⟩

def tableCross (xs : List RawPoint) (s : TableSchedule) : Bool :=
  let offs := xs.map Prod.fst
  tableRepairs offs s.1 && !(s.2.any (tableRepairs offs))

theorem tbl_cross_eq (p : Pattern) (xs : List RawPoint) (H : xs∈payload p.2) :
    tableCross xs (tabulateSchedule (compileSchedules p))=crossRepairs xs := by
  have X (i : ℕ) (I : i∈xs.map Prod.fst) : i<16 := by
    obtain ⟨v,V,rfl⟩ := List.mem_map.1 I
    exact all_offsets_bounded p.2 xs H v V
  rw [←fastCross_eq p xs H]
  simp only [tableCross,tabulateSchedule,tbl_repairs_eq _ X,List.any_map,Function.comp_def,fastCross]

def tableCheck (p : Pattern) (s : TableSchedule) : Bool :=
  if uniformLabel p then true else
    (payload p.2).all fun xs=> !decide xs.Nodup || (tableCross xs s == goodSupportShape xs)

theorem tableCheck_valid (p : Pattern) (s : TableSchedule) (E : s=tabulateSchedule (compileSchedules p))
    (C : tableCheck p s=true) (xs : List RawPoint) (H : xs∈payload p.2) (D : xs.Nodup) :
    crossRepairs xs=goodSupportShape xs := by
  by_cases U : uniformLabel p=true
  · rw [uniform_payload p U xs H,uniform_payload_shape p U xs H]
  · have K := List.all_eq_true.1 (by simpa only [tableCheck,if_neg U] using C) xs H
    simpa only [E,decide_eq_true D,Bool.not_true,Bool.false_or,beq_iff_eq,tbl_cross_eq p xs H] using K

end P0302


