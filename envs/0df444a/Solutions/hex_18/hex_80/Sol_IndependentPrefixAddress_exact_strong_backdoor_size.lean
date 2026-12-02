-- Prove2me | solution 1 for IndependentPrefixAddress.exact_strong_backdoor_size
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T16:03:22.000872+00:00
-- url     : https://prove2.me/submissions/8cff6f84-cd5d-4c51-a6b8-0b860a068c25

import Definitions.hex_77.hex_ea.Def_IndependentPrefixUP
import Theorems.hex_06.hex_38.Thm_GuardedSharedAddress_strong_iff_gate_test
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
namespace IndependentGuardedLeaves
open GuardedUPBackdoors
variable {g d m : Nat}
private theorem opposite {V : Type} {a : V→Bool} {p : Lit V} (h : Holds a p) : ¬Holds a (neg p) := by
  rcases p with ⟨x,b⟩;cases b <;> simp_all [Holds,neg]
structure IsolationTable (S : Address g d m) where
  a : Fin m → Fin g → Bool
  valid : ∀ i, ∀ c ∈ S.gates, ∃ l ∈ c, Holds (a i) l
  unique : ∀ i j, a i (S.leaf j)=decide (j=i)

def SameCode {S : Address g d m} (M : IsolationTable S) (G : Finset (Fin g)) (u v : Fin m) := ∀ x ∈ G, M.a u x=M.a v x
def Light (S : Address g d m) (D : Finset (Fin d)) (i : Fin m) := ∀ p∈S.block i, ¬(p.1.1∈D ∧ p.2.1∈D)
/-- The meet of the two legal gate assignments is closed under pure gate propagation. No
  implicit reverse propagation from two false children to a parent is assumed. -/
theorem no_collision (S : Address g d m) (M : IsolationTable S) (huns : UnsatBlocks S) (G D)
    (strong : Strong S G D) {u v} (hu : Light S D u) (hv : Light S D v) (eqc : SameCode M G u v) : u=v := by
  classical
  by_contra ne
  have iso:Isolates S:=fun i=>⟨M.a i,M.valid i,M.unique i⟩
  have test:=((GuardedSharedAddress.strong_iff_gate_test S iso huns G D).mp strong).2
  let b:Fin d→Bool:=fun _=>false
  let P:=GateOnly S (Seeds G (M.a u)) (Seeds D b)
  have one {i : Fin m} {c l} (hc:c∈S.gates) (h : ∀x∈c,x≠l→Holds (M.a i) (neg x)) : Holds (M.a i) l := by
    obtain ⟨x,hx,w⟩:=M.valid i c hc;by_cases e:x=l
    · exact e ▸ w
    · exact (opposite w (h x hx e)).elim
  have meet {l} (h:P l) : Holds (M.a u) l ∧ Holds (M.a v) l := by
    induction h with
    | gate seed => exact ⟨seed.2,(eqc _ seed.1).symm.trans seed.2⟩
    | @off i p hp f1 f2 =>
      have h₁ : i≠u:=fun e => hu p (e ▸ hp) ⟨f1.1,f2.1⟩
      have h₂ : i≠v:=fun e => hv p (e ▸ hp) ⟨f1.1,f2.1⟩
      simp [Holds,M.unique,h₁,h₂]
    | unit hc _ _ ih => exact ⟨one hc (fun x hx hn=>(ih x hx hn).1),one hc (fun x hx hn=>(ih x hx hn).2)⟩
  rcases test (M.a u) b with (⟨p,h,k⟩|⟨c,h,k⟩)|⟨i,act⟩
  · exact opposite (meet h).1 (meet k).1
  · obtain ⟨l,hl,ltrue⟩:=M.valid u c h;exact opposite ltrue (meet (k l hl)).1
  · obtain ⟨a₁,a₂⟩:=meet act;simp [Holds,M.unique] at a₁ a₂;exact ne (a₁.symm.trans a₂)

def Owned (S : Address g d m) (own : Fin d → Fin m) := ∀i, ∀p∈S.block i, own p.1.1=i ∧ own p.2.1=i
private theorem core_owner (S : Address g d m) (own : Fin d→Fin m) (h : Owned S own) {i x} (c : Core (S.block i) x) : own x=i := by
  have tailOwn {p q} (r : Reach (S.block i) p q) : p=q ∨ own q.1=i := by
    cases r with
    | refl => exact Or.inl rfl
    | tail _ edge => obtain ⟨t,ht,⟨_,rfl⟩|⟨_,rfl⟩⟩:=edge
                     · exact Or.inr (h i t ht).2
                     · exact Or.inr (h i t ht).1
  simpa using tailOwn c.1

theorem lower (S : Address g d m) (M : IsolationTable S) (hun : UnsatBlocks S) (own : Fin d→Fin m) (hw : Owned S own)
    (G D) (strong : Strong S G D) : m+Nat.clog 2 m ≤ G.card+D.card := by
  classical
  let bag (i : Fin m):=D.filter (fun x=>own x=i)
  let L:=Finset.univ.filter (fun i=>(bag i).card≤1)
  let nonlight:=Finset.univ.filter (fun i=>¬(bag i).card≤1)
  have iso:Isolates S:=fun i=>⟨M.a i,M.valid i,M.unique i⟩
  have hit:=((GuardedSharedAddress.strong_iff_gate_test S iso hun G D).mp strong).1
  have positive (i):1≤(bag i).card:=by obtain ⟨x,hx,h⟩:=hit i;exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,core_owner S own hw h⟩⟩
  have light {i} (h:i∈L) : Light S D i:=by
    intro p hp q;have a:=hw i p hp;have h1:=(Finset.mem_filter.mp h).2
    exact S.distinct i p hp (Finset.card_le_one.mp h1 _ (Finset.mem_filter.mpr ⟨q.1,a.1⟩) _ (Finset.mem_filter.mpr ⟨q.2,a.2⟩))
  let code : (i : ↥L)→(↥G→Bool):=fun i v=>M.a i.val v.val
  have inj:Function.Injective code:=by
    intro i j ei;apply Subtype.ext;apply no_collision S M hun G D strong (light i.property) (light j.property)
    exact fun x hx=>congrFun ei ⟨x,hx⟩
  have cl:L.card≤2^G.card:=by simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj
  have count : D.card=∑ i, (bag i).card := Finset.card_eq_sum_card_fiberwise (fun _ _=>Finset.mem_univ _)
  have parts : L.card+nonlight.card=m:=by simpa [L,nonlight] using (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i=>(bag i).card≤1))
  have spare : m+nonlight.card≤D.card:=by
    rw [count];have cost : (∑ i : Fin m, (1+(if ¬(bag i).card≤1 then 1 else 0))) ≤ ∑i, (bag i).card:=by
      apply Finset.sum_le_sum;intro i _;split <;> have h:=positive i <;>omega
    simpa [Finset.sum_add_distrib,nonlight] using cost
  have addPow (k t : Nat) : 2^k+t≤2^(k+t) := by
    induction t with
    | zero=>simp
    | succ t ih=>rw [Nat.add_succ k,pow_succ];have nonzero : 0<2^(k+t):=Nat.two_pow_pos _;omega
  have logs : Nat.clog 2 m≤G.card+nonlight.card:=(Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr ((show m≤2^G.card+nonlight.card by omega).trans (addPow ..))
  omega
end IndependentGuardedLeaves

namespace IndependentPrefixProof
open GuardedUPBackdoors IndependentPrefixUP IndependentPrefixUP.Family
variable {b g d m : Nat}
private def takeWord (z : Word b) {k : Nat} (h:k≤b) : Word k := fun i=>z ⟨i.val,by omega⟩
private theorem snocMatch (z : Word b) (j : Fin b) (p : Word j.val) (s : Bool) :
    snoc p s=takeWord z j.isLt ↔ p=takeWord z j.isLt.le ∧ z j=s := by
  constructor
  · intro h; constructor
    · funext i;simpa [snoc,takeWord] using congrFun h i.castSucc
    · simpa [snoc,takeWord] using (congrFun h (Fin.last j.val)).symm
  · rintro ⟨rfl,rfl⟩;funext i;refine Fin.lastCases ?_ (fun q=>?_) i <;> simp [snoc,takeWord]
private noncomputable def valKey (z : Word b) : Key b→Bool := by
  classical exact Sum.elim z (fun q=>decide (q.2=takeWord z (Nat.le_of_lt_succ q.1.isLt)))
private noncomputable def model (F : Family b g d m) (z : Word b) : Fin g→Bool := by
  classical exact fun x=>if h:∃v,F.name v=x then valKey z (Classical.choose h) else false
private theorem valueName (F : Family b g d m) (z : Word b) (v : Key b) : model F z (F.name v)=valKey z v := by
  classical
  have h : ∃ w,F.name w=F.name v := ⟨v,rfl⟩
  have eq : Classical.choose h=v := F.name.injective (Classical.choose_spec h)
  unfold model;rw [dif_pos h,eq]
private theorem valNode (F : Family b g d m) (z : Word b) {k} (h:k≤b) (p : Word k) :
    model F z (F.node h p)=true ↔ p=takeWord z h := by
  classical
  simp [node,valueName,valKey]
private theorem valAdr (F : Family b g d m) (z : Word b) (j : Fin b) : model F z (F.adr j)=z j := valueName ..
private theorem valRoot (F : Family b g d m) (z : Word b) : model F z F.root=true :=
  (valNode ..).mpr (funext (fun i=>i.elim0))
private theorem valEnd (F : Family b g d m) (z p : Word b) : model F z (F.endAt p)=true ↔ p=z := by
  change model F z (F.node le_rfl p)=true ↔ p=z;exact valNode ..
private theorem conjunction (F : Family b g d m) (z : Word b) (t : Step b) :
    model F z (F.node t.1.isLt (snoc t.2.1 t.2.2))=true ↔
    model F z (F.node t.1.isLt.le t.2.1)=true ∧ model F z (F.adr t.1)=t.2.2 := by
  rw [valNode,valNode,valAdr,snocMatch]
private theorem satSteps (F : Family b g d m) (z : Word b) (t : Step b) {c} (hc:c∈F.stepRows t) :
    ∃ l∈c,Holds (model F z) l := by
  let h:=conjunction F z t
  simp only [stepRows,List.mem_cons,List.not_mem_nil,or_false] at hc
  let a:=model F z
  let p:=F.node t.1.isLt.le t.2.1; let ch:=F.node t.1.isLt (snoc t.2.1 t.2.2);let x:=F.adr t.1
  change a ch=true ↔ a p=true ∧ a x=t.2.2 at h
  rcases hc with rfl|rfl|rfl
  · cases v:a ch with
    | false=>exact ⟨(ch,false),by simp [ch],v⟩
    | true=>exact ⟨(p,true),by simp [p],(h.mp v).1⟩
  · cases v:a ch with
    | false=>exact ⟨(ch,false),by simp [ch],v⟩
    | true=>exact ⟨(x,t.2.2),by simp [x],(h.mp v).2⟩
  · by_cases hp:a p=true
    · by_cases hx:a x=t.2.2
      · exact ⟨(ch,true),by simp [ch],h.mpr ⟨hp,hx⟩⟩
      · refine ⟨(x,!t.2.2),by simp [x],?_⟩;change a x= !t.2.2;cases w:a x <;> cases s:t.2.2 <;> simp_all
    · refine ⟨(p,false),by simp [p],?_⟩;change a p=false;cases w:a p <;> simp_all
private noncomputable def isolated (F : Family b g d m) : IndependentGuardedLeaves.IsolationTable F.system where
  a i:=model F (F.label i)
  valid := by
    classical
    intro i c hc
    change c∈F.rows at hc
    simp only [rows,List.mem_append,List.mem_singleton,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_map,Finset.mem_filter] at hc
    rcases hc with (rfl|⟨t,ht⟩)|⟨p,hp,rfl⟩
    · exact ⟨_,Finset.mem_singleton_self _,valRoot ..⟩
    · exact satSteps _ _ _ ht
    · refine ⟨_,Finset.mem_singleton_self _,?_⟩;change model F (F.label i) (F.endAt p)=false
      cases w:model F (F.label i) (F.endAt p) with
      | false=>rfl
      | true=>exact (hp i (((valEnd ..).mp w).symm)).elim
  unique := by
    intro i j;change model F (F.label i) (F.endAt (F.label j))=decide (j=i)
    by_cases e:j=i
    · subst j;simpa using (valEnd F (F.label i) (F.label i)).mpr rfl
    · have h:¬model F (F.label i) (F.endAt (F.label j))=true:=fun w=>e (F.label.injective ((valEnd ..).mp w))
      cases w:model F (F.label i) (F.endAt (F.label j)) <;> simp_all
private def addresses (F : Family b g d m) := Finset.univ.image F.adr
private theorem rootRow (F : Family b g d m) : {(F.root,true)}∈F.rows := by
  classical
  simp [rows]
private theorem childRow (F : Family b g d m) (t : Step b) :
    {(F.node t.1.isLt (snoc t.2.1 t.2.2),true),(F.node t.1.isLt.le t.2.1,false),(F.adr t.1,!t.2.2)}∈F.rows := by
  classical
  apply List.mem_append_left;apply List.mem_append_right;apply List.mem_flatMap.mpr;exact ⟨t,by simp,by simp [stepRows]⟩
private theorem invalidRow (F : Family b g d m) (z : Word b) (inv:∀i,F.label i≠z) : {(F.endAt z,false)}∈F.rows := by
  classical
  apply List.mem_append_right;apply List.mem_map.mpr;exact ⟨z,by simpa using inv,rfl⟩
private theorem unitOne {g d m} {S : Address g d m} {sg sd} {l} (h:({l}:Finset _)∈S.gates) : GateOnly S sg sd l := by
  apply GateOnly.unit h (Finset.mem_singleton_self l);intro x hx ne;exact (ne (Finset.mem_singleton.mp hx)).elim
private theorem follows (F : Family b g d m) (D : Finset (Fin d)) : GateTest F.system (addresses F) D := by
  classical
  intro a data
  let z:Word b:=fun i=>a (F.adr i)
  let P:= GateOnly F.system (Seeds (addresses F) a) (Seeds D data)
  have bit (i : Fin b):P (F.adr i,z i):=GateOnly.gate ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  have path (k : Nat) (h:k≤b): P (F.node h (takeWord z h),true):=by
    induction k with
    | zero=>have eq : takeWord z h=Fin.elim0:=funext (fun i=>i.elim0);rw [eq];exact unitOne (rootRow F)
    | succ k ih=>
      let j:Fin b:=⟨k,h⟩;let p:=takeWord z (Nat.le_of_succ_le h);let s:=z j
      have same : snoc p s=takeWord z h:=(snocMatch z j p s).mpr ⟨rfl,rfl⟩
      rw [←same];let t : Step b:=⟨j,p,s⟩
      apply GateOnly.unit (childRow F t) (Finset.mem_insert_self ..)
      intro x hx ne;rcases Finset.mem_insert.mp hx with eq|rest
      · exact (ne eq).elim
      · rcases Finset.mem_insert.mp rest with rfl|rest
        · exact ih (Nat.le_of_succ_le h)
        · obtain rfl:=Finset.mem_singleton.mp rest;have bb:=bit j;simpa only [neg,Bool.not_not] using bb
  have leaf : P (F.endAt z,true):=path b le_rfl
  by_cases valid : ∃ i,F.label i=z
  · obtain ⟨i,eq⟩:=valid;exact Or.inr ⟨i,by change P (F.endAt (F.label i),true);rw [eq];exact leaf⟩
  · exact Or.inl (Or.inl ⟨(F.endAt z,true),leaf,unitOne (invalidRow F z (fun i hi=>valid ⟨i,hi⟩))⟩)
private theorem liftGate {g d m} {S : Address g d m} {sg sd l} (h : GateOnly S sg sd l) : Full S sg sd (.inl l) := by
  induction h with | gate h=>exact .gate h | off p t u=>exact .off p (.data t) (.data u) | unit p t _ ih=>exact .unit p t ih
private theorem allData (F : Family b g d m) (uns : UnsatBlocks F.system) : Strong F.system (addresses F) Finset.univ := by
  intro a v
  rcases follows F Finset.univ a v with (⟨l,h,k⟩|⟨c,h,k⟩)|⟨i,act⟩
  · exact Or.inl (Or.inl ⟨l,liftGate h,liftGate k⟩)
  · exact Or.inl (Or.inr ⟨c,h,fun l hl=>liftGate (k l hl)⟩)
  · obtain ⟨p,hp,u,w⟩:=uns i v
    have opposite {l} (h:¬Holds v l) : Seeds Finset.univ v (neg l):=by
      refine ⟨Finset.mem_univ _,?_⟩;rcases l with ⟨x,z⟩;cases z <;> cases e:v x <;> simp_all [Holds,neg]
    exact Or.inl (Or.inl ⟨(F.system.leaf i,true),liftGate act,.off hp (.data (opposite u)) (.data (opposite w))⟩)
private theorem exactSize {m g d : Nat} (F : Family (Nat.clog 2 m) g d m) (uns : UnsatBlocks F.system) :
    (∀ G D, Strong F.system G D → m+Nat.clog 2 m ≤ G.card+D.card) ∧
    ∃ G D, Strong F.system G D ∧ G.card+D.card=m+Nat.clog 2 m := by
  classical
  let tab:=isolated F
  have iso:Isolates F.system:=fun i=>⟨tab.a i,tab.valid i,tab.unique i⟩
  have lower:=IndependentGuardedLeaves.lower F.system tab uns F.owner F.separate
  refine ⟨lower,?_⟩
  have allHits:=((GuardedSharedAddress.strong_iff_gate_test F.system iso uns (addresses F) Finset.univ).mp (allData F uns)).1
  choose x _ core using allHits
  let D:=Finset.univ.image x;let G:=addresses F
  have hits:Hits F.system D:=fun i=>⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,core i⟩
  have strong:Strong F.system G D:=(GuardedSharedAddress.strong_iff_gate_test F.system iso uns G D).mpr ⟨hits,follows F D⟩
  have cg:G.card≤Nat.clog 2 m:=by simpa [G,addresses] using (Finset.card_image_le (s:=Finset.univ) (f:=F.adr))
  have cd:D.card≤m:=by simpa [D] using (Finset.card_image_le (s:=Finset.univ) (f:=x))
  refine ⟨G,D,strong,le_antisymm ?_ (lower G D strong)⟩;omega
end IndependentPrefixProof

theorem solution :
    ∀ {m g d : Nat}, 1 ≤ m → ∀ (F : IndependentPrefixUP.Family (Nat.clog 2 m) g d m),
    GuardedUPBackdoors.UnsatBlocks F.system →
    (∀ G D, GuardedUPBackdoors.Strong F.system G D → m + Nat.clog 2 m ≤ G.card + D.card) ∧
    ∃ G D, GuardedUPBackdoors.Strong F.system G D ∧ G.card + D.card = m + Nat.clog 2 m := by
  intro m g d _ F hu
  exact IndependentPrefixProof.exactSize F hu
