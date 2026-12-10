-- Prove2me | solution 1 for DynApproxIdx.Main.native_initialize_packed_routing_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:11:21.395469+00:00
-- url     : https://prove2.me/submissions/1c548a65-7171-48c4-8e94-06e5ed6cd026

import Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader

open DynApproxIdx.Main DynApproxIdx.Main.NativePackedRoutingHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd layout ranks other projection queue nodes tags buckets)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2


private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩

private def literalFit (R : ℕ) : Value → Prop
  | .count => True
  | .pointer offset factor => offset < R ∧ factor < R

private theorem valueVal {R g n : ℕ} (s : NatState) (x : Value) (base : s.mem 47=g) (count : s.mem 9=n)
    (wide : g+n < R) (bound : literalFit R x) : val R s x.expr (x.number g n) := by
  cases x with
  | count => exact regVal s 9 n (by decide) count (by omega)
  | pointer offset factor =>
    obtain ⟨off,fac⟩:=bound
    have r47:=regVal (R:=R) s 47 g (by decide) base (by omega)
    have r9:=regVal (R:=R) s 9 n (by decide) count (by omega)
    have scale : val R s (Expr.lit factor*reg 9) (factor*n) := by
      refine ⟨?_,fac,r9.2⟩
      change factor*s.mem 9=_
      rw [count]
    exact addVal (addVal r47 (literal s off)) scale

private theorem install {R g n : ℕ} (fs : List Field) (s : NatState) (low : 128 ≤ g) (wide : g+n < R)
    (base : s.mem 47=g) (count : s.mem 9=n) (unique : (fs.map Field.offset).Nodup)
    (bounded : ∀ f∈fs,g+f.offset < R ∧ literalFit R f.value) :
    ∃ d,BEval R (cmds (fs.map Field.command)) s fs.length d ∧
      (∀ f∈fs,d.mem (g+f.offset)=f.value.number g n) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,(∀ f∈fs,j≠g+f.offset) → d.mem j=s.mem j := by
  induction fs generalizing s with
  | nil => exact ⟨s,.skip _,by simp,rfl,rfl,fun _ _=>rfl⟩
  | cons f fs ih =>
    let u:=s.put (g+f.offset) (f.value.number g n)
    obtain ⟨ofit,leaves⟩:=bounded f (List.mem_cons_self ..)
    have e : BEval R f.command s 1 u :=
      storeValue (addVal (regVal s 47 g (by decide) base (by omega)) (literal s (by omega : f.offset < R)))
        (valueVal s f.value base count wide leaves) (by omega)
    have keep (j : ℕ) (off : j≠g+f.offset) : u.mem j=s.mem j := by
      simp [u,NatState.put,Function.update_of_ne off]
    have newBase := (keep 47 (by omega)).trans base
    have newCount := (keep 9 (by omega)).trans count
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain ⟨d,more,done,ip,ot,preserve⟩:=ih u newBase newCount unique.2 (fun p mem=>bounded p (List.mem_cons_of_mem _ mem))
    have full : BEval R (cmds ((f::fs).map Field.command)) s (1+fs.length) d := .seq e more
    refine ⟨d,by simpa only [List.length_cons,Nat.add_comm] using full,?_,ip,ot,?_⟩
    · intro p mem
      rcases List.mem_cons.mp mem with same | tail
      · subst p
        have off (q : Field) (inside : q∈fs) : g+f.offset≠g+q.offset := by
          intro eq
          have same : f.offset=q.offset := by omega
          apply unique.1
          rw [same]
          exact List.mem_map_of_mem inside
        exact (preserve _ off).trans (by simp [u,NatState.put])
      · exact done p tail
    · intro j none
      exact (preserve j (fun p mem=>none p (List.mem_cons_of_mem _ mem))).trans
        (keep j (none f (List.mem_cons_self ..)))

theorem solution : NativePackedRoutingHeader.Spec := by
  constructor
  · intro R g n s lo hi gp np
    have flat : g+49+21*n < R := by unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at hi;omega
    have small : g+n < R := by omega
    have bounds : ∀ f∈fields,g+f.offset < R ∧ literalFit R f.value := by
      intro f mem
      simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp [literalFit]
      all_goals (try simp only [and_true]);omega
    obtain ⟨d,run,ready,ip,ot,keep⟩:=install fields s lo small gp np (by decide) bounds
    refine ⟨d,run,?_,ip,ot,?_,keep⟩
    · have h13:=ready ⟨13,.pointer 36 1⟩ (by decide)
      have h14:=ready ⟨14,.pointer 36 2⟩ (by decide)
      have h15:=ready ⟨15,.count⟩ (by decide)
      have h25:=ready ⟨25,.count⟩ (by decide)
      have h30:=ready ⟨30,.pointer 36 0⟩ (by decide)
      have h31:=ready ⟨31,.pointer 36 3⟩ (by decide)
      have h32:=ready ⟨32,.count⟩ (by decide)
      have h33:=ready ⟨33,.pointer 36 4⟩ (by decide)
      have h34:=ready ⟨34,.pointer 36 7⟩ (by decide)
      have h35:=ready ⟨35,.pointer 45 13⟩ (by decide)
      refine ⟨?_,?_,h15,h25,?_,?_,h32,?_,?_,?_⟩
      all_goals simp only [Value.number] at *
      all_goals (try simp only [nodes,queue,buckets,projection,other,ranks,tags,queueWords])
      all_goals omega
    · intro j off
      apply keep j
      intro f mem
      simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp
      all_goals omega
  · simp only [program,fields,Field.command,Value.expr,cmds,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Cmd.room,Expr.need]
    decide
