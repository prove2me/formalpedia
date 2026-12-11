-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_measured_tree_health
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:20:33.76115+00:00
-- url     : https://prove2.me/submissions/a24f60cc-9c75-4118-89b8-56b87df3b57a

import Definitions.hex_ca.hex_b6.Def_DynApproxIdx_Main_NativeTransportMeasuredHealth

open DynApproxIdx.Main DynApproxIdx.Main.NativeCompiledParseEdit DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
private theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem place_copy {B R top later : ℕ} {m m' : ℕ→ℕ} {p : ℕ} (t : Bin) (heap : placed B R top m p t) (grow : top ≤ later)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : placed B R later m' p t := by
  induction t generalizing p with
  | tip k id=>
    obtain ⟨lo,hi,row,rest⟩:=heap
    refine ⟨lo,by omega,?_,rest⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega)];exact row j
  | fork ar a b ia ib=>
    obtain ⟨lo,hi,row,ls,rs⟩:=heap
    have l:=same (p+5) (by omega) (by omega);have r:=same (p+6) (by omega) (by omega)
    refine ⟨lo,by omega,?_,by rw [l];exact ia ls,by rw [r];exact ib rs⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),l,r];exact row j

private theorem rec_copy {mode : Pass} {B R top C p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (rec : atRecord mode C m p t) (source : ∀j,128 ≤ j → j<top → m' j=m j)
    (slots : ∀j,1 ≤ j → j ≤ 18 → m' (base C p+j)=m (base C p+j)) : atRecord mode C m' p t := by
  have P:=header t heap
  refine ⟨?_,?_⟩
  · intro j;have sz:=j.isLt
    have id : viewPtr C p+j=base C p+(1+j) := by unfold viewPtr;omega
    rw [source (p+5) (by omega) (by omega),source (p+6) (by omega) (by omega),id,slots _ (by omega) (by omega),←id];exact rec.1 j
  · intro j hi
    have size : j<9 := hi
    have id : base C p+10+j=base C p+(10+j) := by omega
    rw [id,slots _ (by omega) (by omega),←id];exact rec.2 j hi

private theorem kids_copy {B R top p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    {done later : Finset ℕ} (child : children m p done t) (incl : done ⊆ later)
    (source : ∀j,128 ≤ j → j<top → m' j=m j) : children m' p later t := by
  cases t with
  | tip _ _=>trivial
  | fork ar a b=>
    have H:=header _ heap
    change m' (p+5)∈later ∧ m' (p+6)∈later
    rw [source _ (by omega) (by omega),source _ (by omega) (by omega)]
    exact ⟨incl child.1,incl child.2⟩

private theorem priorHealthy {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (slots : ∀p,p<lo → ∀j,1 ≤ j → j ≤ 18 → m' (base a.C p+j)=m (base a.C p+j)) :
    ∀p∈done,∃t,placed a.B a.R hi m' p t ∧ atRecord mode a.C m' p t ∧ children m' p done t := by
  intro p h;obtain ⟨t,heap,rec,c⟩:=health.1 p h;have P:=header t heap
  exact ⟨t,place_copy t heap grow source,rec_copy t heap rec source (slots p (by omega)),kids_copy t heap c (fun _ x=>x) source⟩

private theorem healthy_keep {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (limit : lo ≤ a.limit)
    (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (allPlane : ∀p,p<a.limit → ∀j,j<20 → m' (base a.C p+j)=m (base a.C p+j)) : Healthy mode a hi m' done := by
  refine ⟨priorHealthy health grow source (fun p hp j low high=>allPlane p (by omega) _ (by omega)),?_,?_⟩
  · intro p hp;exact (allPlane p hp 0 (by decide)).trans (health.2.1 p hp)
  · intro p start hp;exact (allPlane p hp 19 (by decide)).trans (health.2.2 p (by omega) hp)

theorem solution : NativeTransportMeasuredHealth.Spec := by
  intro mode a lo hi done s d health grow limit source plane
  exact healthy_keep health grow limit source plane
