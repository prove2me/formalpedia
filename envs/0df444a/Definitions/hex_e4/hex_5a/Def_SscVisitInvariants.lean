-- Prove2me | Definitions.hex_e4.hex_5a.Def_SscVisitInvariants
-- name    : SscVisitInvariants
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:11.188371+00:00
-- url     : https://prove2.me/theorems/e45a67b9-cb20-57c7-adde-259ff726639d
-- title:
--   Invariants of reachable graph calls
-- statement:
--   Preserve validity, vertex and edge bounds, precision reserves and the history of numerical shifts.

import Definitions.hex_02.hex_36.Def_SscVisitParameters
import Definitions.hex_ff.hex_c6.Def_SscVisitGeometry
import Definitions.hex_24.hex_df.Def_SscTraceHistory
import Definitions.hex_b7.hex_4a.Def_SscRootControl

namespace Ssc.D1.VisitInvariants

open VisitGeometry

variable {I : Input} {entry : Entry I} {d k} {w : Fin (d+1)→Bool} {mon : (wordPolynomial (R:=ℤ) w).Monic}

structure At (C : ℕ) (D : VisitGraph.Description I entry w mon k) (depth p : ℕ) : Prop where
  valid : D.graph.Valid (degreeLimit I.s)
  edges : D.graph.edges≤I.edges
  decrease : D.graph.edges*8^depth≤C*I.s
  vertices : D.graph.left+D.graph.right+4*D.graph.edges≤I.left+I.right+4*I.edges
  reserve : p+64*D.graph.edges*I.s≤I.prec+64*I.edges*I.s
  positive : 0<p
  history : TraceHistory.History C I.s (NodeDimensions.logScale I.s) I.prec depth p

theorem log {s : ℕ} (big : 2≤s) : NodeDimensions.logScale s=Nat.clog 2 s := by unfold NodeDimensions.logScale; rw [Nat.sub_add_cancel (by omega : 1≤s)]

theorem root {C deg : ℕ} (h : Admissible C deg I) :
    At C (VisitGraph.original I entry w mon k) 0 I.prec := by
  obtain ⟨_,p,_,_,_,e,_,l,r,arity⟩ := h
  exact ⟨⟨l,r,fun i=>arity (.inl i),fun i=>arity (.inr i)⟩,le_rfl,by change I.edges*8^0≤C*I.s; simpa only [pow_zero,Nat.mul_one] using e,
    le_rfl,le_rfl,p,TraceHistory.root ..⟩

theorem upper {C deg} (h : Admissible C deg I) : I.prec+64*I.edges*I.s≤VisitCharges.precision C I.s :=
  Nat.add_le_add h.2.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.2.2.2.2.2.1))

theorem degree {C D depth p} (a : At (I:=I) (entry:=entry) (w:=w) (mon:=mon) (k:=k) C D depth p) (big : 2≤I.s) :
    ∀i,D.graph.arity i≤I.s := by
  intro i; cases i with
  | inl v => exact (a.valid.2.2.1 v).trans (VisitParameters.degrees big)
  | inr v => exact (a.valid.2.2.2 v).trans (VisitParameters.degrees big)

theorem fits {C deg D depth p R} (h : Admissible C deg I)
    (a : At (I:=I) (entry:=entry) (w:=w) (mon:=mon) (k:=k) C D depth p) (bounds : VisitParameters.Bounds C I d k R)
    (height : depth≤VisitCharges.limit C I.s) : FrameUsage.NodeFits R (BranchSelection.node D depth p) :=
  ⟨bounds.directory D.graph D.refs a.edges (by have := a.vertices; omega) (degree a h.1) (fun i=>(D.ready i).1),
    height.trans bounds.height,((Nat.le_add_right _ _).trans a.reserve).trans ((upper h).trans bounds.precision)⟩

theorem internal {C switch depth p} {D : VisitGraph.Description I entry w mon k} (a : At C D depth p)
    (on : RootControl.threshold switch I.s I.edges<D.graph.edges) : switch<I.s ∧ leafThreshold I.s (NodeDimensions.logScale I.s)<D.graph.edges := by
  unfold RootControl.threshold at on
  split at on
  · exact False.elim (Nat.not_lt_of_ge a.edges on)
  · exact ⟨by omega,on⟩

section
variable {C cutoff} (V : Placed I entry w mon k cutoff (degreeLimit I.s)) (a : At C V.doc V.depth V.precision)
include a

theorem precision (t : Grid V.P.a) : V.exponent t≤I.prec+64*I.edges*I.s := by
  have tiles := V.pass.2.2.2.2.2.2.2.2.2.1
  have gain := TraceHistory.increase (p:=V.precision) (m:=V.doc.graph.edges) V.P.positive tiles t
  have r := a.reserve
  calc V.exponent t ≤ V.precision+32*V.doc.graph.edges*I.s := gain
       _ ≤ _ := by nlinarith only [r]

theorem child (internal : leafThreshold I.s (NodeDimensions.logScale I.s)<V.doc.graph.edges) (t : Grid V.P.a)
    (H : VisitGraph.Description I entry w mon k) (valid : H.graph.Valid (degreeLimit I.s)) (small : 8*H.graph.edges≤V.doc.graph.edges)
    (v : H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges) :
    At C H (V.depth+1) (V.exponent t) := by
  have tiles := V.pass.2.2.2.2.2.2.2.2.2.1
  have shrink := Nat.mul_le_mul_right (8^V.depth) small
  exact ⟨valid,(show H.graph.edges≤V.doc.graph.edges by omega).trans a.edges,
    by rw [pow_succ]; nlinarith only [shrink,a.decrease],by have prev := a.vertices; omega,
    TraceHistory.reserve V.P.positive tiles t a.reserve small,by unfold Placed.exponent nodePrecision; have := a.positive; omega,
    TraceHistory.down a.history _ t internal a.decrease⟩

end

theorem square (i : ℕ) : (i+7)^2≤2^(i+6) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show i+1+6=i+6+1 by omega,pow_succ]
    calc (i+1+7)^2 ≤ 2*(i+7)^2 := by ring_nf; omega
         _ ≤ _ := by have := Nat.mul_le_mul_left 2 ih; omega

theorem wide {s L₀ : ℕ} (room : 2^(L₀+7)<s) : L₀≤Nat.clog 2 s ∧ (Nat.clog 2 s)^2≤s := by
  let L := Nat.clog 2 s
  have large : L₀+7<L := by
    by_contra! no
    have h := (Nat.le_pow_clog (by decide : 1<2) s).trans (Nat.pow_le_pow_right (by decide) no)
    omega
  have pos : 1<s := (Nat.one_le_pow _ _ (by decide : 0<2)).trans_lt room
  have cap := Nat.pow_pred_clog_lt_self (by decide : 1<2) pos
  have sq := square (L-7)
  rw [show L-7+7=L by omega,show L-7+6=L-1 by omega] at sq
  exact ⟨by change L₀≤L; omega,sq.trans cap.le⟩

end Ssc.D1.VisitInvariants


