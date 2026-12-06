-- Prove2me | Definitions.hex_cb.hex_49.Def_SscInterpolationMachine
-- name    : SscInterpolationMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:05.552482+00:00
-- url     : https://prove2.me/theorems/cb498eb3-e21d-5e64-bf20-e5d76dba1921
-- title:
--   Elimination and reconstruction in one word program
-- statement:
--   The compiled program removes leading rows and reconstructs the polynomial from the resulting pivots, with polynomial instruction cost.

import Definitions.hex_74.hex_5f.Def_SscPivotElimination
import Definitions.hex_92.hex_53.Def_SscNewtonRebuildRun

namespace Ssc.D1.InterpolationMachine

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram PivotTable

def routing (v : ℕ) := series [assign (outer v 7) (outer v 2),assign (outer v 4) (outer v 3),
  assign (inner v 3) (outer v 5),assign (inner v 4) (outer v 4),assign (outer v 3) (outer v 5)]

def buffer (v : ℕ) := addresses v ⟨![5,4,0,21,22],by decide⟩

def prepare (v : ℕ) := seq (routing v) (Allocation.place (buffer v) BinaryWord.broadcast.code)

def program {v} (K : Kernel v) := seq (PivotTable.forward K) (seq (prepare v) (NewtonRebuild.rebuild (Pointwise.kernel K)))

theorem polynomial {v} (K : Kernel v) : Poly (program K) := poly_seq (PivotTable.polynomial K)
  (poly_seq (poly_seq (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) poly_skip))))) (Allocation.polynomial _ BinaryWord.repPoly))
    (NewtonRebuild.polynomial _))

theorem keepParam {v} (K : Kernel v) (j : Fin v) (hj : j∈K.settings) : parameter j∉(PivotTable.forward K).writes := by
  simp [PivotTable.forward,setupBuffers,series,seq,skip,assign,clear,PivotTable.rounds,times,PivotTable.step,saveWrites,parametersSafe K j hj]

theorem keepMeta {v} (K : Kernel v) (i : Reg) (h : i=3 ∨ i=5) : outer v i∉(PivotTable.forward K).writes := by
  rcases h with rfl|rfl <;> simp (disch := decide) [PivotTable.forward,setupBuffers,series,seq,skip,assign,clear,
    PivotTable.rounds,times,PivotTable.step,saveWrites,refreshPorts]

private theorem copyLen (x : List Bool) (n : ℕ) : (BinaryWord.copies x n).length=n*x.length := by
  induction n with
  | zero => simp [BinaryWord.copies]
  | succ n ih => rw [BinaryWord.copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

structure Ready {v} (s t : Store ((v+32)+32)) : Prop where
  points : t (outer v 7)=s (outer v 2)
  count : t (outer v 4)=s (outer v 3)
  width : t (outer v 3)=s (outer v 5)
  arrayWidth : t (inner v 3)=s (outer v 5)
  arrayCount : t (inner v 4)=s (outer v 3)
  cap : (t (outer v 0)).length=(s (outer v 3)).length*(s (outer v 5)).length
  parameters (j : Fin v) : t (parameter j)=s (parameter j)

private theorem readInner {v} (s : Store ((v+32)+32)) (i j : Reg) (w : List Bool) :
    Function.update s (outer v i) w (inner v j)=s (inner v j) := Function.update_of_ne (io j i) _ _

theorem ready {v} (s : Store ((v+32)+32)) : Ready s ((prepare v).proc.result s) := by
  let a := (routing v).proc.result s
  let b := (Allocation.place (buffer v) BinaryWord.broadcast.code).proc.result a
  have footprint : BinaryWord.broadcast.code.writes={2,4} := by decide
  have writes : (Allocation.place (buffer v) BinaryWord.broadcast.code).writes={outer v 0,outer v 22} := by
    simp only [Allocation.place,footprint,Finset.map_insert,Finset.map_singleton]; rfl
  have out (i : Reg) (l : i≠0) (r : i≠22) : b (outer v i)=a (outer v i) :=
    (Allocation.place (buffer v) BinaryWord.broadcast.code).frame _ (by simp [writes,l,r]) a
  have in_ (i : Reg) : b (inner v i)=a (inner v i) := (Allocation.place (buffer v) BinaryWord.broadcast.code).frame _ (by simp [writes]) a
  have ws : a (outer v 5)=s (outer v 5) := by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,readOutside]
  have num : a (outer v 4)=s (outer v 3) := by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,readOutside]
  have result := (Allocation.atPort (buffer v) a (BinaryWord.broadcast.code.proc.result (a ∘ buffer v)) 2).trans
    (BinaryWord.broadcast.correct (a ∘ buffer v))
  change b (outer v 0)=BinaryWord.copies (a (outer v 5)) (a (outer v 4)).length at result
  constructor
  · exact (out 7 (by decide) (by decide)).trans (by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,readOutside])
  · exact (out 4 (by decide) (by decide)).trans num
  · exact (out 3 (by decide) (by decide)).trans (by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,readOutside])
  · exact (in_ 3).trans (by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,innerUpdate,readInner,readOutside])
  · exact (in_ 4).trans (by simp (disch := decide) [a,routing,series,seq,skip,assign,outerUpdate,innerUpdate,readInner,readOutside])
  · change (b (outer v 0)).length=_
    rw [result,copyLen,ws,num]
  · intro j
    exact ((Allocation.place (buffer v) BinaryWord.broadcast.code).frame (parameter j) (by simp [writes]) a).trans
      ((routing v).frame _ (by simp [routing,series,seq,skip,assign]) s)

theorem run {v A R w m d p} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false) (valid : Implements K params ops enc)
    (read : A→R) (alg : ops.Correct read) (injective : Function.Injective read) (one : A) (xs : List (A×A))
    (num : xs.length=m+1) (s : Store ((v+32)+32)) (env : ∀j∈K.settings,s (parameter j)=params j)
    (raw : s (outer v 0)=packed enc xs) (count : (s (outer v 3)).length=xs.length) (width : (s (outer v 5)).length=w)
    (precision : (s (outer v 6)).length=p) (degree : (s (outer v 7)).length=d) (unit : s (outer v 8)=enc one) :
    (program K).proc.result s (outer v 6)=
      (RingCode.interpolate ops id (DifferenceProgram.reciprocal ops one d p) xs).flatMap enc := by
  let inv := DifferenceProgram.reciprocal ops one d p
  let piv := NewtonTable.eliminate ops inv xs.length xs []
  let a := (PivotTable.forward K).proc.result s
  let t := (prepare v).proc.result a
  have computed : a (outer v 2)=packed enc piv :=
    PivotTable.correct K params ops enc fixed valid one xs s env raw count width precision degree unit
  have pc : piv.length=m+1 := by simp [piv,NewtonTable.size,num]
  have prep : Ready a t := ready a
  have original (j : Reg) (h : j=3 ∨ j=5) : a (outer v j)=s (outer v j) := (PivotTable.forward K).frame _ (keepMeta K j h) s
  have n : (a (outer v 3)).length=m+1 := (congrArg List.length (original 3 (Or.inl rfl))).trans (count.trans num)
  have w' : (a (outer v 5)).length=w := (congrArg List.length (original 5 (Or.inr rfl))).trans width
  let pp := t ∘ internal (v+32)
  have kv : Implements K (pp ∘ internal v) ops enc := by
    intro op x y st pars xeq yeq
    refine valid op x y st (fun i hi=>(pars i hi).trans ?_) xeq yeq
    exact (prep.parameters i).trans (((PivotTable.forward K).frame _ (keepParam K i hi) s).trans (env i hi))
  have point : Implements (Pointwise.kernel K) pp (Pointwise.algebra ops (m+1)) (Pointwise.words enc) :=
    Pointwise.implements _ _ _ _ kv fixed ((congrArg List.length prep.arrayWidth).trans w') ((congrArg List.length prep.arrayCount).trans n)
  have cfg : NewtonRebuild.Config (Pointwise.kernel K) pp m w t :=
    ⟨fun _ _=>rfl,(congrArg List.length prep.width).trans w',(congrArg List.length prep.count).trans n,prep.cap.trans (congrArg₂ Nat.mul n w')⟩
  have back := NewtonRebuild.correct (Pointwise.kernel K) pp ops enc fixed zero point read alg injective piv t cfg
    (prep.points.trans computed) pc
  have math : NewtonTable.rebuild ops id piv=RingCode.interpolate ops id inv xs := NewtonTable.correct ops id inv xs.length xs []
  exact back.trans (congrArg (List.flatMap enc) math)

end Ssc.D1.InterpolationMachine


