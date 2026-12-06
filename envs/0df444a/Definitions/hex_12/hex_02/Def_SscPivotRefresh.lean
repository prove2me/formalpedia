-- Prove2me | Definitions.hex_12.hex_02.Def_SscPivotRefresh
-- name    : SscPivotRefresh
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:20.893218+00:00
-- url     : https://prove2.me/theorems/12025750-42ad-5a24-973f-5a9bf8ac030a
-- title:
--   Replacing the active divided-difference table
-- statement:
--   The program replaces the active row table by its next divided-difference table while preserving the saved pairs and ring parameters.

import Definitions.hex_a5.hex_62.Def_SscPivotTable

namespace Ssc.D1.PivotTable

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def inputs (v : ℕ) := series [assign (inner v 17) (outer v 1),assign (inner v 18) (outer v 5),
  assign (inner v 20) (outer v 4),assign (inner v 12) (outer v 8),assign (inner v 13) (outer v 6),
  assign (inner v 14) (outer v 7),clear (inner v 19)]

def pivot (v : ℕ) := seq (assign (inner v 8) (inner v 10)) (assign (inner v 9) (inner v 11))

def compute {v} (K : Kernel v) := series [inputs v,Allocation.place (bank v) (DividedSweep.load v),pivot v,
  Allocation.place (bank v) (DividedSweep.rows K),assign (outer v 15) (inner v 19)]

def refresh {v} (K : Kernel v) := LocalOutput.run (rowCap v) (compute K)

theorem computePorts {v} (K : Kernel v) (j : Reg) : outer v j∈(compute K).writes ↔ j=15 := by
  simp [compute,inputs,pivot,series,seq,skip,assign,clear,Allocation.place,Finset.mem_map]

theorem refreshPorts {v} (K : Kernel v) (j : Reg) : outer v j∈(refresh K).writes ↔
    j=1 ∨ j=15 ∨ j=21 ∨ j=22 := by
  rw [refresh,LocalOutput.writes,LocalOutput.touched,HornerProgram.cropWrites]
  change _∈(compute K).writes∪{outer v 15,outer v 1,outer v 21,outer v 22} ↔ _
  simp only [Finset.mem_union,computePorts,Finset.mem_insert,Finset.mem_singleton,oo]; tauto

theorem parametersSafe {v} (K : Kernel v) (j : Fin v) (hi : j∈K.settings) : parameter j∉(refresh K).writes := by
  have a : parameter j∉(Allocation.place (bank v) (DividedSweep.load v)).writes := by
    change bank v (internal v j)∉(DividedSweep.load v).writes.map (bank v)
    simp [DividedSweep.load,seq,DividedSweep.fieldWrites]
  have b : parameter j∉(Allocation.place (bank v) (DividedSweep.rows K)).writes := by
    change bank v (internal v j)∉(DividedSweep.rows K).writes.map (bank v)
    simp [DividedSweep.rows,times,DividedSweep.settings K j hi]
  rw [refresh,LocalOutput.writes,LocalOutput.touched,HornerProgram.cropWrites]
  change parameter j∉(compute K).writes∪{outer v 15,outer v 1,outer v 21,outer v 22}
  simp [compute,inputs,pivot,series,seq,skip,assign,clear,a,b]

theorem inputPoly (v : ℕ) : Poly (inputs v) := poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
  (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (assign_poly _ _) (poly_seq (clear_poly _) poly_skip))))))

theorem refreshPoly {v} (K : Kernel v) : Poly (refresh K) := LocalOutput.polynomial _ _
  (poly_seq (inputPoly _) (poly_seq (Allocation.polynomial _ (poly_seq (Allocation.polynomial _ WordChunk.polynomial)
    (Allocation.polynomial _ WordChunk.polynomial))) (poly_seq (poly_seq (assign_poly _ _) (assign_poly _ _))
    (poly_seq (Allocation.polynomial _ (DividedSweep.rowsPoly K)) (poly_seq (assign_poly _ _) poly_skip)))))

theorem refreshStable {v} (K : Kernel v) : Stable (refresh K) :=
  LocalOutput.bounded _ _ (show outer v 0∉(compute K).writes by rw [computePorts]; decide)

structure Inputs {v} (s t : Store ((v+32)+32)) : Prop where
  active : t (inner v 17)=s (outer v 1)
  width : t (inner v 18)=s (outer v 5)
  count : t (inner v 20)=s (outer v 4)
  unit : t (inner v 12)=s (outer v 8)
  precision : t (inner v 13)=s (outer v 6)
  degree : t (inner v 14)=s (outer v 7)
  output : t (inner v 19)=[]
  params (j : Fin v) : t (parameter j)=s (parameter j)

theorem initialized {v} (s : Store ((v+32)+32)) : Inputs s ((inputs v).proc.result s) := by
  constructor
  all_goals try (solve | simp (disch := decide) [inputs,series,seq,skip,assign,clear,innerUpdate,readOutside])
  intro j
  exact (inputs v).frame _ (by simp [inputs,series,seq,skip,assign,clear]) s

theorem project {v} (b : Block (v+32)) (s : Store ((v+32)+32)) :
    (Allocation.place (bank v) b).proc.result s ∘ bank v=b.proc.result (s ∘ bank v) := by
  funext j; exact Allocation.atPort (bank v) s _ j

theorem pivotX {v} (s : Store ((v+32)+32)) : (pivot v).proc.result s (inner v 8)=s (inner v 10) := by
  simp (disch := decide) [pivot,seq,assign,innerUpdate]

theorem pivotY {v} (s : Store ((v+32)+32)) : (pivot v).proc.result s (inner v 9)=s (inner v 11) := by
  simp (disch := decide) [pivot,seq,assign,innerUpdate]

theorem pivotFree {v} (s : Store ((v+32)+32)) (i : Reg) (a : i≠8) (b : i≠9) :
    (pivot v).proc.result s (inner v i)=s (inner v i) :=
  (pivot v).frame _ (by simp [pivot,seq,assign,a,b]) s

theorem refreshValue {v A p d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (h : A×A) (rs : List (A×A))
    (rest : List Bool) (s : Store ((v+32)+32)) (env : ∀j∈K.settings,s (parameter j)=params j)
    (raw : s (outer v 1)=DividedSweep.pairBytes enc h++(rs.flatMap (DividedSweep.pairBytes enc)++rest))
    (width : (s (outer v 5)).length=w) (count : (s (outer v 4)).length=rs.length)
    (unit : s (outer v 8)=enc one) (prec : (s (outer v 6)).length=p) (deg : (s (outer v 7)).length=d) :
    let next := rs.map (ops.dividedValue (DifferenceProgram.reciprocal ops one d p) h)
    (refresh K).proc.result s (outer v 1)=WordChunk.padded (s (outer v 0)).length (next.flatMap (DividedSweep.pairBytes enc)) := by
  let a := (inputs v).proc.result s
  have files := initialized s
  let aq := a ∘ bank v
  let b := (Allocation.place (bank v) (DividedSweep.load v)).proc.result a
  let bq := b ∘ bank v
  have read : bq=(DividedSweep.load v).proc.result aq := project _ a
  let bLoc := (DividedSweep.load v).proc.result aq
  have atB (j : Reg) : b (inner v j)=bLoc (publicPort v j) := congrFun read (publicPort v j)
  have keep (j : Reg) (safe : j∉([10,11,17,21,22]:List Reg)) : b (inner v j)=a (inner v j) :=
    (atB j).trans ((DividedSweep.load v).frame _ (DividedSweep.loadFree _ _ safe) aq)
  let tail := rs.flatMap (DividedSweep.pairBytes enc)++rest
  have aRaw : aq (publicPort v 17)=enc h.1++(enc h.2++tail) :=
    files.active.trans (by simpa only [DividedSweep.pairBytes,List.append_assoc,tail] using raw)
  have aWidth : (aq (publicPort v 18)).length=w := (congrArg List.length files.width).trans width
  have br := DividedSweep.loaded aq
  have hdX : b (inner v 10)=enc h.1 := by rw [atB 10,show bLoc (publicPort v 10)=_ from br.1,aWidth,aRaw,←fixed h.1,WordChunk.readPrefix]
  have drop1 : (aq (publicPort v 17)).drop w=enc h.2++tail := by rw [aRaw,←fixed h.1]; simp
  have hdY : b (inner v 11)=enc h.2 := by rw [atB 11,show bLoc (publicPort v 11)=_ from br.2.1,aWidth,drop1,←fixed h.2,WordChunk.readPrefix]
  have suffix : b (inner v 17)=tail := by rw [atB 17,show bLoc (publicPort v 17)=_ from br.2.2,aWidth,drop1,←fixed h.2]; simp
  let c := (pivot v).proc.result b
  let cq := c ∘ bank v
  have env' : Agrees K.settings (cq ∘ internal v) params := by
    intro j hj
    have e := congrFun read (internal v j)
    change b (parameter j)=bLoc (internal v j) at e
    exact ((pivot v).frame (parameter j) (by simp [pivot,seq,assign]) b).trans (e.trans
      (((DividedSweep.load v).frame _ (by simp [DividedSweep.load,seq,DividedSweep.fieldWrites]) aq).trans
        ((files.params j).trans (env j hj))))
  have unchg (i : Reg) (a : i≠8) (e : i≠9) (ok : i∉([10,11,17,21,22]:List Reg)) : cq (publicPort v i)=_ :=
    (pivotFree b i a e).trans (keep i ok)
  have setup : DividedSweep.Setup K params enc one p d w h cq := ⟨env',(pivotX b).trans hdX,(pivotY b).trans hdY,
    (unchg 12 (by decide) (by decide) (by decide)).trans (files.unit.trans unit),
    (congrArg List.length (unchg 13 (by decide) (by decide) (by decide))).trans ((congrArg List.length files.precision).trans prec),
    (congrArg List.length (unchg 14 (by decide) (by decide) (by decide))).trans ((congrArg List.length files.degree).trans deg),
    (congrArg List.length (unchg 18 (by decide) (by decide) (by decide))).trans aWidth⟩
  have cnt := (unchg 20 (by decide) (by decide) (by decide)).trans files.count
  have empty := (unchg 19 (by decide) (by decide) (by decide)).trans files.output
  have next := DividedSweep.run K params ops enc fixed valid one h rs rest cq _ setup cnt count ((pivotFree b 17 (by decide) (by decide)).trans suffix)
  let t := (Allocation.place (bank v) (DividedSweep.rows K)).proc.result c
  have write : t (inner v 19)=(DividedSweep.rows K).proc.result cq (publicPort v 19) := congrFun (project _ c) (publicPort v 19)
  have output := next.2
  rw [empty,List.nil_append] at output
  have rawVal : (compute K).proc.result s (outer v 15)=_ := (show
    (compute K).proc.result s (outer v 15)=t (inner v 19) from Function.update_self ..).trans (write.trans output)
  have cap := (compute K).frame _ (show outer v 0∉(compute K).writes by rw [computePorts]; decide) s
  have ans := LocalOutput.output (rowCap v) (compute K) s
  change (refresh K).proc.result s (outer v 1)=WordChunk.padded ((compute K).proc.result s (outer v 0)).length
    ((compute K).proc.result s (outer v 15)) at ans
  rw [cap,rawVal] at ans; exact ans

end Ssc.D1.PivotTable


