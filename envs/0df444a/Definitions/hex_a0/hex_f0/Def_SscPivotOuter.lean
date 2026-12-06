-- Prove2me | Definitions.hex_a0.hex_f0.Def_SscPivotOuter
-- name    : SscPivotOuter
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:50.634758+00:00
-- url     : https://prove2.me/theorems/a0f053e7-a318-53b0-946f-8b8be4e4332e
-- title:
--   Repeated elimination of leading rows
-- statement:
--   The word program saves the leading pair of an active table, updates all remaining rows and repeats the operation.

import Definitions.hex_12.hex_02.Def_SscPivotRefresh

namespace Ssc.D1.PivotTable

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def step {v} (K : Kernel v) := seq (save v) (refresh K)

theorem guard {v} (K : Kernel v) : outer v 4∉(step K).writes := by
  simp (disch := decide) [step,seq,saveWrites,refreshPorts]

def rounds {v} (K : Kernel v) := times (outer v 4) (step K) (guard K)
def setupBuffers (v : ℕ) := series [assign (outer v 1) (outer v 0),clear (outer v 2),assign (outer v 4) (outer v 3)]
def forward {v} (K : Kernel v) := seq (setupBuffers v) (rounds K)

theorem polynomial {v} (K : Kernel v) : Poly (forward K) := poly_seq
  (poly_seq (assign_poly _ _) (poly_seq (clear_poly _) (poly_seq (assign_poly _ _) poly_skip)))
  (times_poly _ _ (guard K) (poly_seq (savePoly _) (refreshPoly K)) (growth_seq (saveStable _) (refreshStable K)))

theorem stable {v} (K : Kernel v) : Stable (forward K) := growth_seq
  (growth_seq (assign_stable _ _) (growth_seq (clear_stable _) (growth_seq (assign_stable _ _) stable_skip)))
  (times_stable _ _ (guard K) (growth_seq (saveStable _) (refreshStable K)))

def packed {A} (enc : A→List Bool) (xs : List (A×A)) := xs.flatMap (DividedSweep.pairBytes enc)

theorem packLength {A w} (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w) (xs : List (A×A)) :
    (packed enc xs).length=xs.length*(2*w) := by
  induction xs with
  | nil => simp [packed]
  | cons x xs h =>
    change (DividedSweep.pairBytes enc x++packed enc xs).length=_
    simp [DividedSweep.pairBytes,fixed,h,Nat.succ_mul,two_mul,Nat.add_comm,Nat.add_assoc]

structure Data {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (one : A) (w d p : ℕ)
    (xs saved : List (A×A)) (s : Store ((v+32)+32)) : Prop where
  env : ∀j∈K.settings,s (parameter j)=params j
  width : (s (outer v 5)).length=w
  prec : (s (outer v 6)).length=p
  degree : (s (outer v 7)).length=d
  unit : s (outer v 8)=enc one
  room : (xs.length+saved.length)*(2*w)≤(s (outer v 0)).length
  active : ∃tail,s (outer v 1)=packed enc xs++tail
  pivots : ∃tail,s (outer v 2)=packed enc saved++tail
  bounded : (s (outer v 2)).length≤(s (outer v 0)).length

theorem stepValue {v A w p d} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (head : A×A)
    (rs saved : List (A×A)) (s : Store ((v+32)+32)) (h : Data K params enc one w d p (head::rs) saved s)
    (remaining : (s (outer v 4)).length=rs.length) :
    let updated := rs.map (ops.dividedValue (DifferenceProgram.reciprocal ops one d p) head)
    Data K params enc one w d p updated (head::saved) ((step K).proc.result s) := by
  let t := (save v).proc.result s
  let u := (refresh K).proc.result t
  let ns := rs.map (ops.dividedValue (DifferenceProgram.reciprocal ops one d p) head)
  let cap := (s (outer v 0)).length
  have sz : ns.length=rs.length := by simp [ns]
  have space : (ns.length+(head::saved).length)*(2*w)≤cap := by
    rw [sz,List.length_cons]
    have eq : rs.length+(saved.length+1)=(head::rs).length+saved.length := by simp; omega
    rw [eq]; exact h.room
  have changed (j : Reg) (e : j=0 ∨ j=1 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8) :
      t (outer v j)=s (outer v j) := (save v).frame _ (by
        rw [saveWrites]; rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide)) s
  have keep (j : Reg) (e : j=0 ∨ j=2 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8) :
      u (outer v j)=t (outer v j) := (refresh K).frame _ (by
        rw [refreshPorts]; rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) t
  have same (j : Reg) (e : j=0 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8) : u (outer v j)=s (outer v j) := by
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> exact (keep _ (by decide)).trans (changed _ (by decide))
  obtain ⟨tail,in_⟩ := h.active
  obtain ⟨suffix,old⟩ := h.pivots
  have raw : s (outer v 1)=DividedSweep.pairBytes enc head++(packed enc rs++tail) := by
    simpa only [packed,List.flatMap_cons,List.append_assoc] using in_
  have rowlen : (DividedSweep.pairBytes enc head).length=2*w := by simp [DividedSweep.pairBytes,fixed,two_mul]
  have enough : (packed enc (head::saved)).length≤cap := by
    rw [packLength enc fixed]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans space
  have saveval := saveValue s
  rw [h.width,raw,←rowlen,WordChunk.readPrefix,old,←List.append_assoc] at saveval
  change t (outer v 2)=WordChunk.padded cap (packed enc (head::saved)++suffix) at saveval
  rw [paddedPrefix _ _ _ enough] at saveval
  have env (i : Fin v) (hi : i∈K.settings) : t (parameter i)=params i :=
    ((save v).frame (parameter i) (by simp [saveWrites]) s).trans (h.env i hi)
  have new := refreshValue K params ops enc fixed valid one head rs tail t env
    ((changed 1 (by decide)).trans raw) ((congrArg List.length (changed 5 (by decide))).trans h.width)
    ((congrArg List.length (changed 4 (by decide))).trans remaining) ((changed 8 (by decide)).trans h.unit)
    ((congrArg List.length (changed 6 (by decide))).trans h.prec) ((congrArg List.length (changed 7 (by decide))).trans h.degree)
  change u (outer v 1)=WordChunk.padded (t (outer v 0)).length (packed enc ns) at new
  rw [changed 0 (by decide)] at new
  have roomNew : (packed enc ns).length≤cap := by
    rw [packLength enc fixed]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans space
  have newPrefix := paddedPrefix (packed enc ns) [] cap roomNew
  rw [List.append_nil] at newPrefix
  have capEq : (u (outer v 0)).length=cap := congrArg List.length (same 0 (by decide))
  refine ⟨fun i hi=>((refresh K).frame _ (parametersSafe K i hi) t).trans (env i hi),
    (congrArg List.length (same 5 (by decide))).trans h.width,(congrArg List.length (same 6 (by decide))).trans h.prec,
    (congrArg List.length (same 7 (by decide))).trans h.degree,(same 8 (by decide)).trans h.unit,capEq ▸ space,
    ⟨_,new.trans newPrefix⟩,⟨_,(keep 2 (by decide)).trans saveval⟩,?_⟩
  have exactSize : (t (outer v 2)).length=cap := (congrArg List.length (saveValue s)).trans (WordChunk.length _ _)
  rw [show (step K).proc.result s (outer v 2)=_ from keep 2 (by decide),exactSize]
  exact capEq.ge

end Ssc.D1.PivotTable


