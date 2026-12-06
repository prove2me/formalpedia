-- Prove2me | solution 1 for ssc_d1_machine_leaf_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:29.89619+00:00
-- url     : https://prove2.me/submissions/0a8bc244-c1d7-4010-8982-b084966b5334

import Definitions.hex_67.hex_2e.Def_SscLeafContext
import Theorems.hex_4b.hex_73.Thm_ssc_d1_machine_leaf_product
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 4096
attribute [local irreducible] LeafProduct.program CoefficientMachine.tower

/-- Execute one leaf assignment on the shared tape, retaining its running sum, the
immutable graph header and the binary counter for the following assignment. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (rows : List (Row n I.left I.right d k)) (tail : List Bool) (E j : ℕ) (s : Store LeafProduct.Size) (B : ℕ),
    let c := TapeCodec.block d k q
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → Header I w q rows tail s →
    (∀r∈rows,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    s (reg 4)=c.write (prefixSum I entry w mon q rows j) → (s (extra 3)).length=n → bitsValue (s (extra 3))=j →
    ∃ (t : ℕ) (out : Store LeafProduct.Size),t≤B^D*2^E ∧
      (term M).Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Header I w q rows tail out ∧ out (data 0)=tail ∧ out (extra 3)=s (extra 3) ∧
      out (reg 4)=c.write (prefixSum I entry w mon q rows (j+1)) := by
  obtain ⟨a,open_⟩ := Bracket.measure reset resetPoly
  obtain ⟨f,finish⟩ := Bracket.measure collect plusPoly
  obtain ⟨d0,prod⟩ := ssc_d1_machine_leaf_product M
  obtain ⟨D,power⟩ := boundedSum a d0 f
  refine ⟨D,?_⟩
  intro n d k q A b W I entry ev w mon rows tail E j s B c pos order wtime size big fit h proper sum len rank
  let p := reset.proc.result s
  let x := assignment n j
  let low := RingCode.bitVector (p:=q) w
  let params := CoefficientMachine.parameters d k q low
  let ops := RingCode.tower (t:=k) q low
  let unit := RingCode.towerScalar (t:=k) low 1
  have start := sources s
  have header : Header I w q rows tail p := h.copy (resetInput s) (resetConfig h.config)
  have raw : s (extra 3)=List.ofFn x := by
    have i := ChunkChoice.reencode (s (extra 3))
    rw [len,rank] at i
    exact i.symm.trans (assignmentWord n j).symm
  have ctrl : (p counter).length=rows.length := (congrArg List.length start.2.1).trans h.count
  obtain ⟨v,o,price,tr,occupied,saved,cfg,_,next,product⟩ := prod I entry ev w mon rows x tail unit E p B pos order wtime size big
    (resetStable B s big fit) (header.environment x (start.2.2.1.trans raw)) proper (start.1.trans h.stream) ctrl header.config (start.2.2.2.trans h.unit)
  have hold : Header I w q rows tail o := header.copy (productInput saved) cfg
  have savedSum : o (reg 4)=c.write (prefixSum I entry w mon q rows j) :=
    (saved.rings 4 (by decide) (by decide)).trans ((resetFree s _ (by decide) (by decide) (by decide) (by decide)).trans sum)
  obtain ⟨endCfg,answer⟩ := addAt params ops c (ssc_d1_tower_arithmetic d k q low) o (prefixSum I entry w mon q rows j)
    (total I entry w mon q rows j) cfg savedSum product
  let out := collect.proc.result o
  have budget := power B big
  have openCost := (open_ B s big fit).1
  have closeCost := (finish B o big occupied).1
  have firstSize := packedSize s fit
  have lastSize := packedSize o occupied
  obtain ⟨u,hu,first⟩ := wordReturns reset.proc s (B:=B^D) (by omega)
  obtain ⟨z,hz,last⟩ := wordReturns collect.proc o (B:=B^D) (by omega)
  have bounded : max (B^d0) ((LeafProduct.Size+3)*(B+1)+1)≤B^D := by omega
  have after_ := sequenceReturns (LeafProduct.program M) (StackCode.Workflow.word collect.proc) (widen _ tr bounded) last
  rw [max_self] at after_
  have all_ := sequenceReturns (StackCode.Workflow.word reset.proc) _ first after_
  rw [max_self] at all_
  have num : rows.length≤B := by rw [←h.count]; exact fit _
  have factor3 : 3≤3*2^E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 (Nat.one_le_two_pow (n:=E))
  have more : (B^d0*2^E+3)*rows.length≤((B^d0+3)*B)*2^E := calc
    _ ≤ ((B^d0+3)*2^E)*B := Nat.mul_le_mul (by rw [Nat.add_mul]; omega) num
    _ = _ := by ring
  let overhead := B^a+B^f+8
  have misc : overhead≤overhead*2^E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead (Nat.one_le_two_pow (n:=E))
  have time_ : u+1+(v+1+(z+1)+1)≤B^D*2^E := calc
    _ ≤ overhead+((B^d0+3)*B)*2^E := by dsimp only [overhead]; omega
    _ ≤ overhead*2^E+((B^d0+3)*B)*2^E := Nat.add_le_add_right misc _
    _ = (overhead+(B^d0+3)*B)*2^E := (Nat.add_mul ..).symm
    _ ≤ B^D*2^E := Nat.mul_le_mul_right _ (by dsimp only [overhead]; omega)
  have kept : out (extra 3)=s (extra 3) := (afterExtra o 3).trans
    ((saved.side 3 (by decide)).trans (resetFree s _ (by decide) (by decide) (by decide) (by decide)))
  exact ⟨_,out,time_,all_,plusStable B o big occupied,hold.copy (afterAdd o) endCfg,(afterVertex o _).trans next,kept,answer⟩
