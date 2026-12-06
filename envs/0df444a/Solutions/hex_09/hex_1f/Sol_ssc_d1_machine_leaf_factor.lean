-- Prove2me | solution 1 for ssc_d1_machine_leaf_factor
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:48.560945+00:00
-- url     : https://prove2.me/submissions/26857802-2f62-435e-97d7-7f2c42bcedd9

import Definitions.hex_eb.hex_04.Def_SscLeafLedger
import Theorems.hex_eb.hex_50.Thm_ssc_d1_machine_vertex
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 4096
attribute [local irreducible] VertexCall.routine CoefficientMachine.tower LeafProduct.finish

/-- Consume one complete vertex and multiply its value into the current assignment
product. The next iteration starts with the same bound on every live register. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (row : Row n I.left I.right d k) (x : Fin n→Bool) (tail : List Bool) (z : SampleBlock d k q) (s : Store LeafProduct.Size) (B : ℕ),
    let low := RingCode.bitVector (p:=q) w
    let ops := RingCode.tower (t:=k) q low
    let c := TapeCodec.block d k q
    let params := CoefficientMachine.parameters d k q low
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → VertexCall.InputWords I w x k q (s ∘ vertex) → VertexCall.WellFormed I row.1.length row.2 →
    s (data 0)=row.2.withPorts row.1++tail → Config params s → s (reg 0)=c.write z →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤B^D*2^(VertexCall.exponent W row.2) ∧
      (body M).Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Preserves s out ∧ Config params out ∧ out counter=(s counter).tail ∧ out (data 0)=tail ∧
      out (reg 0)=c.write (ops.mul z (factor I entry w mon q x row)) := by
  obtain ⟨d0,evaluate⟩ := ssc_d1_machine_vertex M
  obtain ⟨D,end_⟩ := placedThenRun vertex (VertexCall.routine M) LeafProduct.finish finishPoly d0
  refine ⟨D,?_⟩
  intro n d k q A b W I entry ev w mon row x tail z s B low ops c params pos ell wtime size big fits env well input cfg acc
  let f := factor I entry w mon q x row
  obtain ⟨t,o,ht,tr,correct⟩ := evaluate I entry ev w mon row.2 row.1 x tail (s ∘ vertex) B pos ell wtime size big
    (fun i=>fits _) env well input
  obtain ⟨u,hu,p⟩ := end_ s o big fits ht tr
  let a := Allocation.overlay vertex s o
  let out := LeafProduct.finish.proc.result a
  have tailSize : tail.length≤B := by have h := fits (data 0); rw [input,List.length_append] at h; omega
  have valSize : (c.write f).length≤B := by
    have h := fits (reg 0); rw [acc] at h; change ((TapeCodec.block d k q).write f).length≤B
    rw [width]; change ((TapeCodec.block d k q).write z).length≤B at h; rwa [width] at h
  have localFit : Fits o B := VertexCall.bounded correct (fun i=>fits _) tailSize valSize
  have safe : Fits out B := finishStable B a big (overlayFits vertex s o fits localFit)
  have conf : Config params a := fun i h=>(ringBefore s o _).trans (cfg i h)
  have l : a (reg 0)=c.write z := (ringBefore s o _).trans acc
  have r : a (data 7)=c.write f := (Allocation.atPort vertex s o (VertexCall.arg 7)).trans correct.coefficient
  obtain ⟨config_,product⟩ := calculated params ops c (ssc_d1_tower_arithmetic d k q low) a z f conf l r
  have how : out counter=(s counter).tail := (count a).trans (congrArg List.tail (extraBefore s o 0))
  have next : out (data 0)=tail := (rest (s:=a) (VertexCall.arg 0)).trans ((Allocation.atPort vertex s o _).trans correct.cursor)
  exact ⟨u,out,hu,p,safe,saved correct,config_,how,next,product⟩
