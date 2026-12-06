-- Prove2me | solution 1 for ssc_d1_callable_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:00.253544+00:00
-- url     : https://prove2.me/submissions/06fd0204-d8e1-4c26-9c61-b1163f2e7c61

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_e7.hex_bc.Thm_ssc_tm_stack_subcall

open Ssc Ssc.D1 Ssc.StackCode Ssc.NativeStack

theorem solution {k q : ℕ} (p : Ports k) (M : Machine q) (bank : Banks k)
    (A b : ℕ) (I : Input) (entry : D1.Entry I) (machine : Evaluates M A b I entry)
    (v : Vertex I) (args : List Bool) (len : args.length=(ports I v).length) :
    let n := I.s+(encode I).length+2
    ∃ u, Run (call p M) ((pack bank).length+8*n^b+10)
      (.enter,frame p bank [] (bodyBits (query I v args))) u
      (.done,frame p bank [] (record I (entry v args))) ∧
      (u:ℝ)≤4*((n:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)))+7*(n:ℝ)^b+10 := by
  obtain ⟨t,halt,time⟩ := machine v args len
  obtain ⟨bits,correct,u,bound,actual⟩ := ssc_tm_stack_subcall p M bank _ _ _ _ halt
  subst bits
  refine ⟨u,actual,?_⟩
  have h : (u:ℝ)≤4*(t:ℝ)+7*((I.s+(encode I).length+2:ℕ):ℝ)^b+10 := by exact_mod_cast bound
  linarith
