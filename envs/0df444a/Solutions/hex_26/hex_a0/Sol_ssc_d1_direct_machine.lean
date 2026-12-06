-- Prove2me | solution 1 for ssc_d1_direct_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:17.355128+00:00
-- url     : https://prove2.me/submissions/19807c95-1f37-4fcf-af86-fbc60d386aa0

import Definitions.hex_66.hex_0b.Def_SscRootDriver
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Theorems.hex_3c.hex_15.Thm_ssc_d1_root_leaf_value
import Theorems.hex_fc.hex_58.Thm_ssc_d1_machine_leaf
import Theorems.hex_57.hex_5c.Thm_ssc_tm_bounded_workflow

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

namespace D1RootMachine

private theorem initialBound {k} (word : List Symbol) : Fits (initialBanks k word) (2*word.length) := by
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · simpa [initialBanks,←binary_length word,binaryTape] using (Nat.le_refl ((word.flatMap symbolBits).length))
  · simp [initialBanks]

theorem amount (N b : ℕ) (large : 2≤N) :
    2*N≤N^(b+2) ∧ N^b≤N^(b+2) := by
  have square : 2*N≤N^2 := by rw [pow_two]; exact Nat.mul_le_mul_right N large
  have m : 1≤N := by omega
  exact ⟨square.trans (Nat.pow_le_pow_right m (by omega)),Nat.pow_le_pow_right m (by omega)⟩

end D1RootMachine

set_option maxRecDepth 8192
attribute [local irreducible] RootDriver.prepare RootDriver.finish LeafMachine.routine

/-- A single four-symbol TM directly contracts the original input graph. Space is polynomial
and the time includes the number of edge assignments and the cost of one native entry call. -/
theorem solution (C A b vdeg : ℕ) (density : 0<C) {q} (M : Machine q) :
    ∃ (states : ℕ) (solver : Machine states) (D : ℕ),
      ∀ (I : Input) (entry : Entry I),Admissible C vdeg I → Evaluates M A b I entry →
        let N := I.s+(encode I).length+2
        ∃ t≤N^D*2^(ReachableLeaf.originalWidth A I.s+I.edges),
          HaltsUsing solver (encode I) (fun bits=>bits=record I (value I entry)) t (N^D) := by
  obtain ⟨d0,leaf⟩ := ssc_d1_machine_leaf M
  obtain ⟨D,visit⟩ := windowRun RootDriver.inner (RootDriver.prepare C) (LeafMachine.routine M) RootDriver.finish
    (RootDriver.openPoly C) RootDriver.closePoly d0
  let r := RootDriver.run C M
  let k0 := RootDriver.Size-1
  obtain ⟨states,solver,F,physical⟩ := ssc_tm_bounded_workflow (k:=k0) r ((b+2)*D)
  refine ⟨states,solver,F,?_⟩
  intro I entry adm ev
  let word := encode I
  let N := I.s+word.length+2
  let B := N^(b+2)
  let W := ReachableLeaf.originalWidth A I.s
  let s : Store RootDriver.Size := initialBanks k0 word
  have big : 2≤N := by dsimp [N]; omega
  have length_ : word.length≤N := by dsimp [N]; omega
  have ⟨double,allow⟩ := D1RootMachine.amount N b big
  have cap : 2≤B := by dsimp [B]; omega
  have fit := fits_mono (D1RootMachine.initialBound (k:=k0) word) ((Nat.mul_le_mul_left 2 length_).trans double)
  have h := RootDriver.prepared C I s (by simp [s,word,initialBanks])
  obtain ⟨d,k,p,w,mon,len,initial,modulus,ans⟩ := ssc_d1_root_leaf_value C vdeg density I entry adm
  let G := GraphRows.root k I entry w mon
  let refs := RootFrame.refs I d k
  let low := fun v=>RingCode.bitVector (p:=v) w
  let x := (RootDriver.prepare C).proc.result s
  let ins := x ∘ RootDriver.inner
  let result := leafBlock mon d k (p+1) (low (p+1)) G
  let post (o : Store LeafInstall.Size) := o (LeafInstall.outer 31)=(TapeCodec.block d k (p+1)).write result
  have semantics (i) (bits) : (refs i).value mon low G bits=G.entryOf i bits := by cases i <;> rfl
  have proper : ∀row∈GraphRows.rows G refs,VertexCall.WellFormed I row.1.length row.2 ∧ VertexCall.exponent W row.2≤W := by
    apply ReachableLeaf.allRows G refs (fun ar tag=>VertexCall.WellFormed I ar tag ∧ VertexCall.exponent W tag≤W)
    intro i; cases i <;> exact ⟨rfl,le_rfl⟩
  have input : ins (LeafInstall.outer 0)=G.frameBits refs++[] := by rw [List.append_nil]; exact h.raw.trans (RootFrame.exactFrame k I entry w mon)
  have call (H : ℕ) (BH : B≤H) (large : 2≤H) (ready : Fits ins H) :
      ∃ u o,u≤H^d0*2^(W+I.edges) ∧ (LeafMachine.routine M).Returns (H^d0)
        (ListRegisterProgram.wordStore ins) u (ListRegisterProgram.wordStore o) ∧ post o := by
    obtain ⟨u,o,bound,tr,output⟩ := leaf I entry ev w mon p W G refs [] ins H semantics proper adm.2.1 len
      (ReachableLeaf.originalEnough A I.s) (allow.trans BH) large ready input h.original (h.modulus.trans modulus)
      (h.order.trans len) (h.precision.trans initial) h.baseline
    exact ⟨u,o,bound,tr,output.value⟩
  obtain ⟨u,o,bound,tr,output⟩ := visit (W:=W+I.edges) s post cap fit call
  let out := RootDriver.finish.proc.result (Allocation.overlay RootDriver.inner x o)
  have pow : B^D=N^((b+2)*D) := (pow_mul ..).symm
  rw [pow] at tr bound
  have trace : r.Returns (N^((b+2)*D)) (ListRegisterProgram.wordStore s) u (ListRegisterProgram.wordStore out) := tr
  obtain ⟨t,price,halt⟩ := physical word N (W+I.edges) u out big length_ (QueryLayout.cleanNetwork I) bound trace
  have blockEq : o (LeafInstall.outer 31)=(TapeCodec.block d k I.prec).write (leafBlock mon d k I.prec (low I.prec) G) := by
    rw [initial]; exact output
  have return_ := RootDriver.finished I w modulus len x o _ h blockEq
  have exact_ : out 0=record I (value I entry) := return_.trans ans
  rw [exact_] at halt
  exact ⟨t,price,halt⟩
