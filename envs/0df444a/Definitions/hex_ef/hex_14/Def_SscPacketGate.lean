-- Prove2me | Definitions.hex_ef.hex_14.Def_SscPacketGate
-- name    : SscPacketGate
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:04.337522+00:00
-- url     : https://prove2.me/theorems/ef1411dc-c506-5efd-9310-da5303217705
-- title:
--   Admit completed assignments
-- statement:
--   A zero-residual test gates addition of a row product to the accumulator.

import Definitions.hex_e8.hex_ee.Def_SscPacketTerm
import Definitions.hex_9d.hex_a6.Def_SscPacketSweepAlgebra

namespace Ssc.D1.PacketGate

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram PacketTerm

def slots : Fin 5 ↪ Fin 24 := ⟨![2,11,12,14,15],by decide⟩
def test : Block 24 := seq (assign 11 4) (seq (Block.tail 11) (Allocation.place slots WordChunk.program))

theorem testStable : Stable test := growth_seq (assign_stable _ _) (growth_seq (tail_stable _) (Allocation.growth slots WordChunk.stable))
theorem testPoly : Poly test := poly_seq (assign_poly _ _) (poly_seq (tail_poly _) (Allocation.polynomial slots WordChunk.polynomial))

theorem tested (s : Store 24) (xs : List ℕ) (m : ℕ) (input : s 2=TargetDebit.encoding xs) (size : xs.length=m)
    (cap : (s 4).length=m+1) : test.proc.result s 2=[] ↔ PacketSweep.accepted xs=true := by
  let a := (assign (11:Fin 24) 4).proc.result s
  let b := (Block.tail (11:Fin 24)).proc.result a
  have first : a 11=s 4 := copyValue _ _ _
  have width : (b 11).length=m := by
    change (a 11).tail.length=m; rw [List.length_tail,first,cap]; omega
  have raw : b 2=TargetDebit.encoding xs := ((Block.tail (11:Fin 24)).frame 2 (by decide) a).trans
    (((assign (11:Fin 24) 4).frame 2 (by decide) s).trans input)
  have result := (Allocation.atPort slots b (WordChunk.program.proc.result (b ∘ slots)) 0).trans (WordChunk.run (b ∘ slots)).2.1
  change test.proc.result s 2=(b 2).drop (b 11).length at result
  rw [result,width,raw,PacketSweep.acceptByLength xs m size]

def sumCmd := Cmd.ring .add 19 19 20

def add {v} (K : Kernel v) : Block ((v+32)+24) :=
  seq (assign (pub v 19) (aux v 18)) (seq (assign (pub v 20) (aux v 3))
    (seq (Allocation.place (core v) (call K sumCmd)) (assign (aux v 18) (pub v 19))))

def choose {v} (K : Kernel v) : Block ((v+32)+24) := branch (aux v 2) (add K) skip skip

def program {v} (K : Kernel v) := seq (Allocation.place (aux v) test) (choose K)

theorem stable {v} (K : Kernel v) : Stable (program K) := by
  have addition : Stable (add K) := growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _)
    (growth_seq (Allocation.growth _ (KernelIterations.ringStable K .add 19 19 20)) (assign_stable _ _)))
  exact growth_seq (Allocation.growth _ testStable) (branch_growth _ addition stable_skip stable_skip)

theorem polynomial {v} (K : Kernel v) : Poly (program K) := by
  have addition : Poly (add K) := poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (Allocation.polynomial _ (callPoly K sumCmd)) (assign_poly _ _)))
  exact poly_seq (Allocation.polynomial _ testPoly) (branch_poly _ addition poly_skip poly_skip)

theorem preserved {v} (K : Kernel v) (j : Fin 24) (unused : j∉test.writes) (ne : j≠18) :
    aux v j∉(program K).writes := by
  simp [program,choose,add,seq,assign,skip,branch,Allocation.place,Finset.mem_map,pub,unused,ne]

theorem addRun {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (one : A) (bits : List Bool) (s : Store ((v+32)+24))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits s) (x y : A)
    (left : s (aux v 18)=codec.write x) (right : s (aux v 3)=codec.write y) :
    let t := (add K).proc.result s
    Frame (w:=w) (m:=m) K params ops codec one bits t ∧ t (pub v 0)=s (pub v 0) ∧ t (aux v 18)=codec.write (ops.add x y) := by
  let a := (assign (pub v 19) (aux v 18)).proc.result s
  let b := (assign (pub v 20) (aux v 3)).proc.result a
  let c := (Allocation.place (core v) (call K sumCmd)).proc.result b
  let t := (assign (aux v 18) (pub v 19)).proc.result c
  have a19 : a (pub v 19)=codec.write x := (copyValue _ _ s).trans left
  have a3 : a (aux v 3)=s (aux v 3) := Function.update_of_ne (auxPub 3 19) ..
  have b19 : b (pub v 19)=codec.write x := (Function.update_of_ne ((pub v).injective.ne (by decide : (19:Reg)≠20)) _ _).trans a19
  have b20 : b (pub v 20)=codec.write y := (copyValue _ _ a).trans (a3.trans right)
  have env : Agrees K.settings ((b ∘ core v) ∘ internal v) params := by
    intro j hj
    have e := (core v).injective.ne (ip j 20)
    have d := (core v).injective.ne (ip j 19)
    exact (Function.update_of_ne e _ _).trans ((Function.update_of_ne d _ _).trans (frame.config j hj))
  have rc := runOne K params ops codec.write valid (s:=b ∘ core v) (x:=(b ∘ core v) ∘ publicPort v)
    ⟨fun _=>rfl,env⟩ (One.ring x y .add 19 19 20 b19 b20)
  have at_ (j : Fin (v+32)) : c (core v j)=(call K sumCmd).proc.result (b ∘ core v) j :=
    Allocation.atPort (core v) b _ j
  have after_ (j : Fin (v+32)) : t (core v j)=c (core v j) := Function.update_of_ne (ca j 18) ..
  have stay (j : Reg) (h : j≠19) (g : j≠20) : t (pub v j)=s (pub v j) :=
    (after_ _).trans ((at_ _).trans (((call K sumCmd).frame _ (by rw [callWrites]; exact h) _).trans
      ((Function.update_of_ne ((pub v).injective.ne g) _ _).trans (Function.update_of_ne ((pub v).injective.ne h) _ _))))
  have form : Frame (w:=w) (m:=m) K params ops codec one bits t :=
    ⟨fun j hj=>(after_ _).trans ((at_ _).trans (rc.settings j hj)),(stay 1 (by decide) (by decide)).trans frame.args,
      (congrArg List.length (stay 2 (by decide) (by decide))).trans frame.width,(stay 3 (by decide) (by decide)).trans frame.zero,
      (stay 8 (by decide) (by decide)).trans frame.unit,(congrArg List.length (stay 10 (by decide) (by decide))).trans frame.modes⟩
  have val : c (pub v 19)=codec.write (ops.add x y) := (at_ _).trans ((rc.visible 19).trans (Function.update_self ..))
  exact ⟨form,stay 0 (by decide) (by decide),(copyValue (aux v 18) (pub v 19) c).trans val⟩

end Ssc.D1.PacketGate


