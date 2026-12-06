-- Prove2me | Definitions.hex_5f.hex_03.Def_SscPacketSweep
-- name    : SscPacketSweep
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:18.265508+00:00
-- url     : https://prove2.me/theorems/5f039194-d33e-53a2-8bf1-3b44a93ad500
-- title:
--   Walk the packet rows
-- statement:
--   A counted loop reads exactly the serialized rows of one assignment.

import Definitions.hex_e8.hex_ee.Def_SscPacketTerm

namespace Ssc.D1.PacketSweep

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram PacketTerm

def loop {v} (K : Kernel v) := times (aux v 17) (PacketTerm.program K) (protectedAux K 17 (by decide) (by decide))

theorem polynomial {v} (K : Kernel v) : Poly (loop K) :=
  times_poly _ _ _ (PacketTerm.polynomial K) (PacketTerm.stable K)

theorem stable {v} (K : Kernel v) : Stable (loop K) := times_stable _ _ _ (PacketTerm.stable K)

def source {A m} (codec : TapeCodec A) (pairs : List (PacketRow A m × List Bool)) :=
  pairs.flatMap (fun x=>(TapeCodec.row codec m).write x.1)

def counters {A m} (pairs : List (PacketRow A m × List Bool)) := pairs.flatMap Prod.snd

def value {A m} (ops : RingCode A) (one : A) (bits : List Bool) (state : List ℕ×A) (pairs : List (PacketRow A m × List Bool)) :=
  pairs.foldl (PacketTerm.update ops one bits) state

theorem valueLength {A m} (ops : RingCode A) (one : A) (bits : List Bool) (state : List ℕ×A) (pairs : List (PacketRow A m × List Bool)) :
    (value ops one bits state pairs).1.length=state.1.length := by
  induction pairs generalizing state with
  | nil => rfl
  | cons x xs ih => exact (ih (PacketTerm.update ops one bits state x)).trans (updateLength ..)

theorem dropGuard {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits : List Bool) (s : Store ((v+32)+24)) (next : List Bool)
    (f : PacketTerm.Frame (w:=w) (m:=m) K params ops codec one bits s) :
    PacketTerm.Frame (w:=w) (m:=m) K params ops codec one bits (Function.update s (aux v 17) next) := by
  have same (j : Fin (v+32)) := Function.update_of_ne (ca j (17:Fin 24)) next s
  exact ⟨fun j hj=>(same _).trans (f.config j hj),(same _).trans f.args,(congrArg List.length (same _)).trans f.width,
    (same _).trans f.zero,(same _).trans f.unit,(congrArg List.length (same _)).trans f.modes⟩

end Ssc.D1.PacketSweep


