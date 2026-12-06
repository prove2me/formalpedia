-- Prove2me | Definitions.hex_c0.hex_7e.Def_SscPacketConvert
-- name    : SscPacketConvert
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:51.435114+00:00
-- url     : https://prove2.me/theorems/c07e03c1-8ba6-5f55-83d8-e62ec2b74318
-- title:
--   Repack a computed packet
-- statement:
--   Transfer the complete returned block to the precision used by the caller.

import Definitions.hex_6e.hex_46.Def_SscPacketValue
import Definitions.hex_11.hex_f2.Def_SscWorkflowPlacedThen
import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine

namespace Ssc.D1.PacketConvert

open WordCode WordCode.Block WordCode.Resources PacketTerm PacketCallback

abbrev Size := Scope 139+16
def sub : Fin (Scope 139) ↪ Fin Size := Fin.castAddEmb 16
def extra : Fin 16 ↪ Fin Size := Fin.natAddEmb (Scope 139)
def slots : Fin 11 ↪ Fin Size := (Fin.castAddEmb 5).trans extra
def io (j : WordPlan.Reg) := sub (bank 139 (pub 139 j))
def seed := seq (assign (slots 0) (io 20)) (assign (slots 3) (slots 2))
def close := seq seed (Allocation.place slots Repack.program)
def routine := StackCode.Workflow.placedThen sub (PacketValue.routine CoefficientMachine.tower) close

theorem poly : Poly close := poly_seq (poly_seq (assign_poly _ _) (assign_poly _ _)) (Allocation.polynomial _ Repack.polynomial)

theorem saved (s : Store Size) (o : Store (Scope 139)) (i : Fin 16) :
    Allocation.overlay sub s o (extra i)=s (extra i) := by
  apply Allocation.away
  rintro ⟨j,h⟩
  have v := congrArg Fin.val h
  change j.val=Scope 139+i.val at v
  have := j.isLt
  omega

theorem seeds (s : Store Size) :
    let a := seed.proc.result s ∘ slots
    a 0=s (io 20) ∧ a 1=s (slots 1) ∧ a 2=s (slots 2) ∧ a 3=s (slots 2) ∧ a 4=s (slots 4) := by
  simp (disch := decide) [seed,seq,assign,Function.update_apply]

theorem preserved (s : Store Size) : close.proc.result s (io 0)=s (io 0) := by
  apply close.frame
  simp [close,seed,seq,assign,Allocation.place,Finset.mem_map]
  refine ⟨by decide,by decide,?_⟩
  intro j _ h
  have eq := congrArg Fin.val h
  change Scope 139+j.val=_ at eq
  have less : (io 0).val<Scope 139 := (bank 139 (pub 139 0)).isLt
  omega

theorem output (s : Store Size) : close.proc.result s (slots 5)=Repack.program.proc.result (seed.proc.result s ∘ slots) 5 :=
  Allocation.atPort slots (seed.proc.result s) _ 5

end Ssc.D1.PacketConvert


