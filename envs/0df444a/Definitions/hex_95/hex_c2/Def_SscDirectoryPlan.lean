-- Prove2me | Definitions.hex_95.hex_c2.Def_SscDirectoryPlan
-- name    : SscDirectoryPlan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:20.313638+00:00
-- url     : https://prove2.me/theorems/95c26ebf-6888-5191-9429-795f46ec4f55
-- title:
--   Computing the splitting plan from a network directory
-- statement:
--   Derives the phase width from the scale and depth and constructs the packing plan from the port data.

import Definitions.hex_7f.hex_a9.Def_SscRootDirectory
import Definitions.hex_0f.hex_13.Def_SscPackingPlanMachine
import Definitions.hex_a4.hex_fd.Def_SscPhaseMachine

namespace Ssc.D1.DirectoryPlan

open WordCode WordCode.WordFunction WordCode.WordProcedure PortDirectory EndpointMachine

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def layout (dir : List Bool) (a : ℕ) :=
  PackingPlanMachine.reply (PackingPlanMachine.request a (left dir) (right dir) (data dir a))

attribute [local irreducible] PackingPlanMachine.compute PackingPlanMachine.reply EndpointMachine.data
attribute [local irreducible] RootDirectory.assemble RootDirectory.directory

def makeLayout {n} {f : Store n→List Bool} {a : Store n→ℕ} (F : Routine f) (A : Number a) : Routine (fun s=>layout (f s) (a s)) :=
  let input : Routine (fun s=>PackingPlanMachine.request (a s) (left (f s)) (right (f s)) (data (f s) (a s))) :=
    framedWord A (framedWord (readLeft F) (framedWord (readRight F) (makeData F A)))
  (one PackingPlanMachine.compute input).convert (fun _=>rfl)

theorem exactLayout {l r e a : ℕ} (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e)) (ld : Fin l→List Bool)
    (rd : Fin r→List Bool) (ends : Fin e→Fin l×Fin r)
    (locL : ∀v j,j∈lp v ↔ v=(ends j).1) (locR : ∀v j,j∈rp v ↔ v=(ends j).2) (room : packetCopies e a*4096^a*2^a≤3*e) :
    layout (envelope e l r (side lp ld) (side rp rd)) a=PackingPlanMachine.answer (a:=a) ends := by
  have one : 0<packetCopies e a := Nat.zero_lt_succ _
  have small : 64^a≤3*e := calc
    64^a ≤ 4096^a := Nat.pow_le_pow_left (by decide) _
    _ ≤ packetCopies e a*4096^a := Nat.le_mul_of_pos_left _ one
    _ ≤ packetCopies e a*4096^a*2^a := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    _ ≤ _ := room
  have dims := EndpointMachine.fields e l r (side lp ld) (side rp rd)
  unfold layout
  rw [dims.2.1,dims.2.2.1,EndpointMachine.table lp rp ld rd ends locL locR small]
  exact PackingPlanMachine.result ends room

def widthOp := exportWord (n:=2) (t:=3) PhaseMachine.program 3

theorem widthOutput (s : Store 2) :
    (widthOp.eval s).length=packetLogSize (s 0).length (s 1).length :=
  (PhaseMachine.computed (WordProcedure.initial 3 s)).2

def phase {n} {f d : Store n→ℕ} (F : Number f) (D : Number d) :
    Number (fun s=>packetLogSize (Nat.clog 2 ((f s-1)+1)) (d s)) :=
  let lg := size (one (checked UnaryArithmetic.logPlusOne) (PlacementArithmetic.predWord F))
  (size (two (checked widthOp) lg D)).convert (fun s=>by
    apply congrArg natWord
    change (widthOp.eval ![natWord (List.replicate (Nat.clog 2 ((natWord (f s-1)).length+1)) false).length,natWord (d s)]).length=_
    rw [widthOutput]; simp)

def rootLayout (x : List Bool) :=
  layout (RootDirectory.directory x) (packetLogSize (Nat.clog 2 (((RootDirectory.field x 1).length-1)+1)) 0)

noncomputable def fromInput : Routine (fun s : Store 1=>rootLayout (s 0)) :=
  let X := argument (0:Fin 1)
  makeLayout (RootDirectory.assemble X) (phase (size (RootDirectory.getField 1 X)) (constant 0))

end Ssc.D1.DirectoryPlan


