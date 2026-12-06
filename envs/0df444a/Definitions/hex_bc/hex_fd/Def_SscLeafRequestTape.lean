-- Prove2me | Definitions.hex_bc.hex_fd.Def_SscLeafRequestTape
-- name    : SscLeafRequestTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:27.542189+00:00
-- url     : https://prove2.me/theorems/bcfd5329-a52a-57a8-a185-1d6d298bd834
-- title:
--   Arguments of a suspended leaf call
-- statement:
--   Decode the graph directory, coefficient precision, extension and original input from a leaf request.

import Definitions.hex_29.hex_45.Def_SscLeafReturn
import Definitions.hex_81.hex_3c.Def_SscNodeStore
import Definitions.hex_71.hex_23.Def_SscBirthDirectory

namespace Ssc.D1.LeafRequestTape

open WordCode WordFunction WordRecords OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 7000
set_option maxHeartbeats 800000
attribute [local irreducible] LeafBridge.work DirectoryFrame.frame

def request (dir : List Bool) (p : ℕ) (trail : List Bool) :=
  ReturnStack.state 1 (framed dir (natWord p)) trail

private theorem rawSlots (env raw : List Bool) (i : Fin 6) :
    (LeafBridge.arguments i).value ![env,raw]=(![DirectoryFrame.frame (start (ReturnStack.body raw)),
      PackingPair.index 6 env,PackingPair.index 0 env,PackingPair.index 1 env,rest (ReturnStack.body raw),PackingPair.index 5 env] : Store 6) i := by
  fin_cases i <;> rfl

theorem slots (ctx : NodeStore.Parameters) (dir : List Bool) (p : ℕ) (tail : List Bool) (i : Fin 6) :
    (LeafBridge.arguments i).value ![packed ctx.fields,request dir p tail]=
      (![DirectoryFrame.frame dir,ctx.body,ctx.modulus,natWord ctx.levels,natWord p,natWord ctx.initial] : Store 6) i := by
  have req : ReturnStack.body (request dir p tail)=framed dir (natWord p) := (ReturnStack.readState ..).2.1
  have body : PackingPair.index 6 (packed ctx.fields)=ctx.body := PackingScore.atIndex ctx.fields (6:Fin 7)
  have mod_ : PackingPair.index 0 (packed ctx.fields)=ctx.modulus := PackingScore.atIndex ctx.fields (0:Fin 7)
  have ell : PackingPair.index 1 (packed ctx.fields)=natWord ctx.levels := PackingScore.atIndex ctx.fields (1:Fin 7)
  have root : PackingPair.index 5 (packed ctx.fields)=natWord ctx.initial := PackingScore.atIndex ctx.fields (5:Fin 7)
  exact (rawSlots (packed ctx.fields) (request dir p tail) i).trans (by
    simp only [req,(split dir (natWord p)).1,(split dir (natWord p)).2,body,mod_,ell,root])

theorem writes (ctx : NodeStore.Parameters) (dir : List Bool) (p : ℕ) (tail tag : List Bool) (i : Fin 6) :
    let input := LeafBridge.bank (packed ctx.fields) (request dir p tail) tag
    LeafBridge.setup.code.proc.result input (LeafBridge.inner (LeafInstall.outer (LeafBridge.locals i)))=
      (![DirectoryFrame.frame dir,ctx.body,ctx.modulus,natWord ctx.levels,natWord p,natWord ctx.initial] : Store 6) i :=
  (LeafBridge.setupFields _ _ _ i).trans (slots ctx dir p tail i)

theorem done_ (dir : List Bool) (p : ℕ) (trail ans : List Bool) :
    LeafBridge.outState (request dir p trail) ans=ReturnStack.state 2 ans trail := by
  change ReturnStack.state 2 ans (ReturnStack.suffix (request dir p trail))=_
  exact congrArg (ReturnStack.state 2 ans) (ReturnStack.readState 1 (framed dir (natWord p)) trail).2.2

end Ssc.D1.LeafRequestTape


