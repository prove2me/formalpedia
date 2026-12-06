-- Prove2me | Definitions.hex_c6.hex_25.Def_SscFamilyFoldRound
-- name    : SscFamilyFoldRound
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:26.430793+00:00
-- url     : https://prove2.me/theorems/c625718f-db43-5c64-80e0-355f5e0afe77
-- title:
--   A single enumeration round
-- statement:
--   Connect the visitor and the next pivot query with an exact state invariant.

import Definitions.hex_71.hex_05.Def_SscFamilyFold
import Definitions.hex_c3.hex_93.Def_SscCursorCost

namespace Ssc.FamilyFold

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

theorem rawFit {B : ℕ} (u v w : List Bool) (hu : u.length≤B) (hv : v.length≤B) (hw : w.length≤B) :
    Fits (threeWords u v w) B := RecursiveDriver.fit3 hu hv hw

theorem frameFit {H : ℕ} {cfg cur acc tag : List Bool}
    (cfgFits : cfg.length≤H) (wordFits : 2*cur.length+1+acc.length≤H) (tagFits : tag.length≤H) :
    Fits (frame cfg cur acc tag) H :=
  rawFit _ _ _ cfgFits (by rw [DirectoryBudget.frameLength]; exact wordFits) tagFits

theorem round (P V : Program) (o v : ℕ) : ∃e,∀{m B search cost : ℕ}
    (ctx env acc value : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)),
    2≤B → ctx.length≤B → env.length≤B → acc.length≤B → value.length≤B → m≤B → ell≤B → 0<search → 0<cost →
    CursorTask.Oracle P o B search ctx F ell →
    Executes V v B cost (threeWords env (write S) acc) (threeWords env (write S) value) →
    let cfg := layout (CursorTask.config ctx ell) env
    let r := FamilyCursor.next (small F ell) S
    Executes (body P V) e B (cost+search) (frame cfg (write S) acc [true]) (frame cfg (nextMask r) value (nextFlag r)) := by
  obtain ⟨a,visitOp⟩ := invokeRun visitCode continueCode V v
  obtain ⟨d,cursorOp⟩ := CursorTask.run P o
  obtain ⟨b,askOp⟩ := invokeRun cursorCode advanceCode (CursorTask.program P) d
  obtain ⟨e,both⟩ := sequenceRun (invoke visitCode continueCode V)
    (invoke cursorCode advanceCode (CursorTask.program P)) a b
  refine ⟨6*e,?_⟩
  intro m B search cost ctx env acc value F ell S big ctxFits envFits accFits valFits hm hel pos costPos oracle callback cfg r
  let H := B^6
  let csr := CursorTask.config ctx ell
  have cap : 16*(B+1)≤H := CursorTask.roomy B big
  have wide : B≤H := by omega
  have cursorLen : csr.length≤3*B+1 := by
    change (framed ctx (natWord ell)).length≤_; rw [DirectoryBudget.frameLength,lengthNat]; omega
  have cfgLen : cfg.length≤7*B+3 := by
    change (framed csr env).length≤_; rw [DirectoryBudget.frameLength]; omega
  have maskLen : (write S).length=m := by simp [write]
  have outLen : (CursorWord.packOpt r).length≤m+1 := by cases r <;> simp [CursorWord.packOpt,write]
  have initial : Fits (frame cfg (write S) acc [true]) H := frameFit (by omega) (by omega) (by change 1≤H; omega)
  have middle : Fits (frame cfg (write S) value [true]) H := frameFit (by omega) (by omega) (by change 1≤H; omega)
  have fitVisit (x : List Bool) (hx : x.length≤B) : Fits (threeWords env (write S) x) H :=
    rawFit _ _ _ (by omega) (by omega) (by omega)
  have visitPair : (framed env csr).length≤H := by rw [DirectoryBudget.frameLength]; omega
  have savedVisit (x : List Bool) (hx : x.length≤B) := fitsWrapped _ csr (fitVisit x hx) visitPair
  have guest := liftBase callback wide
  have vDone := visitOp _ _ _ csr (big.trans wide) costPos initial (fitVisit acc accFits) (fitVisit value valFits)
    (savedVisit acc accFits) (savedVisit value valFits) (by omega) (visit csr env (write S) acc [true]) guest
  rw [visited] at vDone
  let saved := framed env value
  have memLen : saved.length≤3*B+1 := by change (framed env value).length≤_; rw [DirectoryBudget.frameLength]; omega
  have cursorPair : (framed csr saved).length≤H := by rw [DirectoryBudget.frameLength]; omega
  have inFit : Fits (threeWords csr (write S) []) H := rawFit _ _ _ (by omega) (by omega) (Nat.zero_le _)
  have outFit : Fits (threeWords csr (CursorWord.packOpt r) []) H := rawFit _ _ _ (by omega) (by omega) (Nat.zero_le _)
  have cRun := liftBase (cursorOp ctx F ell S big ctxFits hm hel pos oracle) wide
  have cDone := askOp _ _ _ saved (big.trans wide) pos middle inFit outFit (fitsWrapped _ saved inFit cursorPair)
    (fitsWrapped _ saved outFit cursorPair) (by omega) (ask csr env (write S) value [true]) cRun
  change Executes _ _ _ _ _ (afterCursor (TapeCall.wrapped (threeWords csr (CursorWord.packOpt r) []) (framed env value))) at cDone
  rw [fed] at cDone
  exact rescale (e:=6) (both (big.trans wide) initial middle vDone cDone)

end Ssc.FamilyFold


