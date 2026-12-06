-- Prove2me | Definitions.hex_f0.hex_f9.Def_SscSampleVisit
-- name    : SscSampleVisit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:19.88278+00:00
-- url     : https://prove2.me/theorems/f0f9326c-b932-5ea1-b32b-4dec79adc5d5
-- title:
--   Timings for one sample visit
-- statement:
--   Assemble all group calls and exponent enumeration for an active interpolation point.

import Definitions.hex_69.hex_20.Def_SscPointFold

namespace Ssc.D1.SampleVisit

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves

def price (x : Parameters) (N : Node) (t K : ℕ) :=
  1+prefixCount (PointFold.tiers x N t) (PointFold.budget x N t)*(1+(64*(1+K)+1))+1

set_option maxRecDepth 7500
set_option maxHeartbeats 700000

theorem run (alu : BinaryMagnitude.Sound) (x : Parameters) (B : ℕ) (native : Word→Word→Prop)
    (N : Node) (t j : ℕ) (rows pairs trail : Word) (K : ℕ) (childWord : List ℕ→Fin 64→Word) (good : Word→Prop)
    (more : j<x.points) (active : NodeDimensions.active (u x N) t=true)
    (zeroOK : good (zero x N t)) (seedOK : ∀xs∈PointFold.choices x N t,good (seed x N t (ModeCursorTape.nums xs)))
    (answers : ∀xs∈PointFold.choices x N t,∀g,good (childWord xs g))
    (plus : ∀a b,good a→good b→good (accumulate x N t a b)) (times : ∀a b,good a→good b→good (multiply x N t a b))
    (sampleFits : (state (sample N t j rows pairs) trail).length≤B)
    (modeFits : ∀sum q,good sum→q.length≤PointFold.frontierRoom x N t→(state (modes N t j rows pairs sum q) trail).length≤B)
    (groupFits : ∀sum q xs g prod,good sum→q.length≤PointFold.frontierRoom x N t→xs∈PointFold.choices x N t→g≤64→good prod→
      (state (groups N t j rows pairs sum q (ModeCursorTape.nums xs) g prod) trail).length≤B)
    (children : ∀sum q xs (g : Fin 64) prod,good sum→q.length≤PointFold.frontierRoom x N t→xs∈PointFold.choices x N t→good prod→
      let digits := ModeCursorTape.nums xs
      let saved := framed (packed (groups N t j rows pairs sum q digits (g.val+1) prod)) trail
      path alu x B native (state (initial (child x N t j g.val digits)) saved) (returned x (childWord xs g) saved) K) :
    let value := SampleStream.value x.modulus (v x N t) x.levels (count x N t) childWord
    path alu x B native (state (sample N t j rows pairs) trail)
      (state (sample N t (j+1) rows (pairs++(point x N t j++value))) trail) (price x N t K) := by
  let ts := PointFold.tiers x N t
  let b := PointFold.budget x N t
  let all_ := PointFold.choices x N t
  let boot := [ModeCursor.initial ts b]
  have product (xs : List ℕ) (mem : xs∈all_) (i : ℕ) :
      good (GroupTrace.partialProduct (multiply x N t) (childWord xs) (seed x N t (ModeCursorTape.nums xs)) i) :=
    BlockWords.fold _ (List.range i) _ (fun n _ w hw=>times _ _ hw (answers xs mem (Fin.ofNat 64 n))) _ (seedOK xs mem)
  have closed (sum : Word) (xs : List ℕ) (h : good sum) (mem : xs∈all_) : good (ModeTrace.addTerm x N t childWord sum xs) :=
    plus _ _ h (product xs mem 64)
  have swept := ModeTrace.sweep alu x B native N t j rows pairs trail childWord ts.length ts.sum b (64*(1+K)+1)
    good (·∈all_) (fun sum tasks ok fit=>modeFits sum _ ok (ModeCursorTape.fitsTape _ fit)) closed
    (fun sum tasks xs ok fit admitted=>
      GroupTrace.loop alu x B native N t j rows pairs sum (ModeCursorTape.frontier tasks) (ModeCursorTape.nums xs)
        (seed x N t (ModeCursorTape.nums xs)) trail (childWord xs) K
        (fun g hg=>groupFits _ _ _ _ _ ok (ModeCursorTape.fitsTape _ fit) admitted hg (product xs admitted g))
        (fun g=>children _ _ _ g _ ok (ModeCursorTape.fitsTape _ fit) admitted (product xs admitted g.val)))
    boot (zero x N t) zeroOK (ModeCursor.rootValid ts b) (fun xs h=>by change xs∈exponentLists ts b; exact (PointFold.initialPending ts b) ▸ h)
  have finished : good (all_.foldl (ModeTrace.addTerm x N t childWord) (zero x N t)) :=
    BlockWords.fold _ _ _ (fun xs mem sum h=>closed sum xs h mem) _ zeroOK
  rw [show ModeCursor.pending boot=all_ from PointFold.initialPending ts b,
    show ModeCursor.work boot=prefixCount ts b from PointFold.initialWork ts b] at swept
  have first := @NodeMoves.again alu x B native _ _ trail sampleFits (NodeCommands.beginModes alu x N t j rows pairs more active)
  let acc := all_.foldl (ModeTrace.addTerm x N t childWord) (zero x N t)
  have last := @NodeMoves.again alu x B native _ _ trail (modeFits acc [] finished (Nat.zero_le _)) (NodeCommands.endModes alu x N t j rows pairs acc)
  have tr := chain (chain first swept) last
  change path alu x B native _ (state (sample N t (j+1) rows (pairs++(point x N t j++_))) trail) _
  rw [←PointFold.value childWord]
  exact tr

end Ssc.D1.SampleVisit


