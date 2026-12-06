-- Prove2me | Definitions.hex_77.hex_d7.Def_SscHamCheck
-- name    : SscHamCheck
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:01.335482+00:00
-- url     : https://prove2.me/theorems/77d7528c-7ba7-5932-9b57-c07d5719cc1b
-- title:
--   The boundary membership query
-- statement:
--   A nested search over terminal colors and competing matchings expresses membership in the sparse family.

import Definitions.hex_60.hex_64.Def_SscHamCompetitor
import Definitions.hex_a6.hex_db.Def_SscQuantifiedScan

namespace Ssc.HamCheck

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask HamMasks

def card (ctx s : List Bool) := tally (mSize ctx) (atBit s)
def competitorWidth (ctx s : List Bool) := BlockDigits.width (mSize ctx) (card ctx s)
def colorWidth (ctx s : List Bool) := HamColorWords.width (HamColorGraph.sizeOf ctx s)
def rejected (ctx s cols : List Bool) :=
  let q := competitorWidth ctx s
  QuantifiedScan.seen (fun w=>HamCompetitor.bad ctx s (HamCompetitor.mask (mSize ctx) (card ctx s) w) cols) q false (2^q)
def accepted (ctx s cols : List Bool) := HamColorGraph.good ctx s s cols && !rejected ctx s cols
def member (ctx s : List Bool) :=
  if HamColorGraph.sizeOf ctx s=0 then true else
  let q := colorWidth ctx s
  HamMasks.valid ctx s && QuantifiedScan.seen (accepted ctx s) q false (2^q)

variable {m n : ℕ} (src dst : Fin m→Fin n) (G S : Finset (Fin m))
theorem count : card (HamMasks.context src dst G) (write S)=S.card := by simp [card,HamMasks.context,mSize,CoverTests.cardEq]
theorem termCount : HamColorGraph.sizeOf (HamMasks.context src dst G) (write S)=(HamCuts.terminals src dst S).card := by
  rw [HamColorGraph.sizeOf,exactTerms];simp [HamMasks.context,nSize,CoverTests.cardEq]

theorem noBad (ctx s cols : List Bool) : rejected ctx s cols=true ↔
    ∃w : List Bool,w.length=competitorWidth ctx s ∧
      HamCompetitor.bad ctx s (HamCompetitor.mask (mSize ctx) (card ctx s) w) cols=true :=
  QuantifiedScan.existsWord .. 

theorem someColor {n : ℕ} (U : Finset (Fin n)) (c : U→U) : ∃w : List Bool,w.length=HamColorWords.width U.card ∧ HamColorGraph.color U w=c := by
  let v := (U.orderIsoOfFin rfl).toEquiv
  let f := fun j=>v.symm (c (v j))
  refine ⟨HamColorWords.listing U.card f,HamColorWords.length ..,?_⟩
  funext a
  change v (HamColorWords.label U.card (HamColorWords.listing U.card f) (v.symm a))=c a
  rw [HamColorWords.covers];simp [f]

end Ssc.HamCheck


