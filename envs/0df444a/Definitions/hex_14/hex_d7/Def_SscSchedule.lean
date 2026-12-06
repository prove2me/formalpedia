-- Prove2me | Definitions.hex_14.hex_d7.Def_SscSchedule
-- name    : SscSchedule
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:37.455682+00:00
-- url     : https://prove2.me/theorems/14d71c93-25d6-5eaf-8371-3a31f3246899
-- title:
--   Recursive placements and the output for the original network
-- statement:
--   A common extension degree supplies all interpolation points, the placement schedule uses the leaf threshold, and the recursive network output is read in the input's coefficient order.

import Definitions.hex_b1.hex_0d.Def_SscRecursion
import Definitions.hex_19.hex_9a.Def_SscIncidences
import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ssc.D1

noncomputable def degreeLimit (s : ℕ) := ⌈(s:ℝ)^(9/10:ℝ)⌉₊

/-- Size guarantees checked before taking a recursive branch. -/
def CallPlacement.Quantitative {A : Type} {G : PortNetwork A} (P : CallPlacement G) (s depth : ℕ) : Prop :=
  P.u=phaseWidth (Nat.clog 2 s) depth ∧ P.a=packetLogSize (Nat.clog 2 s) depth ∧
  P.degreeBound=degreeLimit s ∧ Fintype.card (Fin P.copies × Labels P.a 64)*2^P.a≤3*G.edges ∧
  (2^P.a)^1000≤s ∧ ∀ (i : Fin P.a) g,
    let L : TileLayout (Fin P.copies × Labels P.a 64) G.edges P.a 64 := ⟨P.place,fun k => k.2 i,i⟩
    8*L.edgeCount g≤G.edges

/-- Turn off placement at the paper's leaf threshold. Selection above the threshold refers
only to incidences and the numerical bounds in the placement. -/
noncomputable def choosePlacement {A : Type} (s depth : ℕ) (G : PortNetwork A) : Option (CallPlacement G) := by
  classical
  exact if leafThreshold s (Nat.clog 2 s)<G.edges then
    if h : ∃ P : CallPlacement G, P.Quantitative s depth then some h.choose else none
  else none

/-- One binary extension supplies all interpolation points throughout the computation. -/
def extensionDegree (C s : ℕ) := Nat.clog 2 (2*(C*s)*(s+1)+1)

/-- Lift the original vertex functions once, at the input precision. -/
noncomputable def rootNetwork (I : Input) (entry : Entry I) {f : Polynomial ℤ} (mon : f.Monic) :
    PortNetwork (integralTower f I.ell) :=
  let embed := intoTower (integralModulus f (ZMod (2^I.prec))) I.ell
  let lift := fun v args => freezeEntry mon I.ell I.prec (embed (entry v args))
  ⟨I.edges,I.left,I.right,I.leftPort,I.rightPort,fun i => lift (.inl i),fun i => lift (.inr i)⟩

/-- Read the base coordinates of the recursive contraction in the original output bit order. -/
noncomputable def treeOutput (I : Input) (entry : Entry I) {f : Polynomial ℤ} (mon : f.Monic) : List Bool :=
  let G := rootNetwork I entry mon
  let y := evaluateTree mon I.ell (choosePlacement I.s) 0 G I.prec
  (List.finRange I.ell).flatMap (fun j => (List.finRange I.prec).map (fun i =>
    ((baseCoordinate (mon.map _) I.ell y j.val).val).testBit i.val))

end Ssc.D1


