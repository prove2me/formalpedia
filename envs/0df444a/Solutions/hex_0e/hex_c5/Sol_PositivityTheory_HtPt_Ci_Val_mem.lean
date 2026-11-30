-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.Val.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:01.200262+00:00
-- url     : https://prove2.me/submissions/531f4c8f-0c32-4651-a1d1-79331a252fab

import Mathlib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci PositivityTheory.HtPt.Ci.Val
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {R : Type} [CommRing R]
  [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace PositivityTheory.HtPt.Ci.Val
theorem _root_.solution {a : Ω} {r : R} (ha : ValAt ξ z a r) (h : genPt ξ ⤳ centre z) : a ∈ regAt ξ ⟨centre z, h⟩ := by
  obtain ⟨_, u, rfl, -⟩ := ha
  exact ⟨u, rfl⟩
end PositivityTheory.HtPt.Ci.Val
