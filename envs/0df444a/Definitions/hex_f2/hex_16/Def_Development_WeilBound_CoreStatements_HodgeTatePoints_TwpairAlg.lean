-- Prove2me | Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:24:51.397521+00:00
-- url     : https://prove2.me/theorems/f2161dba-da93-58f6-b5b9-a5b55857e081
-- title:
--   Twpair Alg
-- statement:
--   Definitions and structural lemmas for Twpair Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
namespace PositivityTheory.HtPt.Twpair
section Ind
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
open Classical in

def extZero (H : Subgroup T) (t : T) (a : H → R) : T → R :=
  fun x => if h : t⁻¹ * x ∈ H then a ⟨_, h⟩ else 0
open Classical in

def extZero₂ (H : Subgroup T) (t s : T) (g : H × H → R) : T × T → R :=
  fun z => if h : t⁻¹ * z.1 ∈ H ∧ s⁻¹ * z.2 ∈ H then g (⟨_, h.1⟩, ⟨_, h.2⟩) else 0
end Ind
section Val
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
end Val
section Lev
variable {La : Type} [AddCommGroup La]
end Lev
end PositivityTheory.HtPt.Twpair


