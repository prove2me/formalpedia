-- Prove2me | Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:10:27.695305+00:00
-- url     : https://prove2.me/theorems/d33f26ab-381a-50db-8c6a-9bc0bfad8f30
-- title:
--   Top Le Wchart Nsmul
-- statement:
--   Definitions and structural lemmas for Top Le Wchart Nsmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.AbelianLetters
section Val
variable {A : Type} [CommRing A] {X Y : Scheme.{0}}
variable {L : LB X} {K : Type} [Fintype K] {ε : K → ℤ}
end Val
section Pull
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R}
end Pull
section Ex
variable [Algebra (FractionRing ℂ) ℂ] {D : Out.DegPre ℂ} {g : ℕ} {ex : (Fin g → ℂ) → Out.GtPtF D ℂ}
def IsRatio (ex : (Fin g → ℂ) → Out.GtPtF D ℂ) (n : ℕ) (s₀ : Out.GtPt D D.P.A) (u : D.X → (Fin g → ℂ) → ℂ) : Prop :=
  ∀ x z j, ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφ D ℂ (ex ((n : ℂ) • z)).b x) j →
    chiVal (ex ((n : ℂ) • z)) x j = u x z * valAt' (show Sp ℂ ⟶ _ from (ex z).b.left)
      (LB.wchart D.P.L (Out.DegPre.gtφT D D.P.A s₀.b x) j) ((s₀.s x).s j).val
end Ex
end GlobalTheory.AbelianLetters


