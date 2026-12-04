-- Prove2me | Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:53:08.373666+00:00
-- url     : https://prove2.me/theorems/883a9941-5ddb-5122-bc5b-4024ec4e2d00
-- title:
--   Divisor Cover Of Chart Laws
-- statement:
--   Definitions and structural lemmas for Divisor Cover Of Chart Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
section
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
def DGood2 (B : Blow q i π D d) (U : Y.Opens) (σ : (U : Scheme.{0}) ⟶ D.Y) : Prop :=
  σ ≫ D.f = U.ι ∧ IsAffineOpen U ∧ ∀ (V : Y.Opens) (h : V ≤ U), IsAffineOpen V →
      (∃ n, Nonempty (Coord (π ≫ q) V n)) ∧ (∃ n, Nonempty (Coord (pullback.snd i π ≫ π ≫ q) (pullback.snd i π ⁻¹ᵁ V) n)) ∧
      RingHom.ker ((pullback.snd i π).app V).hom = Ideal.span {V.topIso.hom.hom (B.f (Y.homOfLE h ≫ σ))} ∧
      ∀ (a : ℕ) (ω : Om K (Sec (π ≫ q) V) a), (show Sec (π ≫ q) V from V.topIso.hom.hom (B.f (Y.homOfLE h ≫ σ))) • ω = 0 → ω = 0
end
end CrystallineSemistableComparison.Onto
end


