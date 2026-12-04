-- Prove2me | Definitions.hex_09.hex_5e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:43.069627+00:00
-- url     : https://prove2.me/theorems/095e61e1-6e6a-5969-99de-3abff954fa23
-- title:
--   Pull Sch LI
-- statement:
--   Definitions and structural lemmas for Pull Sch LI, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/WeilSiegelTheta/PullSchLI.lean

import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.GramSchwartzFunctions
def PullSchLI : Prop :=
  ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (m r n : ℕ) (c : Matrix (Fin r) (Fin n) D.host.E), LinearIndependent D.host.E c →
    ∀ φ : Mx D m n → ℂ, φ ∈ schwartzA θ m n → pull c φ ∈ schwartzA θ m r
end PositivityTheory.GramSchwartzFunctions


