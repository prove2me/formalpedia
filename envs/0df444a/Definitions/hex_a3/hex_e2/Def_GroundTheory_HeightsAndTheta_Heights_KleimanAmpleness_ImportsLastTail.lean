-- Prove2me | Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:07:16.508564+00:00
-- url     : https://prove2.me/theorems/a3e2f7bd-e54a-5770-9d2e-a7440a8169f5
-- title:
--   Imports Last Tail
-- statement:
--   Definitions and structural lemmas for Imports Last Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastTail.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
def PointChartField.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) (Ω : Type) [Field Ω] [Algebra F Ω]
    (y : (Σ k, ι k) → Ω),
    relDim (mIdealOver F y) = ((0 : ℕ) : WithBot (WithTop ℤ)) →
    ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → IsField (chartRingOver F y c)
example (F : Type) [Field F] (h : PointChartField.Statement) :=
  h F Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 0) (IndefiniteRowSideFullHecke.Kleiman2.pnField F 0) (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0)
    (IndefiniteRowSideFullHecke.Kleiman2.relDim_pnPt F 0) (fun _ => 0) (fun _ => IndefiniteRowSideFullHecke.Kleiman2.pnPt_ne_zero F 0 _)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


