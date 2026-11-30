-- Prove2me | Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:28:51.588989+00:00
-- url     : https://prove2.me/theorems/a39973ae-efb4-5c30-a3c1-08ea1d03f25f
-- title:
--   Imports Tail Extra
-- statement:
--   Definitions and structural lemmas for Imports Tail Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailExtra.lean

import Mathlib
import Definitions.hex_4b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockVecSegreJoin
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
def SegreNum.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → ∀ (n : ℕ) (μs : Fin n → K → ℤ),
      NumbersDVR.intNum F (mIdealOver F (segreJoin y)) (fun j => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (μs j)) =
        NumbersDVR.intNum F (mIdealOver F y) μs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


