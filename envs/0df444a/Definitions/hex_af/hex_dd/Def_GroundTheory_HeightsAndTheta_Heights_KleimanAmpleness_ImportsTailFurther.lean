-- Prove2me | Definitions.hex_af.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailFurther
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:30:31.174466+00:00
-- url     : https://prove2.me/theorems/afddcdc8-0da1-5047-a6d8-f023f9bd09fd
-- title:
--   Imports Tail Further
-- statement:
--   Definitions and structural lemmas for Imports Tail Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailFurther.lean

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
def SegreNef.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → ∀ β : K → ℤ,
      (IndefiniteRowSideFullHecke.Kleiman2.IsNef F (segreJoin y) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) ↔ IndefiniteRowSideFullHecke.Kleiman2.IsNef F y β)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


