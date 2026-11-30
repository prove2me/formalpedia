-- Prove2me | Definitions.hex_2b.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:19:41.18713+00:00
-- url     : https://prove2.me/theorems/2b264cd2-905d-591d-9e39-d3153d4520c3
-- title:
--   Imports Last Ter
-- statement:
--   Definitions and structural lemmas for Imports Last Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastTer.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver)
def StepEq.Statement : Prop :=
  ∀ (k : Type) [Field k] (N : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (N + 1) → Ω)
    (Q : Kleiman.LineBundle k x) (n : ℤ) (m : ℕ) (s : Fin m → Ω), IsGraphGen Q n s →
    ∀ (d : ℕ) (r : ℚ) (a : ℕ) (mm : ℤ) (c₁ : ℕ) (σ : Ω),
      (∃ T : Kleiman.StepData k x, T.M = Q ∧ T.d + 1 = d ∧ T.t - T.s' = r ∧ T.p = a ∧ T.m = mm ∧
          T.c₁ = c₁ ∧ T.si = σ) ↔
        (1 ≤ d ∧ IndefiniteRowSideFullHecke.Kleiman2.IsStepData k (graphVec x s) baseBlock d (graphDeg n) r a mm c₁ σ)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


