-- Prove2me | Definitions.hex_88.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraFurther
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:21.439565+00:00
-- url     : https://prove2.me/theorems/883eeead-f7b7-5a9f-b8d9-4b2542d4006c
-- title:
--   Imports Extra Further
-- statement:
--   Definitions and structural lemmas for Imports Extra Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraFurther.lean

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Fintype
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
def ModelTwistMulSecs.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ (β : K → ℤ)
      (Q : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)),
      (∀ c : ℤ, (Q.twist (Kleiman.twistSys F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) c)).secs =
          secOver F y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)) →
      ∀ (p : ℕ) (m : ℤ),
        (Kleiman.twistMul Q.toSubSystem p m).secs = secOver F y (p • β + m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


