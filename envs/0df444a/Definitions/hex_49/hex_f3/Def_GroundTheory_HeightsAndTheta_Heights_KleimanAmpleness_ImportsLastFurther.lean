-- Prove2me | Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:10.43351+00:00
-- url     : https://prove2.me/theorems/49f30fce-1c91-5420-a301-fdd8dfd0c10b
-- title:
--   Imports Last Further
-- statement:
--   Definitions and structural lemmas for Imports Last Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastFurther.lean

import Mathlib
import Definitions.hex_79.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SecsTwistSysPtX
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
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
def TensorRealises.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
    ∀ (L L' : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (β β' : K → ℤ),
      BundleRealises y k₀ L β → BundleRealises y k₀ L' β' → BundleRealises y k₀ (L.tensor L') (β + β')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


