-- Prove2me | Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:07.595025+00:00
-- url     : https://prove2.me/theorems/95a6447f-e182-5755-8fab-6d8c01dac7b5
-- title:
--   Imports More Extra
-- statement:
--   Definitions and structural lemmas for Imports More Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsMoreExtra.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_61.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericDVRSt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def GenFibNef.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (F : Type) [Field F] [Algebra O F]
    [IsFractionRing O F] (Ω : Type) [Field Ω] [Algebra O Ω] [Algebra F Ω] [IsScalarTower O F Ω]
    (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω)
    (β : K → ℤ),
    IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (FractionRing O) (NumbersDVR.genFib (mIdealOver O y)) β ↔
      IndefiniteRowSideFullHecke.Kleiman2.IsNef F y β
example (h : GenFibNef.Statement) :=
  h exO exF exΩ (Unit ⊕ Unit) (graphIdx 1 2) (graphVec (Kleiman.lineX exF) (Kleiman.lineX exF)) (graphDeg 0)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


