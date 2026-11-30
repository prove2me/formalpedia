-- Prove2me | Definitions.hex_13.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GeneratedCechTieSt
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GeneratedCechTieSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:28.952879+00:00
-- url     : https://prove2.me/theorems/13a2fa27-d3e0-5bf2-8274-b64191d5309c
-- title:
--   Generated Cech Tie St
-- statement:
--   Definitions and structural lemmas for Generated Cech Tie St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GeneratedCechTieSt.lean

import Mathlib
import Definitions.hex_34.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_RayGenVanishSt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver GeneratedV)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsGenerated baseDeg pnPt isModelWithBase_pnPt)
def GeneratedCechTie.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (β : K → ℤ),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → IsGenerated S y β → GeneratedV S (mIdealOver S y) β
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


