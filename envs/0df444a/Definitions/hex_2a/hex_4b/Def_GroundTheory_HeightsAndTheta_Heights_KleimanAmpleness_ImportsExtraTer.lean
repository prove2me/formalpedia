-- Prove2me | Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:48.174895+00:00
-- url     : https://prove2.me/theorems/2a4bbfe1-3c37-55f7-8a9e-543ce1618286
-- title:
--   Imports Extra Ter
-- statement:
--   Definitions and structural lemmas for Imports Extra Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraTer.lean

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
def GraphModel.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (N : ℕ) (Ω : Type) [Field Ω] [Algebra S Ω] (x : Fin (N + 1) → Ω)
    (Q : Kleiman.LineBundle S x) (n : ℤ) (m : ℕ) (s : Fin m → Ω),
    (∃ i, x i ≠ 0) → IsGraphGen Q n s → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S (graphVec x s) baseBlock
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


