-- Prove2me | Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVariety
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVariety
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:59.161651+00:00
-- url     : https://prove2.me/theorems/ad95a857-befa-5467-aafb-cc2f1b09b354
-- title:
--   Periodic Holomorphic Sections Regular Abelian Variety
-- statement:
--   Definitions and structural lemmas for Periodic Holomorphic Sections Regular Abelian Variety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicHolomorphicSectionsRegularAbelianVariety.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodicSecAlg
open GlobalTheory.CxPts GlobalTheory.HolUnifSec
end GlobalTheory.PeriodicSecAlg


