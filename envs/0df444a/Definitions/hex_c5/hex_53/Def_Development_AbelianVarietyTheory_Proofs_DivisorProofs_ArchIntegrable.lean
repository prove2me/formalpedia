-- Prove2me | Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:36.993267+00:00
-- url     : https://prove2.me/theorems/c553e382-3f03-55e3-be44-6292571dd63a
-- title:
--   Arch Integrable
-- statement:
--   Definitions and structural lemmas for Arch Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchIntegrable.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_5c.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PairingMulFirstChern_c515752d704bb60b
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnLogNorm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalisationGenericSmoothCover
import Definitions.hex_d9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormRationalSectionArchIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArchIntGenSmooth
open Set
end GlobalTheory.ArchIntGenSmooth


