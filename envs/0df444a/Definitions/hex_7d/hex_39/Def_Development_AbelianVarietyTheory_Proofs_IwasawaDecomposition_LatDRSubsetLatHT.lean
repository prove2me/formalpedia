-- Prove2me | Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatDRSubsetLatHT
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatDRSubsetLatHT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:40.663693+00:00
-- url     : https://prove2.me/theorems/7d399166-7fc5-580a-b819-78b608c4dded
-- title:
--   Lat DRSubset Lat HT
-- statement:
--   Definitions and structural lemmas for Lat DRSubset Lat HT, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatDRSubsetLatHT.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.ShFam.Pad
end GlobalTheory.ShFam.Pad


