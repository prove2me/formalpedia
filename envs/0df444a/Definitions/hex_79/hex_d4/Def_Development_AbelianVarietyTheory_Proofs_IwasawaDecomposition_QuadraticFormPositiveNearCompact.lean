-- Prove2me | Definitions.hex_79.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticFormPositiveNearCompact
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticFormPositiveNearCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:10:35.335397+00:00
-- url     : https://prove2.me/theorems/79d47b94-1e7e-5d7f-baa4-a96ac9128d04
-- title:
--   Quadratic Form Positive Near Compact
-- statement:
--   Definitions and structural lemmas for Quadratic Form Positive Near Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticFormPositiveNearCompact.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_dc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocMapOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff


