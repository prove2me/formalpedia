-- Prove2me | Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:28.578652+00:00
-- url     : https://prove2.me/theorems/823f2142-1179-522b-a68a-090abfcfd231
-- title:
--   Chart Matrix Change Of Coordinates
-- statement:
--   Definitions and structural lemmas for Chart Matrix Change Of Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixChangeOfCoordinates.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernReg.MatCompat
open Complex
variable {d : ℕ}
end GlobalTheory.ChernReg.MatCompat
namespace GlobalTheory.ChernReg.MatCompat
end GlobalTheory.ChernReg.MatCompat


