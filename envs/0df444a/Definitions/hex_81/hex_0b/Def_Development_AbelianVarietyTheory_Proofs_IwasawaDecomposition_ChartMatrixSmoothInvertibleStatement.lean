-- Prove2me | Definitions.hex_81.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:15:05.887548+00:00
-- url     : https://prove2.me/theorems/810b9b0f-15ec-5a85-809a-f615a2463b7a
-- title:
--   Chart Matrix Smooth Invertible Statement
-- statement:
--   Definitions and structural lemmas for Chart Matrix Smooth Invertible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixSmoothInvertibleStatement.lean

import Mathlib
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertible
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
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


