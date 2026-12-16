-- Prove2me | Definitions.hex_93.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperFlagOverAffineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperFlagOverAffineStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:52:26.482485+00:00
-- url     : https://prove2.me/theorems/93876962-90b9-520b-b179-bae5ed686669
-- title:
--   Is Proper Flag Over Affine Statement
-- statement:
--   Definitions and structural lemmas for Is Proper Flag Over Affine Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsProperFlagOverAffineStatement.lean

import Mathlib
import Definitions.hex_b4.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperFlagOverAffine
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)


