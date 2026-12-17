-- Prove2me | Definitions.hex_d3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProperAffineFlagSections
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProperAffineFlagSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:47.207483+00:00
-- url     : https://prove2.me/theorems/d301540f-07e9-5ad6-9443-3acd0094c3f0
-- title:
--   Exists Proper Affine Flag Sections
-- statement:
--   Definitions and structural lemmas for Exists Proper Affine Flag Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProperAffineFlagSections.lean

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_93.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperFlagOverAffineStatement
import Definitions.hex_f3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDetDivisorTrivialStableStatement
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagSectionsStableStatement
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
noncomputable section
namespace GlobalTheory.FlagAmple
end GlobalTheory.FlagAmple


