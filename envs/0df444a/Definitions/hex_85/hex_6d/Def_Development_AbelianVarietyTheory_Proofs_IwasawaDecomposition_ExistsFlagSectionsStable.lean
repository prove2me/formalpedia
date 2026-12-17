-- Prove2me | Definitions.hex_85.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagSectionsStable
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagSectionsStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:56:28.440669+00:00
-- url     : https://prove2.me/theorems/856d2f6a-08f0-56d6-a574-7bcab97c577a
-- title:
--   Exists Flag Sections Stable
-- statement:
--   Definitions and structural lemmas for Exists Flag Sections Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFlagSectionsStable.lean

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPluckerCoordMatrixStableStatement
import Definitions.hex_a8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixRegularStatement
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionRegularAtPointStatement
import Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPointStatement
import Definitions.hex_62.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixGeneratesStatement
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
set_option autoImplicit false
noncomputable section


