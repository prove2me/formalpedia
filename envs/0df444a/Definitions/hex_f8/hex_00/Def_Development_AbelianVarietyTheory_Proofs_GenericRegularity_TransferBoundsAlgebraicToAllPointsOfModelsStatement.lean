-- Prove2me | Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TransferBoundsAlgebraicToAllPointsOfModelsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_TransferBoundsAlgebraicToAllPointsOfModelsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:25:00.587408+00:00
-- url     : https://prove2.me/theorems/f800961b-5be3-43a3-9a5e-8e14302f820d
-- title:
--   Transfer Bounds Algebraic To All Points Of Models Statement
-- statement:
--   Definitions and structural lemmas for Transfer Bounds Algebraic To All Points Of Models Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/TransferBoundsAlgebraicToAllPointsOfModelsStatement.lean

import Mathlib
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TransferBoundsAlgebraicToAllPointsOfModels
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg


