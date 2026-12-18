-- Prove2me | Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:31:37.19697+00:00
-- url     : https://prove2.me/theorems/87b43753-281e-5a38-bd60-2d6bf347719c
-- title:
--   Topological Krull Dim Component
-- statement:
--   Definitions and structural lemmas for Topological Krull Dim Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimComponent.lean

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_73.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothXF
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystemStatement
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimensionStatement
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpenStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.Pad.RelDim
end GlobalTheory.ShFam.Pad.RelDim


