-- Prove2me | Definitions.hex_9d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:00:05.593384+00:00
-- url     : https://prove2.me/theorems/9d011224-93f9-573c-ad56-a187d2014d69
-- title:
--   Exists Is Exph On Union
-- statement:
--   Definitions and structural lemmas for Exists Is Exph On Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExphOnUnion.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenClosureSubset
import Definitions.hex_3b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChartStatement
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlUniformDeltaStatement
import Definitions.hex_3e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlGlueLeftStatement
import Definitions.hex_9f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlGlueRightStatement
import Definitions.hex_87.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAtLine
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
namespace GlobalTheory.ChernReg.ExphOn
end GlobalTheory.ChernReg.ExphOn


