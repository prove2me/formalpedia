-- Prove2me | Definitions.hex_18.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComparisonSiteDataOverChainCharts
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComparisonSiteDataOverChainCharts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:28:36.837294+00:00
-- url     : https://prove2.me/theorems/18705395-31a9-5ecb-b4c9-dfacb89a4d29
-- title:
--   Exists Comparison Site Data Over Chain Charts
-- statement:
--   Definitions and structural lemmas for Exists Comparison Site Data Over Chain Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsComparisonSiteDataOverChainCharts.lean

import Mathlib
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemUnderSBOfGIdx
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiRatAllOfAdTie
import Definitions.hex_c7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFractionRingGat
import Definitions.hex_19.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvCoordsIsBasisAtBaseLatticeOfStdCompanionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SiteEx
end GlobalTheory.SiteEx


