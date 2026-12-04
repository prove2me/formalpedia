-- Prove2me | Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumberFieldCompletionRingEquivOfDenseUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumberFieldCompletionRingEquivOfDenseUnramified
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:39.738289+00:00
-- url     : https://prove2.me/theorems/c3043510-cc9c-5ab4-bcf6-e721abfe534e
-- title:
--   Number Field Completion Ring Equiv Of Dense Unramified
-- statement:
--   Definitions and structural lemmas for Number Field Completion Ring Equiv Of Dense Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NumberFieldCompletionRingEquivOfDenseUnramified.lean

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemPowHeightOneIdealIffDvdEmbeddingStatement
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
open WithZero
namespace GlobalTheory.DenseCompl
end GlobalTheory.DenseCompl


