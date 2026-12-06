-- Prove2me | Definitions.hex_22.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomLatticeVolumeCompletionSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomLatticeVolumeCompletionSplitPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:11:06.427418+00:00
-- url     : https://prove2.me/theorems/22cf3046-7684-5343-9cd0-6dc38340a2b5
-- title:
--   Hom Lattice Volume Completion Split Place
-- statement:
--   Definitions and structural lemmas for Hom Lattice Volume Completion Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HomLatticeVolumeCompletionSplitPlace.lean

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_74.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumberFieldCompletionRingEquivOfDenseUnramifiedStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletionStatement
import Definitions.hex_e6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdealMulHomMapMemMatrixHomLatticeStatement
import Definitions.hex_0a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImageStatement
import Definitions.hex_6a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexMatrixHomLatticeRatioEqResiduePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
end GlobalTheory.VolAt


