-- Prove2me | Definitions.hex_9a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatchTupleChartMemberChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatchTupleChartMemberChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:41:55.686542+00:00
-- url     : https://prove2.me/theorems/9adc4e08-a418-535c-84e3-87305cbc6976
-- title:
--   Match Tuple Chart Member Chart
-- statement:
--   Definitions and structural lemmas for Match Tuple Chart Member Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatchTupleChartMemberChart.lean

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditionsStatement
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLatticeStatement
import Definitions.hex_5f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistLocalConditionConjIffFrameChangeTrivialStatement
import Definitions.hex_cb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndexStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicLiftTypePrimeReductionsStatement
import Definitions.hex_24.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReferenceClassMatchingCouplingCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
end GlobalTheory.Mem.Col2.TC.ChTw.Match


