-- Prove2me | Definitions.hex_d2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartBasePairDatumRationalApproxEqTwisted
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartBasePairDatumRationalApproxEqTwisted
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:33:35.001141+00:00
-- url     : https://prove2.me/theorems/d2bb5620-4ff2-557f-9f11-9dd511fb7e88
-- title:
--   Chart Base Pair Datum Rational Approx Eq Twisted
-- statement:
--   Definitions and structural lemmas for Chart Base Pair Datum Rational Approx Eq Twisted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChartBasePairDatumRationalApproxEqTwisted.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfOfIsIdemSum
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_3e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EntryDatumTransportBadPrimeAnyTupleStatement
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BeforeLastStepDatumTransportBadPrimeStatement
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepDatumTransportBadPrimeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
namespace GlobalTheory.AdForm.TwResid
end GlobalTheory.AdForm.TwResid


