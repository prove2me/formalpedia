-- Prove2me | Definitions.hex_50.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsContAutRTrans
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsContAutRTrans
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:45:20.521514+00:00
-- url     : https://prove2.me/theorems/5040e66c-1ec8-5cd1-913d-198858c7e2ba
-- title:
--   Is Cont Aut RTrans
-- statement:
--   Definitions and structural lemmas for Is Cont Aut RTrans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsContAutRTrans.lean

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_69.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslationStatement
import Definitions.hex_be.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DictionaryColumnScalarFormEqTraceColumnFormStatement
import Definitions.hex_64.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierCoefficientBesselStatement
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupQuotientFundamentalDomainCocompactStatement
import Definitions.hex_2b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariantStatement
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselModelDoublingDataStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSumHoldsStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Core.Mi.BotPin
variable {D : D7}
end GlobalTheory.Core.Mi.BotPin


