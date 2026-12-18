-- Prove2me | Definitions.hex_73.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelPartLawsOfColumnPins
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelPartLawsOfColumnPins
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:36.3109+00:00
-- url     : https://prove2.me/theorems/733f68b1-6b0b-5cae-be1e-995eb000534c
-- title:
--   Kernel Part Laws Of Column Pins
-- statement:
--   Definitions and structural lemmas for Kernel Part Laws Of Column Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KernelPartLawsOfColumnPins.lean

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelIdentityAtEveryTupleStatement
import Definitions.hex_ae.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueChainKernelEqClassSumJetsStatement
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelPairActionFiniteDatumLawStatement
import Definitions.hex_47.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTupleStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsRepsRepresentUnitaryDoubleCosetsStatement
import Definitions.hex_07.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCharExponentInfinityKernelShiftStatement
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmPureTensorOOnb
import Definitions.hex_cc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmPureTensorOComb
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LivechartKernelVectorsRealPointsDetPowersStatement
import Definitions.hex_31.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiveChartsKernelEqClassSumJetsStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KerLaws
end GlobalTheory.KerLaws


