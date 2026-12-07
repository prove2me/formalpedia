-- Prove2me | Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformAdelicSchwartzRealDirection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformAdelicSchwartzRealDirection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:53.068605+00:00
-- url     : https://prove2.me/theorems/c960dbf4-8297-519f-8e09-922cfc5d63bf
-- title:
--   Cont Diff Theta Transform Adelic Schwartz Real Direction
-- statement:
--   Definitions and structural lemmas for Cont Diff Theta Transform Adelic Schwartz Real Direction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffThetaTransformAdelicSchwartzRealDirection.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_76.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffTsumOfLocallySummableBoundsStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanStandardCharEqExpRealLinearStatement
import Definitions.hex_d9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivCexpPhaseLeStatement
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzShiftIteratedFDerivBoundStatement
import Definitions.hex_41.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableRationalSchwartzBruhatMulPolynomialDecayStatement
import Definitions.hex_6e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRealFamilyArchimedeanLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ContDiff
noncomputable section
namespace GlobalTheory.ThetaSmooth
end GlobalTheory.ThetaSmooth
end


