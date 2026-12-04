-- Prove2me | Definitions.hex_94.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLifts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLifts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:41:08.986675+00:00
-- url     : https://prove2.me/theorems/947b6733-79eb-5fe8-89ee-adb75231ba06
-- title:
--   Class Sums Eq Pairings Top Chain Lifts
-- statement:
--   Definitions and structural lemmas for Class Sums Eq Pairings Top Chain Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassSumsEqPairingsTopChainLifts.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalityDimPairingEqInnerStatement
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpaceStatement
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSumStatement
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerLiftFormsEqBaseLevelHermitianStatement
import Definitions.hex_a8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanLiftFormsBaseLevelEqHilbertImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.TopNorm
end GlobalTheory.TopNorm
end


