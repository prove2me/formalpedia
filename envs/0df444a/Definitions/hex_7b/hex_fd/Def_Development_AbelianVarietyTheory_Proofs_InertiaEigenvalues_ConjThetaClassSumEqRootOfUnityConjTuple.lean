-- Prove2me | Definitions.hex_7b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjThetaClassSumEqRootOfUnityConjTuple
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjThetaClassSumEqRootOfUnityConjTuple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T08:42:34.349489+00:00
-- url     : https://prove2.me/theorems/7bfd0b83-39d3-550b-af2a-e256cde150af
-- title:
--   Conj Theta Class Sum Eq Root Of Unity Conj Tuple
-- statement:
--   Definitions and structural lemmas for Conj Theta Class Sum Eq Root Of Unity Conj Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjThetaClassSumEqRootOfUnityConjTuple.lean

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsThClsDGalRul
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsReducedIntegralBasisHarmonicPolynomials
import Definitions.hex_68.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisConjCoverFunctionEqConstMulConjTupleStatement
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFourierCoefficientsConjugateTuplesStatement
import Definitions.hex_1c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisConjClassScalarsAndVolumeStatement
import Definitions.hex_ce.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapCommutesFieldAutomorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.GalEqCls
end GlobalTheory.GalEqCls


