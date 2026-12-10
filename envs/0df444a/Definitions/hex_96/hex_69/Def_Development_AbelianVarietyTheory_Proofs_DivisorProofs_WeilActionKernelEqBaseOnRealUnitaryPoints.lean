-- Prove2me | Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionKernelEqBaseOnRealUnitaryPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionKernelEqBaseOnRealUnitaryPoints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:14:36.822482+00:00
-- url     : https://prove2.me/theorems/96698151-5ac2-5bc7-b1c3-f01b96448167
-- title:
--   Weil Action Kernel Eq Base On Real Unitary Points
-- statement:
--   Definitions and structural lemmas for Weil Action Kernel Eq Base On Real Unitary Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionKernelEqBaseOnRealUnitaryPoints.lean

import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTwistBaseOf
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetCharIffExp
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMkTauE
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_8f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
namespace GlobalTheory.RealTwistKer
open scoped ComplexConjugate
end GlobalTheory.RealTwistKer
namespace GlobalTheory.RealTwistKer
end GlobalTheory.RealTwistKer


