-- Prove2me | Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:17:25.380024+00:00
-- url     : https://prove2.me/theorems/e666bcd6-63c6-540c-8558-5b1c0fcc14d2
-- title:
--   Conj Smul Conj Smul
-- statement:
--   Definitions and structural lemmas for Conj Smul Conj Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSmulConjSmul.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
namespace GlobalTheory.SkewLatSelfDual
open GlobalTheory.FunObj.SqNum
variable {D : D7}
abbrev FI (D : D7) : Type := FractionalIdeal (𝓞 D.host.E)⁰ D.host.E
end GlobalTheory.SkewLatSelfDual


