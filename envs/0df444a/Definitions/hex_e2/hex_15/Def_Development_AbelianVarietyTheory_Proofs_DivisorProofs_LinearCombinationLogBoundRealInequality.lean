-- Prove2me | Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:22.340055+00:00
-- url     : https://prove2.me/theorems/e215b22c-0efa-52c3-9ddc-0d1075edb53c
-- title:
--   Linear Combination Log Bound Real Inequality
-- statement:
--   Definitions and structural lemmas for Linear Combination Log Bound Real Inequality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
namespace GlobalTheory.DenSumPf
section Generic
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end Generic
end GlobalTheory.DenSumPf
namespace GlobalTheory.DenSumPf
section Host
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
variable {D : D7} {T : Type} {Lc : LevCh D T}
end Host
end GlobalTheory.DenSumPf
namespace GlobalTheory.DenSumPf
end GlobalTheory.DenSumPf
namespace GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
section Sizes
variable {D : D7}
end Sizes
def badPr (D : D7) : Finset ℕ :=
  Finset.univ.image ![D.host.g 0, D.host.g 1, D.host.pde, D.host.pde', q0 D]
end GlobalTheory.DenSumPf
namespace GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
end GlobalTheory.DenSumPf


