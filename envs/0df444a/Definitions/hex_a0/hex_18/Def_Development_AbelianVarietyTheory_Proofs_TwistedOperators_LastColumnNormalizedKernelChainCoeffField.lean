-- Prove2me | Definitions.hex_a0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnNormalizedKernelChainCoeffField
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnNormalizedKernelChainCoeffField
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:50:14.808661+00:00
-- url     : https://prove2.me/theorems/a01844d3-d0f3-59ac-bd04-fb542b5c51f4
-- title:
--   Last Column Normalized Kernel Chain Coeff Field
-- statement:
--   Definitions and structural lemmas for Last Column Normalized Kernel Chain Coeff Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastColumnNormalizedKernelChainCoeffField.lean

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReprMemOfCoeff
import Definitions.hex_35.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoeffCoefficientSpaceActionMemRangeStatement
import Definitions.hex_25.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantVectorToFunctionFormCoeffMemRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
noncomputable section
namespace GlobalTheory.RowRat
open Formalism.L2.DIV MvPolynomial
end GlobalTheory.RowRat
end


