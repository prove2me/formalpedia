-- Prove2me | solution 1 for GlobalTheory.RestTest.rename_curveCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:50.988435+00:00
-- url     : https://prove2.me/submissions/cc3460d1-4802-475c-93c4-9f5c08c75782

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_3f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputationsStatement
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Definitions.hex_22.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariantStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Theorems.hex_ee.hex_ff.Thm_GlobalTheory_RestTest_rename_lamA
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_RestTest_rename_fibPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.RestTest
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.RestTest
theorem _root_.solution (σ : Equiv.Perm ι) (j : ℕ) :
    rename (Prod.map σ id) (curveCl ι N j) = curveCl ι N j := by
  unfold curveCl
  rw [map_mul, map_pow, rename_lamA, rename_fibPt]
end GlobalTheory.RestTest
