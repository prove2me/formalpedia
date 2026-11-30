-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.pp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:18.716469+00:00
-- url     : https://prove2.me/submissions/a4490dff-13aa-4a03-ab58-4d954a6fab76

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_pp_arith
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution {M : Type*} [Monoid M] (l : ℕ) (hl : l.Prime) (x : M) (hx : IsOfFinOrder x) :
    Formalism.CyclotomicNorms.primeToPart l x = Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.primeToPart l x := by
  have h := pp_arith l (orderOf x) hl hx.orderOf_pos
  unfold Formalism.CyclotomicNorms.primeToPart Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.primeToPart
  exact (pow_mod_orderOf x _).symm.trans ((congrArg (x ^ ·) h).trans (pow_mod_orderOf x _))
end Formalism.MainNotions.N.PlaceLabelTeichmuller
