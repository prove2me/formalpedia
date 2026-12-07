-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FinHalfAsm.range_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:14:36.473574+00:00
-- url     : https://prove2.me/submissions/df539dc1-6a43-4136-a9e1-158e927ee46b

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_ea.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteHalfOfTwist
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHalfAsm
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) :
    ((ratF E a).prodMap (ratF E b)).range = (ratF E a).range.prod (ratF E b).range := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
