-- Prove2me | solution 1 for GlobalTheory.T.exists_adele_supportedAt_place_not_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:06:56.259481+00:00
-- url     : https://prove2.me/submissions/c75ad2bf-0eb1-41fe-8bd8-d580de0cbbb2

import Mathlib
import Definitions.hex_71.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleSupportedAtPlaceNotIntegral
import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_57.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleSupportedAtPlaceNotIntegralStatement
import Theorems.hex_3f.hex_49.Thm_GlobalTheory_FinPl_NotIntAt_exists_not_intAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.FinPl
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (v : Pl D), ∃ u ∈ idAt D (· = v), u ∉ intAt D (· = v) := by
  first | exact @GlobalTheory.FinPl.NotIntAt.exists_not_intAt | exact GlobalTheory.FinPl.NotIntAt.exists_not_intAt | (intros; apply GlobalTheory.FinPl.NotIntAt.exists_not_intAt <;> assumption)
end _root_.GlobalTheory.T
