-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtF_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:28.532381+00:00
-- url     : https://prove2.me/submissions/7a1ffdee-6d39-4749-8fe3-ad5401f1305c

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_94.hex_0e.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtAtA
import Theorems.hex_a1.hex_09.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtFD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) (h : FamilyFreeObjectInputs Fm YF) :
    familySecondSentenceLemmaOne Fm ∧ familyThetaUpInV0 Fm ∧ familyThetaUpInV0Small Fm ∧ familyExactRowOccurrence Fm ∧ familyRowMultiplicity Fm ∧ Conclusion1Family Fm YF ∧ Conclusion3Family Fm YF := by
  obtain ⟨-, ⟨hD, h1⟩, -, h52⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := stmtAtA Fm YF ⟨h1, h52⟩
  exact ⟨stmtFD Fm 0 hD, e2, e3, e4, e5, e1, e6⟩
end Formalism.MainNotions.PrimeDegreeVariant
