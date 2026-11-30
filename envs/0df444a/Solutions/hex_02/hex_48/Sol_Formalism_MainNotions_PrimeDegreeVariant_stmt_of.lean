-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:32.483326+00:00
-- url     : https://prove2.me/submissions/2f8a28a5-d153-4031-b1c0-8835e39e91d2

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_5e.hex_d9.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtA
import Theorems.hex_77.hex_36.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtD
import Theorems.hex_98.hex_4c.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtK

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
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) (sB : SecondFromFirstStatement Y C) : Stmt Y C := by
  intro h
  obtain ⟨h6, ⟨hD, hA⟩, h0, h0s, h51, hL⟩ := h
  obtain ⟨hC, hp0, hp5⟩ := sB ⟨h6, hA, h0, h51⟩
  obtain ⟨h1, he, h3, hV, hV0, hR0, hR⟩ := stmtA Y C hA
  exact ⟨hC, hp0, stmtD D hD, hV, hV0, hR0, hR, hp5, stmtK Y C ⟨hA, h0s, hL⟩, h1, he, h3⟩
end Formalism.MainNotions.PrimeDegreeVariant
