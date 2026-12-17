-- Prove2me | solution 1 for GlobalTheory.T.exists_section_twistedLineBundle_nonzero_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:24.319482+00:00
-- url     : https://prove2.me/submissions/053d1384-f4ea-4ed5-991e-b844629bfd83

import Mathlib
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTwistedLineBundleNonzeroClosedFibre
import Mathlib
import Definitions.hex_df.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegExp
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTwistedLineBundleNonzeroClosedFibreStatement
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c9.hex_c7.Thm_GlobalTheory_TwistGen_exists_sec_nonzeroLocus_closedFibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R], IsAdicComplete (IsLocalRing.maximalIdeal R) R → ∀ (D : DegPre R) (α : D.X) (x : D.P.A.left), D.P.A.hom x = IsLocalRing.closedPoint R → ∃ σ : D.SecB 2 α, x ∈ nonzeroLocus σ := by
  first | exact @GlobalTheory.TwistGen.exists_sec_nonzeroLocus_closedFibre | exact GlobalTheory.TwistGen.exists_sec_nonzeroLocus_closedFibre | (intros; apply GlobalTheory.TwistGen.exists_sec_nonzeroLocus_closedFibre <;> assumption)
end _root_.GlobalTheory.T
