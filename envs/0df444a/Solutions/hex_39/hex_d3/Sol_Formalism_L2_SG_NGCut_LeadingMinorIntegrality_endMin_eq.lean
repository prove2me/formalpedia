-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.endMin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:54:48.92528+00:00
-- url     : https://prove2.me/submissions/7a13bdd5-2f00-4929-a5c0-b608515846e3

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_da.hex_f5.Thm_Formalism_MainNotions_BesselShellMomentBounds_E5minor_eq
import Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K]
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {r : ℕ} (w : Point K (r + 1)) (a : Fin (toPts w).1.length) :
    endMin (toPts w) a = leadingPrincipalMinor (ptMat w) (endIdx (toPts w) a) := by
  unfold endMin endIdx
  rw [ptMat_eq]
  exact E5minor_eq (toComp w) (toT w) a
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
