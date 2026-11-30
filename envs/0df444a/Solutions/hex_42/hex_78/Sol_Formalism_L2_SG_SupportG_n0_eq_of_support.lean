-- Prove2me | solution 1 for Formalism.L2.SG.SupportG.n0_eq_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:08.258498+00:00
-- url     : https://prove2.me/submissions/9e11c7c3-f40a-478c-9324-82e877a47eb5

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Theorems.hex_c8.hex_8d.Thm_Formalism_L2_SG_SupportG_n0_eq_of_normG_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.SupportG
theorem _root_.solution (hS : SupportLemma D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) {T T' : ℕ}
    {w w' : Point D.host.E (D.R.rS + 1)} (hf : (Function.mulSupport fun p => KtopP M δ T T' p w w').Finite)
    (h : KtopG M δ T T' w w' ≠ 0) (c : ℝ) : n0 c T T' w = n0 c T T' w' := by
  exact n0_eq_of_normG_eq (hS δ M hA T T' w w' hf h) c
end Formalism.L2.SG.SupportG
