-- Prove2me | solution 2 for GlobalTheory.HeightCounting.exists_wdSide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:31.544483+00:00
-- url     : https://prove2.me/submissions/19a0f88c-d392-44e1-9ae4-5d4d1106175e

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_66.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyWdSideOfTie
import Definitions.hex_f5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWdSide
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_HeightCounting_nonempty_wdSide_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.HeightCounting
theorem _root_.solution : GlobalTheory.Published.DeRhamPotSemistable → ∀ (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut), Nonempty (WDSide D T) :=
  fun hB D T => nonempty_wdSide_of_tie hB D T
end GlobalTheory.HeightCounting
