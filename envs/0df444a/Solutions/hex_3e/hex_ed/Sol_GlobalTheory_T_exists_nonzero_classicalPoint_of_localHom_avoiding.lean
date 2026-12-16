-- Prove2me | solution 1 for GlobalTheory.T.exists_nonzero_classicalPoint_of_localHom_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:04:41.600483+00:00
-- url     : https://prove2.me/submissions/36a86fcb-dd3d-46c9-8805-84920326c7e6

import Mathlib
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoiding
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_d8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement
import Theorems.hex_42.hex_df.Thm_GlobalTheory_Izumi_exists_ne_zero_forall_exists_cen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (U : M.Z.Opens), (U : Set M.Z).Nonempty → ∀ x : M.Z, ∃ s : M.O x, s ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (χ : M.O x →+* OO p), IsLocalHom χ → χ s ≠ 0 → ∃ y : Sp (OO p) ⟶ M.Z, M.Cen U x y ∧ ∀ a : M.O x, M.val (gPt p ≫ y) a = ((χ a : OO p) : PadicAlgCl p) := by
  first | exact @GlobalTheory.Izumi.exists_ne_zero_forall_exists_cen | exact GlobalTheory.Izumi.exists_ne_zero_forall_exists_cen | (intros; apply GlobalTheory.Izumi.exists_ne_zero_forall_exists_cen <;> assumption)
end _root_.GlobalTheory.T
