-- Prove2me | solution 1 for GlobalTheory.Mean4O.TieArOn.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:43:40.518502+00:00
-- url     : https://prove2.me/submissions/824e995d-4425-4c3a-9a36-b0dd8d43869e

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_bb.hex_4f.Thm_GlobalTheory_Mean4O_IsBundleModel_exists_rel
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}
namespace GlobalTheory.Mean4O
namespace TieArOn
theorem _root_.solution {A : SlopeTestRemainingChoices Y} {S : Set Y.ALB} (h : TieArOn A S) {L : Y.ALB} (hL : L ∈ S) :
    ∃ (m : Y.Comp → ArMod (dimY Y)) (H : ∀ c, HermLB (m c).p), (Y.semipos L ↔ ∀ c, (H c).SemiPos (dimY Y)) ∧
      (Y.nefFib L ↔ ∀ c, NefFib (H c)) ∧ ∀ c, IsRelModel A c L (m c) (H c) := by
  obtain ⟨sp, nf, h₀, h⟩ := h
  have key := fun c => (h c).elim fun _ h => h.elim fun _ h => IsBundleModel.exists_rel h.1 (h.2 L hL)
  choose m H h₁ h₂ h₃ using key
  exact ⟨m, H, (h₀ L hL).1.trans (forall_congr' h₁), (h₀ L hL).2.trans (forall_congr' h₂), h₃⟩
end TieArOn
end GlobalTheory.Mean4O
