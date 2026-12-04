-- Prove2me | solution 1 for GlobalTheory.Mean4O.TieAr.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:09:06.28835+00:00
-- url     : https://prove2.me/submissions/4b803cd4-a500-4522-96bf-40b27c670f75

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_20.hex_82.Thm_GlobalTheory_Mean4O_TieAr_on_pos
import Theorems.hex_04.hex_e6.Thm_GlobalTheory_Mean4O_TieArOn_exists_family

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
namespace TieAr
theorem _root_.solution {A : SlopeTestRemainingChoices Y} (h : TieAr A) {L : Y.ALB} (hs : Y.semipos L) (hn : Y.nefFib L) (c : Y.Comp) :
    ∃ (m : ArMod (dimY Y)) (H : HermLB m.p), H.SemiPos (dimY Y) ∧ NefFib H ∧ IsRelModel A c L m H :=
  have ⟨m, H, h₁, h₂, h₃⟩ := h.on_pos.exists_family (L := L) ⟨hs, hn⟩
  ⟨m c, H c, h₁.1 hs c, h₂.1 hn c, h₃ c⟩
end TieAr
end GlobalTheory.Mean4O
