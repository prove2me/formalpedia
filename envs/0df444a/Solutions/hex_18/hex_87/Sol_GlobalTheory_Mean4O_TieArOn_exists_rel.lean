-- Prove2me | solution 1 for GlobalTheory.Mean4O.TieArOn.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:09:09.299482+00:00
-- url     : https://prove2.me/submissions/e4b4a998-6494-4375-a827-0bf181f585c3

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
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
namespace TieArOn
theorem _root_.solution {A : SlopeTestRemainingChoices Y} {S : Set Y.ALB} (h : TieArOn A S) {L : Y.ALB} (hL : L ∈ S) (c : Y.Comp) :
    ∃ (m : ArMod (dimY Y)) (H : HermLB m.p) (n : ℕ) (ν : ℝ) (r : m.X → Y.Pt → Prop), 0 < n ∧ 0 < ν ∧
      H.IsSelfInter (ν * (n : ℝ) ^ (dimY Y + 1) * Y.arSelfC L c) ∧
      gdeg H (dimY Y) = ν * (n : ℝ) ^ dimY Y * Y.geoC L c ∧
      (Y.semipos L → H.SemiPos (dimY Y)) ∧ (Y.nefFib L → NefFib H) ∧
      (∀ x, IsAlgPt x → ∃ y, r x y) ∧ (∀ y, Y.compPt y = c → ∃ x, r x y) ∧
      (∀ x y, r x y → IsAlgPt x ∧ Y.compPt y = c ∧ IsPtHt H x (n * A.ht L y)) ∧
      ∀ Z, A.dense c Z → Dense {x : m.X | ∃ y ∈ Z, r x y} := by
  obtain ⟨m, H, h₁, h₂, h₃⟩ := h.exists_family hL
  obtain ⟨n, ν, r, a₁, a₂, a₃, a₄, a₅⟩ := h₃ c
  exact ⟨m c, H c, n, ν, r, a₁, a₂, a₃, a₄, fun h => h₁.1 h c, fun h => h₂.1 h c, a₅⟩
end TieArOn
end GlobalTheory.Mean4O
