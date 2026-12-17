-- Prove2me | solution 1 for GlobalTheory.CovTest.bcFl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:53:42.667735+00:00
-- url     : https://prove2.me/submissions/54c80237-0c87-464c-8873-2aea782a2963

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.VB
open GlobalTheory GlobalTheory.CovTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam.Pad
variable {D : D7} (Y : ShimX D.what₂.Tau)
namespace GlobalTheory.CovTest
theorem _root_.solution : bcFl Y =
    -(((Y.j : ℝ) - 1) / Y.j) * testI Y + -(((Y.N : ℝ) - Y.j - 1) / ((Y.N : ℝ) - Y.j)) * -testI Y := by
  have h₁ : (Y.j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 Y.j_pos)
  have h₂ : (Y.N : ℝ) - Y.j ≠ 0 := (sub_pos.2 (Nat.cast_lt.2 Y.j_lt)).ne'
  rw [bcFl]
  field_simp
  ring
end GlobalTheory.CovTest
