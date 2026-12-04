-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius.IsFiniteOfDegree.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:23:38.857749+00:00
-- url     : https://prove2.me/submissions/da539bdd-ee44-4e24-b6a7-33899a016b9b

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius
namespace GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius
namespace IsFiniteOfDegree
theorem _root_.solution {C' C : Scheme.{0}} [IsIntegral C'] [IsIntegral C] {π : C' ⟶ C}
    {m n : ℕ} (h : IsFiniteOfDegree π m) (h' : IsFiniteOfDegree π n) : m = n :=
  h.2.2.symm.trans h'.2.2
end IsFiniteOfDegree
end GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius
