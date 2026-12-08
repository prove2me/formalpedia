-- Prove2me | solution 2 for GlobalTheory.GeomPointSections.pw_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:23:49.359152+00:00
-- url     : https://prove2.me/submissions/a12fc161-45e4-48c0-ba58-a84c41c77541

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
theorem solution {Z : Scheme.{0}} (w : LB.Iso L' (L.pull F)) (φ' : K → (Y' ⟶ X')) (ε : K → ℤ) (k : Y ⟶ Y')
    (r : Z ⟶ Y) (z : Z) (p : K → L.ι) (q : K → L'.ι) :
    pw w (fun i => k ≫ φ' i) ε r z p q = pw w φ' ε (r ≫ k) z p q := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
