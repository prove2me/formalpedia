-- Prove2me | Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T07:44:23.168986+00:00
-- url     : https://prove2.me/theorems/c5889a55-cf4f-4a8e-b07e-5b8b72b3e88d
-- title:
--   Ample Pt
-- statement:
--   Definitions and structural lemmas for Ample Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/AmplePt.lean

import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
section
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
def chartPullIn (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y) :
    ChartPull (LB.LinComb L (fun k => h ≫ φ k) ε) ((LB.LinComb L φ ε).pull h) (𝟙 Y') :=
  have le : ∀ j : K → L.ι, LB.wchart L (fun k => h ≫ φ k) j ≤ ((LB.LinComb L φ ε).pull h).U (fun _ => j) := fun j y hy =>
    (mem_pull (L := LB.LinComb L φ ε)).2 (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k)
  { idx := fun j _ => j
    le := le
    g := fun y j j' hj hj' => ((chartPullSame L _ φ ε h fun _ => rfl).g y j j' hj hj').trans
      ((gm_pull_g (LB.LinComb L φ ε) h (𝟙 Y') y _ _ (le j hj) (le j' hj')).trans (by rw [Category.id_comp]; rfl)).symm }
def chartPullOut (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y) (ψ : K → (Y' ⟶ X)) (e : ∀ k, ψ k = h ≫ φ k) :
    ChartPull ((LB.LinComb L φ ε).pull h) (LB.LinComb L ψ ε) (𝟙 Y') := by
  obtain rfl : ψ = fun k => h ≫ φ k := funext e
  exact
    have le : ∀ J : PUnit → K → L.ι, ((LB.LinComb L φ ε).pull h).U J ≤ LB.wchart L (fun k => h ≫ φ k) (J PUnit.unit) :=
      fun J y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 ((mem_pull (L := LB.LinComb L φ ε)).1 hy) k
    { idx := fun J => J PUnit.unit
      le := le
      g := fun y J J' hj hj' => ((gm_pull_g (LB.LinComb L φ ε) h (𝟙 Y') y J J' hj hj').trans (by rw [Category.id_comp]; rfl)).trans
        ((chartPullSame L _ φ ε h fun _ => rfl).g y _ _ (le J hj) (le J' hj')).symm }
end
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left} {L' : LB A'.left}
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


