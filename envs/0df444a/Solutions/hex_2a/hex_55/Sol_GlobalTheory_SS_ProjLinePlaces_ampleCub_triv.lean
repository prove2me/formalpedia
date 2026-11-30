-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.ampleCub_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:55.819417+00:00
-- url     : https://prove2.me/submissions/d198071d-aa4e-4a13-b328-f9c7b1112951

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_45.hex_1b.Thm_GlobalTheory_AbLaw_pw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.SS.ProjLinePlaces
theorem _root_.solution {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsAffine G.left] :
    AmpleCub G (Inh.trivLB _) := by
  refine ⟨Inh.trivLB_isLB _, ⟨⟨fun _ => 1⟩, fun i j => ?_⟩, ⟨⟨fun _ => 1⟩, fun i j => ?_⟩, 1, le_rfl, fun x => ?_⟩
  · exact (map_one _).trans ((congrArg₂ (· * ·) (Inh.linComb_triv_g _ _ i j) (map_one _)).trans (_root_.one_mul _)).symm
  · exact (map_one _).trans ((congrArg₂ (· * ·) (Inh.linComb_triv_g _ _ i j) (map_one _)).trans (_root_.one_mul _)).symm
  · rw [Nat.cast_one, pw_one]
    refine ⟨oneSec _, ?_, ?_⟩ <;> rw [nonzeroLocus_oneSec]
    · trivial
    · exact isAffineOpen_top _
end GlobalTheory.SS.ProjLinePlaces
