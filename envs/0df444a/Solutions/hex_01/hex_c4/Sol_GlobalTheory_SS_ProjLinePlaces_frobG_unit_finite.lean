-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.frobG_unit_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:39:22.576986+00:00
-- url     : https://prove2.me/submissions/2ae2008c-c2af-4d2a-a97d-e073b0a844cd

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_e6.hex_7b.Thm_GlobalTheory_SS_ProjLinePlaces_frobG_one_iff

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
theorem _root_.solution (k : Type) [Field k] [Fintype k] :
    FrobG (𝟙_ (Over (Sp k))) 1 (Fintype.card k) := by
  refine (frobG_one_iff _ _).2 fun U _ f => ⟨1, le_rfl, ?_⟩
  by_cases hU : U = ⊤
  · obtain ⟨c, rfl⟩ := (cst_bijective (𝟙 (Spec (CommRingCat.of k))) hU).2 f
    rw [pow_one]
    exact (congrArg _ (FiniteField.pow_card c).symm).trans (map_pow _ _ _)
  · have hb : U = ⊥ := by
      apply le_bot_iff.1
      intro x hx
      refine absurd (top_unique fun y _ => ?_) hU
      have : y = x := Subsingleton.elim (α := PrimeSpectrum k) _ _
      exact this ▸ hx
    subst hb
    exact Subsingleton.elim _ _
end GlobalTheory.SS.ProjLinePlaces
