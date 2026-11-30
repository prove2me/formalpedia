-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.not_frobG_unit_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:50.196068+00:00
-- url     : https://prove2.me/submissions/8bdb4ed1-cadb-4446-8e34-3d38b30ca3e1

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
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) : ¬ FrobG (𝟙_ (Over (Sp ℚ))) 1 q := by
  intro h
  have hb := cst_bijective (𝟙 (Spec (CommRingCat.of ℚ))) (W := ⊤) rfl
  haveI : IsAffine (𝟙_ (Over (Sp ℚ))).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨m, hm, e⟩ := (frobG_one_iff _ _).1 h ⊤ (isAffineOpen_top _)
    (cst (𝟙 (Spec (CommRingCat.of ℚ))) ⊤ 2)
  have e' : (2 : ℚ) = 2 ^ (q ^ m) := hb.1 (e.trans (map_pow _ _ _).symm)
  have h1 : 1 < q ^ m := Nat.one_lt_pow (by omega) (by omega)
  have := pow_lt_pow_right₀ (one_lt_two (α := ℚ)) h1
  rw [pow_one, ← e'] at this
  exact lt_irrefl _ this
end GlobalTheory.SS.ProjLinePlaces
