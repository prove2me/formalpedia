-- Prove2me | solution 1 for GlobalTheory.BoxFamily.exists_isBoxFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:28:56.768044+00:00
-- url     : https://prove2.me/submissions/b26832fe-8292-4a72-8f5d-edb3c8ba4989

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_4e.hex_ea.Thm_GlobalTheory_BoxFamily_exists_boxPull
import Theorems.hex_09.hex_a3.Thm_GlobalTheory_BoxFamily_box_fe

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
namespace GlobalTheory.BoxFamily
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R)
    (pD : IsPowDeg D' D j) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) (Fs : Fin j → Fam D F k),
    ∃ F' : Fam D' F k, IsBoxFam pD F k F' Fs := by
  intro hG R _ _ j D D' pD F _ _ k Fs
  choose s' hs using fun α' : D'.X => exists_boxPull pD.w pD.w_gen D.P.isLB D'.P.isLB (prB pD F) (famφ_pr pD F α')
    (fun i => (Fs i).s (pD.xe α' i))
  exact ⟨⟨s', box_fe pD F hG k Fs s' hs⟩, fun α' => ⟨famφ_pr pD F α', hs α'⟩⟩
end GlobalTheory.BoxFamily
