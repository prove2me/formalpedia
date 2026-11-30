-- Prove2me | Definitions.hex_c6.hex_ff.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramPush
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GGramPush
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:38:55.497467+00:00
-- url     : https://prove2.me/theorems/c6ff488f-b31a-5dad-8082-99bbc9a1e3fc
-- title:
--   GGram Push
-- statement:
--   Definitions and structural lemmas for GGram Push, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GGramPush.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder CategoryTheory.Obj
namespace PositivityTheory.Xgf.ChartPullbackComposition
variable {X X' X'' : Scheme.{0}}
def chartPullComp (L : LB X) (φ : X' ⟶ X) (ψ : X'' ⟶ X') : ChartPull (L.pull (ψ ≫ φ)) (L.pull φ) ψ where
  idx J := J
  le J y hy := (mem_pull (F := φ)).2 ((mem_pull (F := ψ ≫ φ)).1 hy)
  g y J J' hj hj' := by
    have h1 : ψ y ∈ (L.pull φ).U J := (mem_pull (F := φ)).2 ((mem_pull (F := ψ ≫ φ)).1 hj)
    have h2 : ψ y ∈ (L.pull φ).U J' := (mem_pull (F := φ)).2 ((mem_pull (F := ψ ≫ φ)).1 hj')
    refine (gm_pull_g L (ψ ≫ φ) (𝟙 _) y J J' hj hj').trans ?_
    refine Eq.trans ?_ (gm_pull_g L φ ψ y J J' h1 h2).symm
    rw [Category.id_comp]
end PositivityTheory.Xgf.ChartPullbackComposition
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


