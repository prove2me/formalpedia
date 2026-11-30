-- Prove2me | Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerate
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:00:56.377296+00:00
-- url     : https://prove2.me/theorems/41db1e7a-28d1-43e4-98a9-66a6a000350d
-- title:
--   Degenerate Direction Of Not Nondegenerate
-- statement:
--   Definitions and structural lemmas for Degenerate Direction Of Not Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DegenerateDirectionOfNotNondegenerate.lean

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
namespace GlobalTheory.AlphaPair.Reduce
open Formalism.MainNotions.ModuliIntegralCharts.H1.FBMap
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
def addDefect (F : Fin d → PS R 2 d) (ga : Fin d → PowerSeries R) (i : Fin d) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.subst (fun q : Fin 2 × Fin d =>
    MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X q.1 : MvPowerSeries (Fin 2) R)) (ga q.2)) (F i) -
    MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) (ga i)
def cob (F : Fin d → PS R 2 d) (b : PS R 1 d) : PS R 2 d :=
  ev (n := 2) ![addOf F (pt R d 0) (pt R d 1)] b - ev (n := 2) ![pt R d 0] b - ev (n := 2) ![pt R d 1] b
end Ring
end GlobalTheory.AlphaPair.Reduce
end


