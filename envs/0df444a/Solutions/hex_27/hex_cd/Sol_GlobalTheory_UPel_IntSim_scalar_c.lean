-- Prove2me | solution 1 for GlobalTheory.UPel.IntSim.scalar_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:31:56.976496+00:00
-- url     : https://prove2.me/submissions/831e5ca2-9428-4494-8c14-80e6e3e49242

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeRel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open GlobalTheory.UPel.IntSim
variable {D : Datum F} {p : ℕ}
namespace GlobalTheory.UPel.IntSim
theorem _root_.solution (D : Datum F) (m : ℕ) (hm : m.Coprime p) : (scalar D m hm).c = m ^ 2 := rfl
end GlobalTheory.UPel.IntSim
