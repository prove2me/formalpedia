-- Prove2me | solution 2 for GlobalTheory.UPel.IntSim.scalar_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:40.642666+00:00
-- url     : https://prove2.me/submissions/79bf53ef-58bc-429e-8c55-efe673906668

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
theorem solution (D : Datum F) (m : ℕ) (hm : m.Coprime p) : (scalar D m hm).c = m ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
