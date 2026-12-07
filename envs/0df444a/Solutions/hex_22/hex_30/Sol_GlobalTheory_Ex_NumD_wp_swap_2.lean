-- Prove2me | solution 2 for GlobalTheory.Ex.NumD.wp_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:43.816728+00:00
-- url     : https://prove2.me/submissions/be717df8-a1f0-4794-b3e6-3d0d69962a7a

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex
attribute [instance] NumB.grp
attribute [instance] NumD.add NumD.free NumD.fin
variable {O : Type} [CommRing O]
open GlobalTheory.Ex.NumD
variable (N : NumD O)
theorem solution {k : ℕ} (p p' : N.QT k) : N.wp p' p = (N.wp p p')⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
