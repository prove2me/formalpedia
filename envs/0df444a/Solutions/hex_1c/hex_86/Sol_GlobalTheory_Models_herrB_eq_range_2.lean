-- Prove2me | solution 2 for GlobalTheory.Models.herrB_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:17.784951+00:00
-- url     : https://prove2.me/submissions/73859a7d-e193-4ef1-8882-07f5970c957b

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.AdmLoc
open ReciprocityTheory.Def (Z1)
variable {k G : Type} [Field k] [Group G]
variable {l n : ℕ} {R : RingPG k l}
theorem solution {m : ℕ} (D : ModPG R n (Vc k m)) : herrB D = LinearMap.range (herrD D) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
