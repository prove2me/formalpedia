-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.norm_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:19.761399+00:00
-- url     : https://prove2.me/submissions/7079a4a7-5aa2-46c1-a457-0721060bed6b

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_97.hex_9a.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_inv
import Theorems.hex_35.hex_89.Thm_Formalism_MainNotions_OrbitPlaces_mem_intW_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
variable (w : D.what₂.places.Pl) (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w])
  (hint : ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1)
include hint
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {X Y : D.what₂.LL} (hX : X ≠ 0) (hY : Y ≠ 0) :
    ‖iL X‖ ≤ ‖iL Y‖ ↔ vAdd (D.plEq w) Y ≤ vAdd (D.plEq w) X := by
  have hYn : 0 < ‖iL Y‖ := norm_pos_iff.2 ((map_ne_zero iL).2 hY)
  have h1 : ‖iL (X * Y⁻¹)‖ = ‖iL X‖ / ‖iL Y‖ := by rw [map_mul, map_inv₀, norm_mul, norm_inv, div_eq_mul_inv]
  rw [← div_le_one hYn, ← h1, ← hint, mem_intW_iff w (mul_ne_zero hX (inv_ne_zero hY)),
    vAdd_mul w hX (inv_ne_zero hY), vAdd_inv w hY]
  constructor <;> intro h <;> omega
end Formalism.MainNotions.OrbitPlaces
