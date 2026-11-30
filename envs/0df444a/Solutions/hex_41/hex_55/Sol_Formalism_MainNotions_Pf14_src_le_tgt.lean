-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.src_le_tgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:35.936667+00:00
-- url     : https://prove2.me/submissions/eb55b7c5-6d3c-4904-a62c-31a52e4ebeb8

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_f0.hex_c2.Thm_Formalism_MainNotions_Pf14_colSpan_mul_le
import Theorems.hex_77.hex_e4.Thm_Formalism_MainNotions_Pf14_dD_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (p r : ℕ) (hp : (p : Qq) ≠ 0) (B : Matrix (Fin k) (Fin k) Qq) :
    colSpan W B ≤ colSpan W (B * dD Qq p r k) := by
  have h1 : B * dD Qq p r k * (Matrix.diagonal fun c : Fin k => if c.val < r then (p : W) else 1).map
      (algebraMap W Qq) = B := by
    rw [Matrix.mul_assoc, dD_mul (W := W) p r hp, Matrix.mul_one]
  calc colSpan W B = colSpan W (B * dD Qq p r k * (Matrix.diagonal fun c : Fin k =>
        if c.val < r then (p : W) else 1).map (algebraMap W Qq)) := by rw [h1]
    _ ≤ colSpan W (B * dD Qq p r k) := colSpan_mul_le _ _
end Formalism.MainNotions.Pf14
