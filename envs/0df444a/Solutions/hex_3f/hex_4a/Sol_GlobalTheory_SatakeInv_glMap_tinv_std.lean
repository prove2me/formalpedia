-- Prove2me | solution 1 for GlobalTheory.SatakeInv.glMap_tinv_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:38:39.30487+00:00
-- url     : https://prove2.me/submissions/c22ea1ef-fd22-497d-8761-2b343eb65486

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_2f.hex_5d.Thm_GlobalTheory_SatakeInv_glMap_tinv_inv_le_iff
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_LatHecke_glMap_le_glMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.SatakeInv
theorem _root_.solution (X : GL (Fin r) K) (h : glMap X (std O K r).1 = (std O K r).1) :
    glMap (tinv X) (std O K r).1 = (std O K r).1 := by
  have h1 : glMap X⁻¹ (std O K r).1 = (std O K r).1 := by
    conv_lhs => rw [← h, ← glMap_mul, inv_mul_cancel, glMap_one]
  have a1 : glMap (tinv X) (std O K r).1 ≤ (std O K r).1 := by
    have := (glMap_tinv_inv_le_iff (O := O) X⁻¹).2 h1.le
    rwa [map_inv, inv_inv] at this
  have a2 : glMap (tinv X)⁻¹ (std O K r).1 ≤ (std O K r).1 := (glMap_tinv_inv_le_iff X).2 h.le
  refine le_antisymm a1 ?_
  have := (glMap_le_glMap_iff (tinv X) _ _).2 a2
  rwa [← glMap_mul, mul_inv_cancel, glMap_one] at this
end GlobalTheory.SatakeInv
