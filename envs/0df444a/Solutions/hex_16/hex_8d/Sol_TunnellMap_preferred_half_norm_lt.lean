-- Prove2me | solution 1 for TunnellMap.preferred_half_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:18:58.810019+00:00
-- url     : https://prove2.me/submissions/1179120c-0df8-485e-b740-98af206eb2cf

import Definitions.hex_10.hex_92.Def_TunnellMap_MidpointRecord
import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_9d.hex_57.Def_TunnellMap_QuadraticRoots
import Definitions.hex_b6.hex_92.Def_TunnellMap_TauLattice
import Definitions.hex_4c.hex_10.Def_TunnellMap_GeneratorRecovery
import Theorems.hex_7f.hex_5c.Thm_TunnellMap_isHalfSum_unique
import Theorems.hex_de.hex_93.Thm_TunnellMap_midpoint_parity
import Theorems.hex_08.hex_8e.Thm_TunnellMap_odd_third_ne_zero
import Theorems.hex_f4.hex_23.Thm_TunnellMap_qForm_halfSum_add_halfDiff
import Theorems.hex_92.hex_1c.Thm_TunnellMap_qForm_pos_of_ne_zero
import Theorems.hex_5b.hex_f8.Thm_TunnellMap_qForm_vsmul
attribute [local simp] TunnellMap.qForm_vsmul



set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hn : Odd n)
    {s : BResidual n} {t : AResidual n} (R : PreferredMidpointRecord s t) :
    R.multiplier ^ 2 * qForm R.direction < n := by
  obtain ⟨hPlus, hMinus, hPlusEq, _hPlusOdd, hMinusEq, hMinusOdd⟩ :=
    midpoint_parity hn s.1 R.target.1
  have hPlusEqRecord : hPlus = R.half :=
    isHalfSum_unique hPlusEq R.half_sum
  subst hPlus
  have hsum := qForm_halfSum_add_halfDiff s R.target R.half hMinus
    R.half_sum hMinusEq
  have hminusPos : 0 < qForm hMinus :=
    qForm_pos_of_ne_zero (odd_third_ne_zero hMinusOdd)
  have hhalfNorm : qForm R.half = R.multiplier ^ 2 * qForm R.direction := by
    rw [R.half_decomposition, qForm_vsmul]
  nlinarith
end TunnellMap
