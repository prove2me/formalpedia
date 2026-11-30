-- Prove2me | solution 1 for MassDataIdxStIm.mem_sG_iff_flags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:25.064483+00:00
-- url     : https://prove2.me/submissions/451d1c16-3cc8-4023-8a7b-4cf131a024fa

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Theorems.hex_ab.hex_c0.Thm_MassDataIdxStIm_par_iff_flags

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {A : Type} [CommRing A] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (g : GL (Idx r k) A) :
    g ∈ sG A r k ↔ ColC (g : Matrix (Idx r k) (Idx r k) A) ∧ RowC ((g⁻¹ : GL (Idx r k) A) : Matrix (Idx r k) (Idx r k) A) :=
  par_iff_flags _ _ (Units.mul_inv g) (Units.inv_mul g)
end MassDataIdxStIm
