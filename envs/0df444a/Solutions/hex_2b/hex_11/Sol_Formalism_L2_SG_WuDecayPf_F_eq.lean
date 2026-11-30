-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.F_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:36.892491+00:00
-- url     : https://prove2.me/submissions/63f9e568-95ce-4f91-a653-aff5533b5512

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_da.hex_e4.Thm_Formalism_L2_SG_WuDecayPf_opn_nonneg
import Theorems.hex_85.hex_92.Thm_Formalism_L2_SG_WuDecayPf_gW_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (y : X.B.I.Ginf) :
    ‖mX X y‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) = ‖∏ v, gW X v (y v)‖ₑ := by
  rw [Real.enorm_eq_ofReal (Finset.prod_nonneg fun v _ => gW_nonneg X v (y v))]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  unfold gW normInf mX Formalism.L2.SG.ProjRows.mInf
  rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun v _ => opn_nonneg _), ← Finset.prod_mul_distrib]
end Formalism.L2.SG.WuDecayPf
