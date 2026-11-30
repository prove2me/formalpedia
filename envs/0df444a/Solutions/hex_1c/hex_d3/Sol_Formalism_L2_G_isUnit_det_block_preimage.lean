-- Prove2me | solution 1 for Formalism.L2.G.isUnit_det_block_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:50.553187+00:00
-- url     : https://prove2.me/submissions/0d7b58d8-1a61-4bf8-ad26-2da550c158dc

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_2d.hex_74.Thm_Formalism_L2_G_isUnit_det_cRev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] {n : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (z : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ)
    (hz : ∀ v s, IsUnit (z v s).det) (x : Σ v : Fin P.nV, Fin (P.n' v)) : IsUnit (blockPreimageMatrix P z x).det := by
  unfold blockPreimageMatrix
  split_ifs
  · exact hz _ _
  · exact isUnit_det_cRev P _ (hz _ _)
end Formalism.L2.G
