-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.IsFac.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:57:17.778889+00:00
-- url     : https://prove2.me/submissions/4d0640e9-b836-4690-b792-5c91194755a2

import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Theorems.hex_f1.hex_73.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa
import Theorems.hex_50.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWjRg_mul
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_mul
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_smul_pow
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace IsFac
theorem _root_.solution {w : O} {f f' sg sg' : RHH O X} {o o' : ℕ} (h : IsFac w f o sg) (h' : IsFac w f' o' sg') :
    IsFac w (f * f') (o + o') (sg * sg') where
  inA := by
    have := inWj_mul ((inA_iff_wj w).1 h.inA) ((inA_iff_wj w).1 h'.inA)
    exact (inA_iff_wj w).2 this
  ord := fun g hg => inWjRg_mul (h.ord g hg) (h'.ord g hg)
  sym := by
    have e : liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 (f * f') - (w ^ (o + o')) • (sg * sg') =
        (liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f - (w ^ o) • sg) *
            liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f' +
          ((w ^ o) • sg) * (liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f' - (w ^ o') • sg') := by
      rw [map_mul, pow_add, mul_smul_mul_comm]
      ring
    rw [e]
    have a1 := inWj_mul h.sym (h'.ord 1 (isGLW_one' _))
    have a2 := inWj_mul (wj_smul_pow ((inA_iff_wj w).1 h.sgInt) o) h'.sym
    have e1 : o + 1 + o' = o + o' + 1 := by ring
    have e2 : 0 + o + (o' + 1) = o + o' + 1 := by ring
    rw [e1] at a1
    rw [e2] at a2
    exact (wjSub w (o + o' + 1)).add_mem a1 a2
  sgInt := by
    have := inWj_mul ((inA_iff_wj w).1 h.sgInt) ((inA_iff_wj w).1 h'.sgInt)
    exact (inA_iff_wj w).2 this
end IsFac
end Formalism.MainNotions.ColumnSystems.Pf
