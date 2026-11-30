-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.gUp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:20:43.602081+00:00
-- url     : https://prove2.me/submissions/bc4214d0-bb1a-44a9-a651-12bfb46cd012

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_4b.hex_73.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_pQ_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_70.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution {p : ℕ} (h : Res (p : W) F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) :
    IsUnit (gUp p g).det := by
  unfold gUp
  rw [Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero (pQ_ne (Qq := Qq) h))).pow _).mul hg
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
