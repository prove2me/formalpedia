-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.QB.lam_addC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:11:08.69125+00:00
-- url     : https://prove2.me/submissions/9f7a3ca7-9fbd-484c-9bb0-efc580a41ac6

import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
import Definitions.hex_31.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamAddC
import Theorems.hex_d1.hex_71.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_caseC
import Theorems.hex_50.hex_84.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_lam_eq
import Theorems.hex_fc.hex_3c.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_lcoef_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K] {r : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf.QB
theorem _root_.solution (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K) (j0 : Fin r) (c : K)
    (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K)
    (hv : ∀ l j : Fin (r + 1 + 1), l < j → colAddGen K l j v = rename some v)
    (ht : ∀ l j : Fin (r + 1 + 1), l < j → colAddGen K l j t = rename some t) :
    colAdd K 0 (midI r j0) c (lamOf K r L (blockEmb K true v * blockEmb K false t)) =
      lamOf K r L (blockEmb K true v * blockEmb K false t) := by
  rw [lam_eq, lcoef_comm, map_mul, caseC j0 c true v hv, caseC j0 c false t ht]
end Formalism.MainNotions.flipOneThree.Pf.QB
