-- Prove2me | solution 1 for GlobalTheory.IntTerm.isUn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:14.649171+00:00
-- url     : https://prove2.me/submissions/291bb705-34e6-4e7d-8a2d-e67e1cada83e

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_ee.hex_59.Thm_GlobalTheory_SgGlob_isUn_of_mul_eq_one
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_SgGlob_isUnit_det_of_isUn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hJ : IsUnit J.det) (hs : IsUn σ J s) : IsUn σ J s⁻¹ :=
  isUn_of_mul_eq_one hs (Matrix.mul_nonsing_inv _ (isUnit_det_of_isUn hJ hs))
end GlobalTheory.IntTerm
