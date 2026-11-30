-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.cmp_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:17:21.265599+00:00
-- url     : https://prove2.me/submissions/8177e79b-0f2e-470f-8b11-b60697a14ec8

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_lTensor_subtype_injective_of_retraction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (B : Type) [CommRing B] [Algebra R B] (e : ℕ) :
    Injective (cmp (R := R) (σ := σ) B e) := by
  refine (algebraTensorAlgEquiv R B).injective.comp
    (lTensor_subtype_injective_of_retraction (homogeneousSubmodule σ R e)
      ((homogeneousComponent e).codRestrict _ fun F => homogeneousComponent_mem e F) ?_ B)
  ext1 F
  exact Subtype.ext (homogeneousComponent_eq_self F.2)
end GlobalTheory.ZM.FormsFamily
