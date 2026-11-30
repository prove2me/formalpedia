-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.act_mul_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:18:39.279415+00:00
-- url     : https://prove2.me/submissions/9d24d288-0574-4f7a-a8e1-59d6cf746015

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_c5.hex_bd.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_act_apply
import Theorems.hex_43.hex_82.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_smul_center

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (γ c : GL (Fin 2) F) (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (z : X I) :
    D.act (γ * c) z = D.act γ z := by
  funext v
  rw [act_apply, act_apply, map_mul, mul_smul, smul_center D v c hc]
end UpperTheory.Esk.KernelTermsInvariantLemmas
