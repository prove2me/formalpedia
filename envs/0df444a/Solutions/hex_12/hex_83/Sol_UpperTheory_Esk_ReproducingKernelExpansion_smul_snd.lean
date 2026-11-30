-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingKernelExpansion.smul_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:48.047665+00:00
-- url     : https://prove2.me/submissions/38deba35-c0a3-4292-baa3-77307e964c5c

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_bd.hex_14.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_E5OfReproducingFormula
import Theorems.hex_b8.hex_98.Thm_UpperTheory_Esk_Dat_mk_smulX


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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingKernelExpansion
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
namespace UpperTheory.Esk.ReproducingKernelExpansion
theorem _root_.solution (γ : PG F) (w : D.Xs) : γ • w = D.act γ.out w := by
  conv_lhs => rw [← QuotientGroup.out_eq' γ]
  exact D.mk_smulX γ.out w
end UpperTheory.Esk.ReproducingKernelExpansion
