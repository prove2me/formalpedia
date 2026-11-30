-- Prove2me | solution 1 for UpperTheory.Esk.KappaPackingLemmas.kap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:16:14.456799+00:00
-- url     : https://prove2.me/submissions/4ea72741-fde1-4149-ba77-514d4ed23fed

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_be.hex_69.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfPack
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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KappaPackingLemmas
variable {F I Gf : Type} [Field F] [Group Gf]
namespace UpperTheory.Esk.KappaPackingLemmas
theorem _root_.solution (hb : B1b) (D : Dat F I Gf) (δ : PG F) (a b : D.Xs) (v : I) :
    kap ((δ • a : D.Xs) v) ((δ • b : D.Xs) v) = kap (a v) (b v) := by
  induction δ using QuotientGroup.induction_on with
  | H g =>
    rw [Dat.mk_smulX, Dat.mk_smulX]
    exact hb.2.2.2.1 (D.r v g) (a v) (b v)
end UpperTheory.Esk.KappaPackingLemmas
