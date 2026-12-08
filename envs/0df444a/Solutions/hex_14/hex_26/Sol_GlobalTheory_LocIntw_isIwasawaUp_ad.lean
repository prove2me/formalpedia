-- Prove2me | solution 1 for GlobalTheory.LocIntw.isIwasawaUp_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:42:23.40329+00:00
-- url     : https://prove2.me/submissions/dfa84ede-26af-4e77-baa8-2047b00aea88

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_LocIntw_isIwasawaUp_ad_of
import Theorems.hex_0e.hex_c0.Thm_GlobalTheory_LocIntw_exists_mul_adele
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
variable (D : D7) (n : ℕ)
namespace GlobalTheory.LocIntw
theorem _root_.solution : IsIwasawaUp _ D.sp.cm.sig (StdUnn.Jst D n) (absA D) (StdUnn.K D n) :=
  isIwasawaUp_ad_of (isCMExt_host D) (exists_mul_adele D n)
end GlobalTheory.LocIntw
