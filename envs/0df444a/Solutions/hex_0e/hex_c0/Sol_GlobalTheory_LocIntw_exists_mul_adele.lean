-- Prove2me | solution 1 for GlobalTheory.LocIntw.exists_mul_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:09:32.940011+00:00
-- url     : https://prove2.me/submissions/c11ee4a3-7fe6-4139-8b99-43fb734d7e67

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_bc.hex_7c.Thm_GlobalTheory_StdUnn_Iwasawa_exists_mul
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul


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
theorem _root_.solution (g : StdUnn.G D n) : ∃ p : upperParabolic (AF D.host.F) D.sp.cm.sig (StdUnn.Jst D n),
    ∃ k ∈ KUpAd D.sp.cm.sig (StdUnn.Jst D n), g = p * k := by
  obtain ⟨p, hp, k, hk, e⟩ := StdUnn.Iwasawa.exists_mul D n g
  exact ⟨⟨p, hp⟩, k, hk, e⟩
end GlobalTheory.LocIntw
