-- Prove2me | solution 1 for Formalism.L2.Col.ciBvecG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:04:24.570648+00:00
-- url     : https://prove2.me/submissions/66f7288f-b39d-4269-b6e2-d4dfc5270e71

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_Col_ciInX_apply
import Theorems.hex_71.hex_f0.Thm_Formalism_L2_Col_ciFIdx
import Theorems.hex_07.hex_c7.Thm_Formalism_L2_Col_ciScE_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ n c : ℕ} (hfr : c = 0 ∨ k₀ = n) (l : Fin n) :
    LocE.bvecG E q k₀ n c l.1 = Loc.inX E n c (Pi.single l 1) := by
  unfold LocE.bvecG
  rw [ciFIdx hfr (show l.1 < n + c by omega), ciScE_lt _ l.2, zpow_zero, one_smul]
  funext m
  rw [ciInX_apply]
  unfold Loc.eN
  by_cases hm : m.1 < n
  · rw [dif_pos hm]
    by_cases he : (⟨m.1, hm⟩ : Fin n) = l
    · rw [he, Pi.single_eq_same, if_pos (by rw [← he])]
    · rw [Pi.single_eq_of_ne he, if_neg (fun h => he (Fin.ext h))]
  · rw [dif_neg hm, if_neg (by omega)]
end Formalism.L2.Col
