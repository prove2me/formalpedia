-- Prove2me | solution 1 for GlobalTheory.PhiGam.SenAdd.sh_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:05.937956+00:00
-- url     : https://prove2.me/submissions/5a1a4cf4-99b6-4cca-aa79-9c07754fe641

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
import Theorems.hex_27.hex_06.Thm_GlobalTheory_PhiGam_sh_le_sh_of_le
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_PhiGam_sh_zero_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenAdd
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
omit [Module k V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.SenAdd
theorem _root_.solution (N : Submodule k⟦X⟧ V) : sh 1 N ≤ N := by
  have := sh_le_sh_of_le (zero_le_one' ℤ) N
  rwa [sh_zero_eq] at this
end GlobalTheory.PhiGam.SenAdd
