-- Prove2me | solution 1 for GlobalTheory.SkewMove.coprime_span_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:01:01.394482+00:00
-- url     : https://prove2.me/submissions/fd48e18b-0a4f-4124-acb0-d178658edff5

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_FunObj_SqNum_IsMinPol_ne_zero
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_Square_Sq_Twisted_ne_zero
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}
namespace GlobalTheory.SkewMove
theorem _root_.solution (𝔪 : Ideal (𝓞 D.host.E)) (hcop : IsCoprime 𝔪 (D.host.conj • 𝔪)) {q : ℕ}
    (hq : q.Prime) (hi : InertQ D q) : IsCoprime 𝔪 (Ideal.span {(q : 𝓞 D.host.E)}) := by
  rw [Ideal.isCoprime_iff_sup_eq] at hcop ⊢
  by_contra h
  obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ h
  have hqP : (q : 𝓞 D.host.E) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hqP
    exact hq.ne_zero (by exact_mod_cast hqP)
  have hPP := hi P hPm.isPrime hP0 hqP
  have h𝔪 : 𝔪 ≤ P := le_trans le_sup_left hle
  have h𝔪' : D.host.conj • 𝔪 ≤ P := by
    intro x hx
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hx
    rw [← hPP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact h𝔪 hx
  exact hPm.ne_top (top_le_iff.1 (hcop ▸ sup_le h𝔪 h𝔪'))
end GlobalTheory.SkewMove
