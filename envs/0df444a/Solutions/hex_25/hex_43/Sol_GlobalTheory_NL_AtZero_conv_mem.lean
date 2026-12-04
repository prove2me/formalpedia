-- Prove2me | solution 1 for GlobalTheory.NL.AtZero.conv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:31.75794+00:00
-- url     : https://prove2.me/submissions/4ca6ff22-8acc-4d8b-9352-515047527779

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_20.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescendsStatement
import Definitions.hex_94.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLeStatement
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_54.hex_96.Thm_GlobalTheory_NL_FullDown_conv_finite
import Theorems.hex_1c.hex_ea.Thm_GlobalTheory_NL_Model_conv_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.AtZero
variable {L M ι : Type} [Field L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.AtZero
theorem _root_.solution (e : PowerSeries L) {u : ℤ → M} {m : ℤ} (hm : ∀ k < m, u k = 0) (k : ℤ)
    (S : Submodule L M) (hS : ∀ j : ℕ, PowerSeries.coeff j e ≠ 0 → u (k - j) ∈ S) :
    conv e u k ∈ S := by
  unfold conv
  rw [finsum_eq_sum _ (Model.conv_finite e hm k)]
  refine S.sum_mem fun j _ => ?_
  by_cases hj : PowerSeries.coeff j e = 0
  · rw [hj, zero_smul]; exact S.zero_mem
  · exact S.smul_mem _ (hS j hj)
end GlobalTheory.NL.AtZero
