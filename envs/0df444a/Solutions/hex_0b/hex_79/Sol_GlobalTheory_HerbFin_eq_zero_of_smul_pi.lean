-- Prove2me | solution 1 for GlobalTheory.HerbFin.eq_zero_of_smul_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:54:55.524131+00:00
-- url     : https://prove2.me/submissions/d5548455-632f-4250-b913-cdf029d1999b

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
import Theorems.hex_a2.hex_fd.Thm_GlobalTheory_HerbFin_eq_zero_of_smul_RS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]
namespace GlobalTheory.HerbFin
theorem _root_.solution (a : S → Int0 v) {N : ℕ} {c : Int0 v} (hc : c ≠ 0)
    {y : Fin N → RS a} (h : c • y = 0) : y = 0 := by
  funext i
  have h3 := congrFun h i
  simp only [Pi.smul_apply, Pi.zero_apply] at h3
  exact eq_zero_of_smul_RS a hc h3
end GlobalTheory.HerbFin
