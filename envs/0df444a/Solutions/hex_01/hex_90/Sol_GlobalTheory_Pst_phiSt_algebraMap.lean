-- Prove2me | solution 1 for GlobalTheory.Pst.phiSt_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:58.188335+00:00
-- url     : https://prove2.me/submissions/05aa4598-93c1-4278-8754-1df6083ba22d

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_b3.hex_d8.Thm_GlobalTheory_Pst_phiB_algebraMap
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Pst.phiSt_C



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution (c : ↥(MaximalUnramifiedExtension l)) :
    phiSt P (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) c) = algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) (frobUr l c) := by
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, phiSt_C, phiB_algebraMap]
end GlobalTheory.Pst
