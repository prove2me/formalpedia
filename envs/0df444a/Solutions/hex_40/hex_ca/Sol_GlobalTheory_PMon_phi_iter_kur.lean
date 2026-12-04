-- Prove2me | solution 1 for GlobalTheory.PMon.phi_iter_kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:27:50.805727+00:00
-- url     : https://prove2.me/submissions/fce91385-8101-4058-a677-d5c6b340e6a7

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Theorems.hex_14.hex_7f.Thm_GlobalTheory_PMon_fr_add
import Theorems.hex_c1.hex_18.Thm_GlobalTheory_PMon_fr_one
import Theorems.hex_b3.hex_d8.Thm_GlobalTheory_Pst_phiB_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
namespace GlobalTheory.PMon
theorem _root_.solution (m : ℕ) (c : ↥(MaximalUnramifiedExtension l)) :
    P.φB^[m] (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (fr l m c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, phiB_algebraMap, add_comm, fr_add, fr_one]
end GlobalTheory.PMon
