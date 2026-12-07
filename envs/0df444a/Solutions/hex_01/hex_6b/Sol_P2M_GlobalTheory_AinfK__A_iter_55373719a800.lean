-- Prove2me | solution 1 for P2M_GlobalTheory_AinfK__A_iter_55373719a800
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:42.267351+00:00
-- url     : https://prove2.me/submissions/689ffdad-417c-4e27-bde8-5ac83e751f4a

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_b4.hex_4a.Thm_GlobalTheory_AinfK_sigA_coeff_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
namespace GlobalTheory.AinfK
theorem _root_.solution (g : GQ l) (n : ℕ) (a : Ainf l) :
    Per.σA g ((⇑(Per.φA l))^[n] a) = (⇑(Per.φA l))^[n] (Per.σA g a) := by
  refine WittVector.ext fun i => ?_
  rw [coeff_iter, sigA_coeff_pt, sigA_coeff_pt, coeff_iter, map_pow]
end GlobalTheory.AinfK
