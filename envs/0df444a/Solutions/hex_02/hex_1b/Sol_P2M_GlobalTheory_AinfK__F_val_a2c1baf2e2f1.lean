-- Prove2me | solution 1 for P2M_GlobalTheory_AinfK__F_val_a2c1baf2e2f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:42.861945+00:00
-- url     : https://prove2.me/submissions/861a7053-4471-4a25-af82-f07a70d12435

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
theorem _root_.solution (g : ↥(GK K)) (z : Fq l (fK K)) :
    Per.σF (g : GQ l) (Fq.val l (fK K) z) = Fq.val l (fK K) z :=
  (sigA_coeff_pt l (g : GQ l) (wA l (fK K) (WittVector.teichmuller l z)) 0).symm.trans
    (congrArg (WittVector.coeff · 0) (σA_wA g (WittVector.teichmuller l z)))
end GlobalTheory.AinfK
