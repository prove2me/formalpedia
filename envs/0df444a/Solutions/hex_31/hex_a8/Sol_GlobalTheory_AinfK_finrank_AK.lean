-- Prove2me | solution 1 for GlobalTheory.AinfK.finrank_AK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:24.506255+00:00
-- url     : https://prove2.me/submissions/ed69eb17-87ac-4e0f-9adf-5239b13a5000

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_AinfK_finrank_WO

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
namespace GlobalTheory.AinfK
theorem _root_.solution : Module.finrank (Ainf l) (AK K) = Module.finrank ↥(K0 K) ↥K.1 :=
  (Module.finrank_baseChange (R := Ainf l) (S := W0 K) (M' := ↥(OL K))).trans (finrank_WO K)
end GlobalTheory.AinfK
