-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.OpenDisc.l_pow_inv_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:50:12.009574+00:00
-- url     : https://prove2.me/submissions/99558433-3aca-46fa-b079-087d14637362

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
namespace GlobalTheory.HWL.Cmp.OpenDisc
theorem _root_.solution (s : ℕ) : (((l : ℚ_[l]) ^ s)⁻¹) ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
end GlobalTheory.HWL.Cmp.OpenDisc
