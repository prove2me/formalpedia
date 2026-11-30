-- Prove2me | solution 1 for PI.WAU.B.T_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T12:56:10.275958+00:00
-- url     : https://prove2.me/submissions/17008c05-4a39-4281-9514-c4ecb0abe80c

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_fc.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatLocal
import Definitions.hex_6d.hex_b3.Def_Lemmata_NatMulIsIntegral_ExistsNatMulIsIntegral
import Definitions.hex_27.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatVec
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WAU PI.WAU.B
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.UG Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {k : ℕ} {m : Fin k → Fin n → E}
namespace PI.WAU.B
theorem _root_.solution {w w' : Fin n → E ⊗[F] Af F} (hw : w ∈ Tset (F := F) m) (hw' : w' ∈ Tset (F := F) m) :
    w + w' ∈ Tset (F := F) m := by
  obtain ⟨a, ha, rfl⟩ := hw
  obtain ⟨a', ha', rfl⟩ := hw'
  refine ⟨a + a', fun j => add_mem (ha j) (ha' j), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, map_add, add_smul]
end PI.WAU.B
