-- Prove2me | solution 1 for MassDataMassesW.NLev.close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:05:31.916021+00:00
-- url     : https://prove2.me/submissions/0fe701d3-c4b2-437c-bd6a-3be77d7c20c5

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Theorems.hex_82.hex_2e.Thm_MassDataMassesW_NLev_natCast_int
import Theorems.hex_fa.hex_27.Thm_MassDataMassesW_NLev_sm
import Theorems.hex_3d.hex_ae.Thm_MassDataMassesW_NLev_bezout
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution {P : Submodule (IntAf I.F I.E) (VA I)} {m : ℕ} (hmP : mL I m ≤ P) {v w r : VA I}
    (hv : v ∈ I.Lf) (hvr : v = w + r) {c k : ℕ} (hc : Nat.Coprime c m) (hk : Nat.Coprime k m)
    (hw : (k : I.E ⊗[I.F] Af I.F) • w ∈ P) (hr : (c : I.E ⊗[I.F] Af I.F) • r ∈ mL I m) : v ∈ P := by
  refine bezout I (hk.mul hc) hmP hv ?_
  rw [hvr, smul_add, Nat.cast_mul]
  refine add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact sm I (natCast_int I c) hw
  · rw [mul_smul]; exact hmP (sm I (natCast_int I k) hr)
end MassDataMassesW.NLev
