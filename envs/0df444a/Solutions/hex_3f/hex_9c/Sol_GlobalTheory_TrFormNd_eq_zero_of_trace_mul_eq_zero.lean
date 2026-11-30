-- Prove2me | solution 1 for GlobalTheory.TrFormNd.eq_zero_of_trace_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:31.177767+00:00
-- url     : https://prove2.me/submissions/18234920-e518-4961-8fcc-b5d1524b08f6

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfContinuousTrace
import Definitions.hex_a6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_SemisimpleOfTraceFormNondegenerate
import Definitions.hex_2a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilpotentAscent
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulEqZeroSemisimpleRep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_19.hex_7a.Thm_GlobalTheory_SSCont_mem_imAlg_iff
import Theorems.hex_19.hex_57.Thm_PI_SSAscent_UnitaryGroupMassFormula_downStep_of
import Theorems.hex_cf.hex_6b.Thm_PI_SSAscent_UnitaryGroupMassFormula_trace_nilpotent_ascent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.TrFormNd
namespace GlobalTheory.TrFormNd
theorem _root_.solution : ∀ (k Γ : Type) [Field k] [CharZero k] [Group Γ] (a : ℕ) (r : Γ →* GL (Fin a) k), IsSSRep r → ∀ M ∈ Submodule.span k (Set.range fun g => ((r g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k)), (∀ g, (M * ((r g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k)).trace = 0) → M = 0 := by
  intro k Γ _ _ _ a r hr M hM hg
  have hnd : PI.SSAscent.UnitaryGroupMassFormula.TrNondeg (PI.SSAscent.UnitaryGroupMassFormula.imAlg r) :=
    PI.SSAscent.UnitaryGroupMassFormula.downStep_of PI.SSAscent.UnitaryGroupMassFormula.trace_nilpotent_ascent k Γ a r hr
  refine hnd M ((GlobalTheory.SSCont.mem_imAlg_iff r M).2 hM) fun y hy => ?_
  have hy' := (GlobalTheory.SSCont.mem_imAlg_iff r y).1 hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact hg g
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, Matrix.trace_add, hy, hz, add_zero]
  | smul c y _ hy => rw [Matrix.mul_smul, Matrix.trace_smul, hy, smul_zero]
end GlobalTheory.TrFormNd
