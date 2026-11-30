-- Prove2me | solution 1 for MassDataIdxSteps.imA_lift_mL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:32:11.138545+00:00
-- url     : https://prove2.me/submissions/df712d0c-1811-4bff-a1ad-b2c746ff932a

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Theorems.hex_7a.hex_e4.Thm_MassDataIdxSteps_component_scalarAt_of_ne
import Theorems.hex_d8.hex_7f.Thm_MassDataIdxSteps_component_scalarAt_same
import Theorems.hex_03.hex_a1.Thm_MassDataIdxSteps_imA_lift_lat
import Theorems.hex_9b.hex_cb.Thm_MassDataIdxSteps_imA_smul_alg
import Theorems.hex_3d.hex_f4.Thm_MassDataIdxSteps_scalarAt_mem_integralAdeles
import Theorems.hex_cc.hex_1c.Thm_P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd
import Theorems.hex_80.hex_ce.Thm_P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) (m : ℕ) {u : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E}
    (hu : u ∈ Ideal.span {((m : ℕ) : p.1.adicCompletionIntegers X.B.I.F)} •
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))) :
    ∃ A ∈ mL X.B.I m, PI.FinKW.vecV X.B.I p.1 A = u ∧ ∀ v, v ≠ p.1 → PI.FinKW.vecV X.B.I v A = 0 := by
  refine Submodule.smul_induction_on hu ?_ ?_
  · intro r hr n hn
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨A, hA, h1, h2⟩ := imA_lift_lat X p hn
    have hA' : scP X p a • A ∈ X.B.I.Lf :=
      Submodule.smul_mem _ (⟨_, scalarAt_mem_integralAdeles X p a⟩ : Formalism.MainNotions.S.IntAf X.B.I.F X.B.I.E) hA
    refine ⟨(m : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) • (scP X p a • A),
      Submodule.subset_span ⟨_, hA', rfl⟩, ?_, ?_⟩
    · rw [imA_vecV_smul', imA_vecV_smul', component_scalarAt_same, h1, smul_smul, imA_smul_alg, map_natCast]
      congr 1
      push_cast
      rw [mul_comm]
    · intro v hv
      rw [imA_vecV_smul', imA_vecV_smul', component_scalarAt_of_ne X p v hv, zero_smul, smul_zero]
  · rintro x y ⟨A, hA, h1, h2⟩ ⟨B, hB, h3, h4⟩
    exact ⟨A + B, add_mem hA hB, by rw [imA_vecV_add', h1, h3],
      fun v hv => by rw [imA_vecV_add', h2 v hv, h4 v hv, add_zero]⟩
end MassDataIdxSteps
