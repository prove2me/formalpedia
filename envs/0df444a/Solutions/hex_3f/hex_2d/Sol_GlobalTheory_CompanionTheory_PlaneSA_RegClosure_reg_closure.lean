-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.RegClosure.reg_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:27.791789+00:00
-- url     : https://prove2.me/submissions/6bc553bc-b10f-48c8-b5fd-207409ad4424

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Definitions.hex_d6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace
import Theorems.hex_70.hex_17.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_nhdsNE_neBot_Kp
import Theorems.hex_2e.hex_aa.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_two_ne_zero_Kp
import Theorems.hex_08.hex_a1.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_qmap_proj_psi_same
import Theorems.hex_5d.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_continuous_psi
import Theorems.hex_3b.hex_f8.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_psi_mem
import Theorems.hex_34.hex_a4.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_psi_proj
import Theorems.hex_97.hex_de.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_regular_dense
import Theorems.hex_d3.hex_ac.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_qmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegClosure
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.RegClosure
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), d ≠ 0 → β ≠ 0 → ∀ w : Pl F, ∀ a ∈ SuppAt d β {w},
  a ∈ closure {a' | a' ∈ SuppAt d β {w} ∧ (qmap (proj w) a').re ^ 2 ≠ 1} := by
  intro F _ _ d β hd hb w a ha
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpa := psi_proj ha
  rw [hpa] at hU
  have hU' : psi w ⁻¹' U ∈ 𝓝 (qmap (proj w) a) := (continuous_psi w).continuousAt hU
  have hn : qn (qmap (proj w) a) = 1 := by rw [qn_qmap, ha.1, map_one]
  obtain ⟨b, hbU, hb1, hb2⟩ := RegDense.regular_dense d β (two_ne_zero_Kp w) hd hb
    (nhdsNE_neBot_Kp w) _ hn _ hU'
  exact ⟨psi w b, hbU, psi_mem hb1, by rw [qmap_proj_psi_same]; exact hb2⟩
end GlobalTheory.CompanionTheory.PlaneSA.RegClosure
