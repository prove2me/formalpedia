-- Prove2me | solution 1 for GlobalTheory.T.approximatedTraceSystem_locally_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:22.365378+00:00
-- url     : https://prove2.me/submissions/51a2d9b7-b63d-4006-978c-ebe220556f67

import Mathlib
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproximatedTraceSystemLocallyCauchy
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproximatedTraceSystemLocallyCauchyStatement
import Theorems.hex_c5.hex_8f.Thm_GlobalTheory_polyApprox_trc_locally_cauchy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (a : ℕ) (J : Type) (x : J → Γ) (θ : J → PadicAlgCl l) (C : Set (Γ →* GL (Fin a) (PadicAlgCl l))), (∀ ρ ∈ C, Continuous ρ) → PolyApprox θ ((fun ρ j => trc ρ (x j)) '' C) → ∀ ε : ℝ, 0 < ε → ∀ g : Γ, ∃ V ∈ nhds g, ∀ i j, x i ∈ V → x j ∈ V → ‖θ i - θ j‖ ≤ ε := by
  first | exact @GlobalTheory.polyApprox_trc_locally_cauchy | exact GlobalTheory.polyApprox_trc_locally_cauchy | (intros; apply GlobalTheory.polyApprox_trc_locally_cauchy <;> assumption)
end _root_.GlobalTheory.T
