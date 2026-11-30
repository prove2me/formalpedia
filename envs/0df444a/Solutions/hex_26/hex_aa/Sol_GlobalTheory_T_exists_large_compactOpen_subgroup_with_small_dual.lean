-- Prove2me | solution 1 for GlobalTheory.T.exists_large_compactOpen_subgroup_with_small_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T00:05:13.850216+00:00
-- url     : https://prove2.me/submissions/c0308d5a-9eef-43fc-824a-d888e9cbb2b8

import Mathlib
import Definitions.hex_cf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargeCompactOpenSubgroupWithSmallDual
import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargeCompactOpenSubgroupWithSmallDualStatement
import Theorems.hex_44.hex_6c.Thm_GlobalTheory_JR_EtFacts_main
import Theorems.hex_ec.hex_26.Thm_GlobalTheory_JR_WeilQuad_LargeLattice_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.Kˣ) (μ : Measure A.L) (ω : A.K → ℂ), Hyp A ψ x μ ω → ∀ C : Set A.L, IsCompact C → ∀ V ∈ 𝓝 (0 : A.L), ∃ Λ : AddSubgroup A.L, IsOpen (Λ : Set A.L) ∧ IsCompact (Λ : Set A.L) ∧ C ⊆ Λ ∧ {y : A.L | ∀ w ∈ (Λ : Set A.L), A.kerL ψ x w y = 1} ⊆ Λ ∧ {y : A.L | ∀ w ∈ (Λ : Set A.L), A.kerL ψ x w y = 1} ⊆ V := by
  first | exact @GlobalTheory.JR.WeilQuad.LargeLattice.main | exact GlobalTheory.JR.WeilQuad.LargeLattice.main | (intros; apply GlobalTheory.JR.WeilQuad.LargeLattice.main <;> assumption)
end _root_.GlobalTheory.T
