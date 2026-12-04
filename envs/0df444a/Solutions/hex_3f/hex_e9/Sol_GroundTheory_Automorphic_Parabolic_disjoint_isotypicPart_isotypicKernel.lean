-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.disjoint_isotypicPart_isotypicKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:20:04.524221+00:00
-- url     : https://prove2.me/submissions/7f4ecd13-ee16-4c0f-8d6b-39f4fa0bfb78

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_a9.hex_ea.Thm_GroundTheory_Automorphic_Parabolic_exists_apply_ne_zero_of_mem_iSup
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_mem_isotypicKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) F) V} {ρ : Representation ℂ (GL (Fin n) F) U}
  {ω : GL (Fin n) F → ℂ}
variable [π.IsIrreducible] (hπ : IsSmooth π) (hsc : IsSupercuspidal π)
  (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
include hπ hsc hωπ hρ hωρ
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution :
    Disjoint (isotypicPart π ρ) (isotypicKernel π ρ) := by
  rw [Submodule.disjoint_def]
  intro y hy1 hy2
  by_contra hy0
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hy1
  obtain ⟨Fm, hFm⟩ := exists_apply_ne_zero_of_mem_iSup hπ hsc hωπ hρ hωρ s y hs hy0
  exact hFm (mem_isotypicKernel.1 hy2 Fm)
end GroundTheory.Automorphic.Parabolic
