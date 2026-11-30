-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.good_part_abstract_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:55.753063+00:00
-- url     : https://prove2.me/submissions/899de056-7eb8-4537-b34e-9ec465a3cf21

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : GoodPartAbstract := by
  intro K M I _ _ _ n c Mt χ hχ htop w
  set A : Module.End K M := w ^ n • (1 : Module.End K M) + ∑ a : Fin n, w ^ a.val • c a with hA
  have hAm : ∀ τ, ∀ m ∈ Mt τ, A m = (w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val) • m := by
    intro τ m hm
    simp only [hA, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply, add_smul,
      Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ τ a m hm, smul_smul, mul_comm]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⨆ τ, Mt τ := by rw [htop]; trivial
    refine Submodule.iSup_induction Mt (motive := fun x => A x ∈
      ⨆ τ ∈ {τ : I | w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val ≠ 0}, Mt τ) hx ?_ ?_ ?_
    · intro τ m hm
      rw [hAm τ m hm]
      by_cases hs : w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val = 0
      · rw [hs, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem τ (Submodule.mem_iSup_of_mem hs hm))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · refine iSup₂_le fun τ hτ m hm => ?_
    refine ⟨(w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val)⁻¹ • m, ?_⟩
    rw [map_smul, hAm τ m hm, smul_smul, inv_mul_cancel₀ hτ, one_smul]
end Formalism.CohomologicalDescent.BinaryFormsExample
