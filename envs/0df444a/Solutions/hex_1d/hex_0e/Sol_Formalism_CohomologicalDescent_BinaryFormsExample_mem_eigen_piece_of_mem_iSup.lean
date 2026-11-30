-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.mem_eigen_piece_of_mem_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:52.103641+00:00
-- url     : https://prove2.me/submissions/dff14375-46fc-4a4d-a5c8-51a098807e6b

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] (f : Module.End K V) (μ : ℕ → K) (hμ : Function.Injective μ) (N : ℕ → Submodule O V)
    (hN : ∀ n', ∀ x ∈ N n', x ∈ f.eigenspace (μ n')) (n : ℕ) (x : V) (hx : x ∈ ⨆ n', N n')
    (hxe : x ∈ f.eigenspace (μ n)) : x ∈ N n := by
  have key : ∃ a ∈ N n, x - a ∈ ⨆ j ≠ μ n, f.eigenspace j := by
    refine Submodule.iSup_induction N (motive := fun x => ∃ a ∈ N n, x - a ∈ ⨆ j ≠ μ n, f.eigenspace j) hx ?_ ?_ ?_
    · intro n' x hx'
      by_cases h : n' = n
      · subst h; exact ⟨x, hx', by rw [sub_self]; exact Submodule.zero_mem _⟩
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [sub_zero]
        exact Submodule.mem_iSup_of_mem (μ n') (Submodule.mem_iSup_of_mem (fun he => h (hμ he)) (hN n' x hx'))
    · exact ⟨0, Submodule.zero_mem _, by rw [sub_zero]; exact Submodule.zero_mem _⟩
    · rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
      exact ⟨a + b, Submodule.add_mem _ ha hb, by rw [add_sub_add_comm]; exact Submodule.add_mem _ hxa hyb⟩
  obtain ⟨a, ha, hxa⟩ := key
  have h0 : x - a = 0 :=
    (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep f (μ n))) _ (Submodule.sub_mem _ hxe (hN n a ha)) hxa
  rw [sub_eq_zero.1 h0]; exact ha
end Formalism.CohomologicalDescent.BinaryFormsExample
