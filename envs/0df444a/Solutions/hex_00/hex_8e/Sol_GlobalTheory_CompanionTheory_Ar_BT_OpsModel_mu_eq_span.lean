-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mu_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:40.158993+00:00
-- url     : https://prove2.me/submissions/07d6b5a0-1515-4638-9225-a3f9c2cf0cfb

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution : Subalgebra.toSubmodule (muOrder R T) =
    Submodule.span R (Set.range fun χ : T →* Rˣ => fun t => ((χ t : Rˣ) : R)) := by
  unfold muOrder
  rw [Algebra.adjoin_eq_span]
  congr 1
  apply Set.Subset.antisymm
  · intro f hf
    induction hf using Submonoid.closure_induction with
    | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact ⟨χ, rfl⟩
    | one => exact ⟨1, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨χ, rfl⟩ := hx
      obtain ⟨ψ, rfl⟩ := hy
      exact ⟨χ * ψ, by funext t; simp⟩
  · rintro _ ⟨χ, rfl⟩
    exact Submonoid.subset_closure ⟨χ, rfl⟩
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
