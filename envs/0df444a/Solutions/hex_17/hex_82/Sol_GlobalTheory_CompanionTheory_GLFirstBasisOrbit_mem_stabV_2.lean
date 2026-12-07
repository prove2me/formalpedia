-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GLFirstBasisOrbit.mem_stabV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:43.568772+00:00
-- url     : https://prove2.me/submissions/aa1518c8-612e-409e-b255-4a405824fd3c

import Definitions.hex_71.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_GapAbsOf
import Definitions.hex_6f.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRiemannRochSpaceIffRegularAtEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Classical PositivityTheory.Rg.Rs
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLFirstBasisOrbit
variable {k : Type} [Field k] {n : ℕ}
variable {V Γ : Type} [AddCommGroup V] [Module ℂ V] [Group Γ]
theorem solution (red : Γ →* GL (Fin (n + 1)) k) (ρ : Γ →* Module.End ℂ V) (y : V) :
    y ∈ stabV red ρ ↔
      ∀ γ, gmap (red γ) (Submodule.span k {e0 k n}) = Submodule.span k {e0 k n} → ρ γ y = y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
