-- Prove2me | solution 1 for Formalism.L2.Ker.rf_filter_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:50:04.244868+00:00
-- url     : https://prove2.me/submissions/7202d18d-be34-40c0-8a6b-200892e0ae2e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {Λ₁ Λ₂ C : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) (hC : Λ₁ ⊓ Λ₂ ≤ C) :
    IsReps Λ₁ (Λ₂ ⊓ C) (S.filter (· ∈ C)) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx; exact ⟨hS.1 x h1, h2⟩
  · exact hS.2.1 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 h
  · obtain ⟨x, hx, hd⟩ := hS.2.2 y hy.1
    refine ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, hd⟩
    have h1 : y - x ∈ C := hC ⟨hd, Λ₂.sub_mem hy.1 (hS.1 x hx)⟩
    have : x = y - (y - x) := by abel
    rw [this]; exact C.sub_mem hy.2 h1
end Formalism.L2.Ker
