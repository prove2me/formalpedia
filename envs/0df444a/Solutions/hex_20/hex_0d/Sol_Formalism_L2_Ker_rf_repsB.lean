-- Prove2me | solution 1 for Formalism.L2.Ker.rf_repsB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:32:57.293048+00:00
-- url     : https://prove2.me/submissions/abc54fae-77a7-4f4d-8305-f7385dcf508c

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_0c.hex_f3.Thm_Formalism_L2_Ker_rf_filter_reps
import Theorems.hex_7f.hex_b7.Thm_Formalism_L2_Ker_rf_crit
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic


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
namespace Formalism.L2.Ker
theorem _root_.solution (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (A B B₁ Λ : AddSubgroup V) (hB : IsSemiChar H B α) (hΛ : IsSemiChar H Λ α)
    (hB₁ : IsSelfDual H B₁) (h1 : A ⊓ B₁ ≤ Λ) (h2 : B₁ ≤ (A ⊓ B₁) ⊔ (B ⊓ B₁)) (SB : Finset V) (hSB : IsReps Λ B SB) :
    IsReps Λ B₁ (open Classical in SB.filter (· ∈ B₁)) := by
  classical
  have hF3 : Λ ⊓ B ≤ B₁ := fun m hm =>
    rf_crit H hH α A B B₁ hB hB₁ h2 hm.2 fun t ht => (semicharacterBasic V H hH Λ α hΛ).2.2 (h1 ht) m hm.1
  have hF := rf_filter_reps hSB hF3
  refine ⟨fun x hx => (hF.1 x hx).2, hF.2.1, fun y hy => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 (h2 hy)
  obtain ⟨x, hx, hd⟩ := hF.2.2 b hb
  refine ⟨x, hx, ?_⟩
  have : a + b - x = a + (b - x) := by abel
  rw [this]; exact Λ.add_mem (h1 ha) hd
end Formalism.L2.Ker
