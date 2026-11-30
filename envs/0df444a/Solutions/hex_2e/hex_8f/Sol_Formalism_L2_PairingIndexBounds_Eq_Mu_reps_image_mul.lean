-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.reps_image_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:13.063601+00:00
-- url     : https://prove2.me/submissions/42177f86-cf16-44e2-bb33-b0072c6bd230

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_85.hex_cc.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_mem_of_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution {M Λ : AddSubgroup V} {S : Finset V} (hS : IsReps M Λ S) (m m' r : V →+ V) (e : ℕ)
    (inv : ∀ x, m' (m x) = x + e • r x) (inv' : ∀ x, m (m' x) = x + e • r x)
    (hmΛ : ∀ x ∈ Λ, m x ∈ Λ) (hm'Λ : ∀ x ∈ Λ, m' x ∈ Λ) (hmM : ∀ x ∈ M, m x ∈ M) (hm'M : ∀ x ∈ M, m' x ∈ M)
    (her : ∀ x ∈ Λ, e • r x ∈ M) : IsReps M Λ (S.image m) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact hmΛ x (h1 x hx)
  · intro w hw w' hw' hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw'
    have hxx : x - x' ∈ M :=
      mem_of_mul m m' r e inv hm'M her (Λ.sub_mem (h1 x hx) (h1 x' hx')) (by rw [map_sub]; exact hd)
    rw [h2 x hx x' hx' hxx]
  · intro y hy
    obtain ⟨x, hx, hd⟩ := h3 (m' y) (hm'Λ y hy)
    refine ⟨m x, Finset.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
    have a1 := hmM _ hd
    rw [map_sub, inv'] at a1
    have e2 : y - m x = (y + e • r y - m x) - e • r y := by abel
    rw [e2]; exact M.sub_mem a1 (her y hy)
end Formalism.L2.PairingIndexBounds.Eq.Mu
