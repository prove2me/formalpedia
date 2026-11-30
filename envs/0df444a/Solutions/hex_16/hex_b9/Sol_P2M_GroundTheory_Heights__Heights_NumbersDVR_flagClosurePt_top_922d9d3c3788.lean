-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:20:09.990877+00:00
-- url     : https://prove2.me/submissions/37c89c8a-fcaf-4df8-83c7-28d50edcf4f9

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*}
    [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ] [Algebra Ω Φ] (y : (Σ k, ι k) → Ω)
    (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E)
    (t : Fin N → Φ) : flagClosurePt y w e φ φ' t N = pairProjCoord y e φ φ' t := by
  have key : ∀ ψ : Module.Dual Ω E, ∑ j, flagCoord w e t N j * algebraMap Ω Φ (ψ (w j)) =
      ∑ i, t i * algebraMap Ω Φ (ψ (e i)) := by
    intro ψ
    have hψ : ∀ i, ψ (e i) = ∑ j, w.repr (e i) j * ψ (w j) := by
      intro i
      calc ψ (e i) = ψ (∑ j, w.repr (e i) j • w j) := by rw [w.sum_repr]
        _ = ∑ j, w.repr (e i) j * ψ (w j) := by simp only [map_sum, map_smul, smul_eq_mul]
    simp only [flagCoord, Fin.is_lt, if_true, hψ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  funext p
  rcases p with ⟨_ | _ | o, l⟩
  · exact key (φ' l)
  · exact key (φ l)
  · rfl
end GroundTheory.Heights₂.Heights.NumbersDVR
