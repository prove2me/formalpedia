-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.rd_op_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:04.865802+00:00
-- url     : https://prove2.me/submissions/2830e6a1-a6f4-4d2d-b92c-f57c4e37d70e

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_37.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBP_rd_apply_ne
import Theorems.hex_e9.hex_06.Thm_Formalism_FourierDecayAlt_P_PBP_rd_apply_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {π : Mx k n → (Wp →L[ℂ] Wp)} {π' : Mx k n → (Wq →L[ℂ] Wq)}
variable (hn : 1 + ρ = n) {z z' : Fin (2 * n + k + 1) → ℂ} (y : (Fin ρ → ℂ) × Mx k ρ) (hc : y.1 ∈ OmX ρ)
  (hdom : ∀ τ : ℂ, τ ≠ 0 → (pt0 hn y.1 τ, D.castM hn (ιLev k 1 ρ y.2)) ∈ DomR k n z z')
variable (X : ActualOps k n z z' π π')
include hc
namespace Formalism.FourierDecayAlt.P.PBP
theorem _root_.solution (Φ : RadSp k n z z' π π') (i : Fin 6) (m : ℂ → ℂ)
    (hm : ∀ τ, τ ≠ 0 → opL (⟨0, by omega⟩ : Fin n) i
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) =
        m τ • (Φ : Fn k n (Wq →L[ℂ] Wp)) (pt0 hn y.1 τ) (D.castM hn (ιLev k 1 ρ y.2))) (τ : ℂ) :
    (rdL hn y hdom (X.op ⟨0, by omega⟩ i Φ)).1 τ = m τ • (rdL hn y hdom Φ).1 τ := by
  by_cases hτ : τ = 0
  · subst hτ; rw [rd_apply_zero, rd_apply_zero, smul_zero]
  rw [rd_apply_ne hn y hc hdom _ hτ, rd_apply_ne hn y hc hdom _ hτ, X.op_apply]
  change ((((‖τ‖ ^ (2 * n + k))⁻¹ : ℝ)) : ℂ) • opL (⟨0, by omega⟩ : Fin n) i
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) = _
  rw [hm τ hτ, smul_comm]
end Formalism.FourierDecayAlt.P.PBP
