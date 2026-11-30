-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.box_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:22.15281+00:00
-- url     : https://prove2.me/submissions/9fbc4a6e-36aa-41d8-b132-8cc94aae90fa

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ : ℕ → ℤ} {ρ σ : M.Ty P} (h : Off δ ρ σ) {l : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hδ : δ l = -1) :
    ∃ τ, M.Up P l τ ρ := by
  rw [Finset.mem_Icc] at hl
  have hρ : 1 ≤ ((ρ ⟨l - 1, by omega⟩ : Fin _) : ℕ) := by
    have := h ⟨l - 1, by omega⟩; simp only [show l - 1 + 1 = l by omega, hδ] at this; omega
  refine ⟨fun i => if hi : (i : ℕ) + 1 = l then ⟨(ρ i : ℕ) - 1, by have := (ρ i).isLt; omega⟩ else ρ i, ?_⟩
  intro i
  by_cases hi : (i : ℕ) + 1 = l
  · simp only [dif_pos hi, if_pos hi]
    have e := h i
    have e2 : δ ((i : ℕ) + 1) = -1 := by rw [hi]; exact hδ
    omega
  · simp [dif_neg hi, if_neg hi]
end Formalism.FourierDecayAlt.P.NFx4.SX
