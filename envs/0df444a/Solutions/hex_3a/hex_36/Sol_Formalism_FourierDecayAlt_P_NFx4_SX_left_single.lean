-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.left_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:54:07.349816+00:00
-- url     : https://prove2.me/submissions/171b5340-19dd-4c16-8428-68b536c9ca91

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_ac.hex_65.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_unique
import Theorems.hex_11.hex_9f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_eq_sum_left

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
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ : ℕ → ℤ} {X : A} (hX : Supp d.κ δ X) {ρ τ : M.Ty P} (h : Off δ ρ τ) :
    X * Pj d.κ ρ = Pj d.κ τ * X * Pj d.κ ρ := by
  conv_lhs => rw [eq_sum_left d.κ (X * Pj d.κ ρ)]
  rw [Finset.sum_eq_single τ (fun σ _ hσ => by rw [← mul_assoc]; exact hX ρ σ (fun h' => hσ (off_unique h' h)))
    (fun h' => absurd (Finset.mem_univ _) h'), mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.SX
