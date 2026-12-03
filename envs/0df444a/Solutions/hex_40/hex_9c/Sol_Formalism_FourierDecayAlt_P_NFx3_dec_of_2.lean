-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.dec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:25.045192+00:00
-- url     : https://prove2.me/submissions/9d34c671-b63f-4ec5-b2fb-0fa218fcf3c7

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (hT22 : RadialDecompositionSpectral) (hpl : IsPlace P z z' π π') (Φ : RadSp P.k P.r z z' π π')
    {c : Fin P.r → ℂ} (hc : c ∈ OmX P.r) :
    ∃ dec : M.Ty P → Mx P.k P.r → (Wq →L[ℂ] Wp),
      (∀ σ, SmoothLev P.k P.r (Fin.last P.r) (Qx5.Dp P.k P.r z z') (dec σ)) ∧
      (∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = ∑ σ, (1 : ℂ) • dec σ g) ∧
      ∀ (σ : M.Ty P) (Y : ℂ), ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * M.xC P σ Y) • dec σ g := by
  obtain ⟨dec, hmem, hsum, hev⟩ := hT22 Wp Wq P z z' π π' (Qx5.Dp P.k P.r z z') hpl (Qx5.Dp_dom _ _ _ _)
    (fun g hg => hg.ne') _ (Qx5.slice_FF hpl.2.1 hpl.2.2.1 Φ.2 hc)
  exact ⟨dec, fun σ => (hmem σ).1, fun g hg => by simp [hsum g hg], hev⟩
end Formalism.FourierDecayAlt.P.NFx3
