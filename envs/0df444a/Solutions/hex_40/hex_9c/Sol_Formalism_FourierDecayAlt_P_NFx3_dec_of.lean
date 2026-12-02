-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.dec_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:44:17.32522+00:00
-- url     : https://prove2.me/submissions/b3383030-03f3-4607-9ec6-8c8dba63dd13

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_dom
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

theorem solution (hT22 : RadialDecompositionSpectral) (hpl : IsPlace P z z' π π') (Φ : RadSp P.k P.r z z' π π')
    {c : Fin P.r → ℂ} (hc : c ∈ OmX P.r) :
    ∃ dec : M.Ty P → Mx P.k P.r → (Wq →L[ℂ] Wp),
      (∀ σ, SmoothLev P.k P.r (Fin.last P.r) (Qx5.Dp P.k P.r z z') (dec σ)) ∧
      (∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = ∑ σ, (1 : ℂ) • dec σ g) ∧
      ∀ (σ : M.Ty P) (Y : ℂ), ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * M.xC P σ Y) • dec σ g := by
--EXTRA--
  obtain ⟨dec, h1, h2, h3⟩ := hT22 Wp Wq P z z' π π' _ hpl
    (Formalism.FourierDecayAlt.P.Qx8.Dp_dom P.k P.r z z') (fun g hg => ne_of_gt hg)
    _ (Formalism.FourierDecayAlt.P.Qx8.slice_FF hpl.2.1 hpl.2.2.1 Φ.2 hc)
  exact ⟨dec, fun σ => (h1 σ).1, fun g hg => by simpa using h2 g hg, h3⟩

