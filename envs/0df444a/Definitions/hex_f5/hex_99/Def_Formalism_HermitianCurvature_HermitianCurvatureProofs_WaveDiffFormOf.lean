-- Prove2me | Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:36.193486+00:00
-- url     : https://prove2.me/theorems/f5994536-1141-5983-a4c5-e16ca9e47d3c
-- title:
--   Wave Diff Form Of
-- statement:
--   Definitions and structural lemmas for Wave Diff Form Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveDiffFormOf.lean

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def OnOldBound : Prop :=
  ∀ (k ρ : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k ρ Wp Wq) (w : List C.Letter) (m : ℕ),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℂ, ‖σ‖ ≤ 2 → ∀ (ys : List ℝ) (A : ℝ)
      (x : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) (c : ℝ),
      (∀ e, B.CCle (A + 3 * ((m + 1 : ℕ) : ℝ)) m (x e) c) →
      ∀ e, B.CCle A m (KB.onOld (PBO.mDiff Bs σ w) ys x e) (K * ‖σ‖ ^ 3 * c)
end Formalism.FourierDecayAlt.P.StandardPairingDecay


