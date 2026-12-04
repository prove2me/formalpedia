-- Prove2me | Definitions.hex_54.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSRadLocCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSRadLocCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:12:29.149484+00:00
-- url     : https://prove2.me/theorems/54609636-a6ad-558f-aa2d-b287446709f1
-- title:
--   Cut SEJSRad Loc Cut
-- statement:
--   Definitions and structural lemmas for Cut SEJSRad Loc Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSRadLocCut.lean

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
def FamCCUnif : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (T : D.LevTower P.k P.r Wp Wq) (j : ℕ) (G : ℂ → B.Mat P.k (P.r - (j + 1)) → (Wq →L[ℂ] Wp)),
    CutSH.GoodFam T j G → ∀ K : Set ℂ, IsCompact K → (∀ t ∈ K, t ≠ 0) → ∀ (A : ℝ) (m : ℕ),
      ∃ c : ℝ, ∀ t ∈ K, B.CCle A m (G t) c
end Formalism.FourierDecayAlt.P.CutSE


