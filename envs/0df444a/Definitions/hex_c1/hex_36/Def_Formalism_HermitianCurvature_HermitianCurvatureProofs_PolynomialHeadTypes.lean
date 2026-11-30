-- Prove2me | Definitions.hex_c1.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialHeadTypes
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialHeadTypes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:51.423724+00:00
-- url     : https://prove2.me/theorems/c1363b6c-d78e-5e52-9626-4755da839b6f
-- title:
--   Polynomial Head Types
-- statement:
--   Definitions and structural lemmas for Polynomial Head Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolynomialHeadTypes.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBI
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
def HighestUnipotentIntegral : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (h : C.LPt) (ζ : ℂ) (hh : D.IsLocPt h P.r)
    (ν'r : Fin (2 * (P.r - P.r) + P.k + 1) → ℂ) (m₀r : B.Mat P.k (P.r - P.r)),
    KB.CptCoef p.T.base F → ζ ≠ 0 →
    D.castV (by omega) (liftVec P.k P.r (P.r - P.r) ν'r) = p.ν' →
    D.castM (by omega) (ιLev P.k P.r (P.r - P.r) m₀r) = p.m₀ →
    p.V F (h ++ [(1, ζ)]) =
      D.vecV (p.T.bs P.r) ν'r m₀r
        (D.castF (by simp [hh.2]) (D.sliceAt P.k P.r p.T.base.z p.T.base.z' F h)) [(1, ζ)]
end
end Formalism.FourierDecayAlt.P.PBI


