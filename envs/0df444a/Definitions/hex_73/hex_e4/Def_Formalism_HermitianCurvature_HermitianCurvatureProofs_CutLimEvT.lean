-- Prove2me | Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:43:59.139439+00:00
-- url     : https://prove2.me/theorems/73e49f91-397f-5d46-bb26-a3d5152c7733
-- title:
--   Cut Lim Ev T
-- statement:
--   Definitions and structural lemmas for Cut Lim Ev T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimEvT.lean

import Definitions.hex_f6.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimET
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def levelZeroRadialIntegral (p : KB.Pl P Wp Wq) (w : List C.Letter) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (q : (Fin P.r → ℂ) × ℂ) : ℂ :=
  (bcWeight P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') q : ℂ) *
    inner ℂ (B.hsVec (B.JF p.T.base H (bigCell P.k P.r q.1 (p.T.base.μsec q.2))))
      (B.hsVec (B.JF p.T.base (w.foldr (fun a G => M.sgn P p.l0 • Q.CV P.k P.r (a.2 : ℂ) G) H)
        (bigCell P.k P.r q.1 (p.T.base.μsec q.2))))
def PtwCut (p : KB.Pl P Wp Wq) (χ : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) : Prop :=
  ∀ᵐ q : (Fin P.r → ℂ) × ℂ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), levelZeroRadialIntegral p w (D.cutF p.T.base χ F ε) q = levelZeroRadialIntegral p w F q
def DomCut (p : KB.Pl P Wp Wq) (χ : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (levelZeroRadialIntegral p w (D.cutF p.T.base χ F ε)) volume) ∧
  ∃ h : (Fin P.r → ℂ) × ℂ → ℝ, Integrable h ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ q : (Fin P.r → ℂ) × ℂ, ‖levelZeroRadialIntegral p w (D.cutF p.T.base χ F ε) q‖ ≤ h q
end place
end
end Formalism.FourierDecayAlt.P.CutBP


