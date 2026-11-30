-- Prove2me | Definitions.hex_e4.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T05:55:47.277904+00:00
-- url     : https://prove2.me/theorems/e4edd8f3-0951-5e2f-9016-14acc23912ae
-- title:
--   Cut JAFFStable Adj Cut
-- statement:
--   Definitions and structural lemmas for Cut JAFFStable Adj Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjCut.lean

import Definitions.hex_b7.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
def FundG : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (A A' : B.Mat k r → (Wq →L[ℂ] Wp)), ContinuousOn A (B.GV k r) → ContinuousOn A' (B.GV k r) →
    (∀ φ : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) φ → HasCompactSupport φ → B.SuppIn (B.GPos D) φ →
      ∫ x : Mt k r, B.hsInner (A (Matrix.of x)) (φ (Matrix.of x)) ∂D.μG =
        ∫ x : Mt k r, B.hsInner (A' (Matrix.of x)) (φ (Matrix.of x)) ∂D.μG) →
    ∀ g ∈ B.GPos D, A g = A' g
def AdjCont : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (Θ : B.DiffOp k r Wp Wq), B.SmoothCoef (B.GPos D) Θ →
    ∀ f : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) f → HasCompactSupport f → B.SuppIn (B.GPos D) f →
      ∀ p, D.inSS p → ContinuousOn (B.opAdj Θ (B.rho D p f)) (B.GV k r) ∧
        ContinuousOn (B.rho D p (B.opAdj Θ f)) (B.GV k r)
def AdjInt : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (Θ : B.DiffOp k r Wp Wq), B.SmoothCoef (B.GPos D) Θ → B.Commutes D (B.GPos D) Θ →
    ∀ f : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) f → HasCompactSupport f → B.SuppIn (B.GPos D) f →
      ∀ p, D.inSS p → ∀ φ : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) φ → HasCompactSupport φ →
        B.SuppIn (B.GPos D) φ →
        ∫ x : Mt k r, B.hsInner (B.opAdj Θ (B.rho D p f) (Matrix.of x)) (φ (Matrix.of x)) ∂D.μG =
          ∫ x : Mt k r, B.hsInner (B.rho D p (B.opAdj Θ f) (Matrix.of x)) (φ (Matrix.of x)) ∂D.μG
end
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS


