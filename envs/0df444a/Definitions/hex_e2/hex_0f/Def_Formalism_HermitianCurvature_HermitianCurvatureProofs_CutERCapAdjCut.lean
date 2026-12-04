-- Prove2me | Definitions.hex_e2.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:03:39.974375+00:00
-- url     : https://prove2.me/theorems/e20ffe4c-a68e-51f3-9544-d7c318ad0f85
-- title:
--   Cut ERCap Adj Cut
-- statement:
--   Definitions and structural lemmas for Cut ERCap Adj Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjCut.lean

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def CapAdjInt : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y : ℂ) (μ : Measure (Mt k r)),
    B.IsHaarOn (B.GV k r) μ → ∀ φ ψ : B.Mat k r → (Wq →L[ℂ] Wp),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    (∫ x : Mt k r, B.hsInner (φ (Matrix.of x)) (B.opAdj (capTh k r Wp Wq s Y) ψ (Matrix.of x)) ∂μ) =
      ∫ x : Mt k r, B.hsInner (φ (Matrix.of x)) (conj s • Q.CV k r (conj Y) ψ (Matrix.of x)) ∂μ
def CapAdjFromInt : Prop := CapAdjInt → CapAdj
end Formalism.FourierDecayAlt.P.CutMP.ER


