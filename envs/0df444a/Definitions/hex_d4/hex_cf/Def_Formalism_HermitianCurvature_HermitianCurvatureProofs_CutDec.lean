-- Prove2me | Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:16.839055+00:00
-- url     : https://prove2.me/theorems/d4cf9306-78e3-54af-a520-e57c746a9095
-- title:
--   Cut Dec
-- statement:
--   Definitions and structural lemmas for Cut Dec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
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
open scoped ComplexConjugate ENNReal
noncomputable section
def cutN (k r n : ℕ) (g : B.Mat k r) : ℂ :=
  ((Real.smoothTransition ((4 - ∑ i, ∑ j, Complex.normSq ((((n : ℝ) + 1)⁻¹ • g) i j)) / 3) : ℝ) : ℂ)
def apx {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (G : B.Mat k r → (Wq →L[ℂ] Wp)) (n : ℕ) : B.Mat k r → (Wq →L[ℂ] Wp) :=
  fun g => cutN k r n g • G g
section fpmCk
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end fpmCk
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def LimTopN (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) : Prop :=
  ∀ γ : C.LPt, D.IsLocPt γ (P.r + 1) →
    Tendsto (fun n : ℕ => TBB.Ew p nn (apx G n) (P.r + 1) [] γ) atTop (𝓝 (TBB.Ew p nn G (P.r + 1) [] γ))
def LimZeroN (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (N : ℕ) : Prop :=
  ∀ w, TBB.AdmW P p.l0 Y w → w.length ≤ N →
    Tendsto (fun n : ℕ => TBB.Ew p nn (apx G n) 0 w []) atTop (𝓝 (TBB.Ew p nn G 0 w []))
end place
end
end Formalism.FourierDecayAlt.P.CutBP


