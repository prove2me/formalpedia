-- Prove2me | Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:59:20.99558+00:00
-- url     : https://prove2.me/theorems/d5c745fe-8eb7-59dc-a887-413bdf3818cd
-- title:
--   Cut Jmu Deg
-- statement:
--   Definitions and structural lemmas for Cut Jmu Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def Present (F : JFam P.k P.r Wp Wq) (μ : Fin (2 * P.r + P.k + 1) → ℤ) : Prop :=
  Formalism.QuantumDeterminants.IsHCParam (lamOf F.sh μ) ∧ (F.A μ).l (F.A μ).w0 ≠ 0 ∧ (F.A μ).l' (F.A μ).w0 ≠ 0
def NormDeg (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ) (q0 : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ μ, LatticeNorms.N1 (μ - lam0) ≤ q0 → Present F μ →
    TBB.jN2 p (F.J p.T.base μ) = ENNReal.ofReal (c * (F.A μ).deg p.T.base.μG)
def DegPos (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ) (q0 : ℕ) : Prop :=
  ∀ μ, LatticeNorms.N1 (μ - lam0) ≤ q0 → Present F μ → 0 < (F.A μ).deg p.T.base.μG
def DegRatio (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ) (q0 : ℕ) : Prop :=
  ∀ μ (I : Finset (Fin (2 * P.r + P.k + 1))), I.card = P.r + 1 → LatticeNorms.N1 (μ - lam0) ≤ q0 →
    LatticeNorms.N1 (μ + LatticeNorms.eI I - lam0) ≤ q0 → Present F μ → Present F (μ + LatticeNorms.eI I) →
    (F.A (μ + LatticeNorms.eI I)).deg p.T.base.μG ≤
      (Real.exp 1 * ((2 * P.r + P.k + 1 : ℕ) : ℝ)) ^ (P.r + 1) * (F.A μ).deg p.T.base.μG
end
end Formalism.FourierDecayAlt.P.CutBP.Jmu


