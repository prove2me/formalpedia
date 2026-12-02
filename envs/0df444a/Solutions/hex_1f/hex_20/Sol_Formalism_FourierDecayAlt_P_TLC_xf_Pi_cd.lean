-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.xf_Pi_cd
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:09:56.681732+00:00
-- url     : https://prove2.me/submissions/d6ca74fa-70a2-4639-b62a-ccf2e35cac42

import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.TL
open Formalism.FourierDecayAlt.P.TLC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem _root_.solution (π' : Mx k r → (Wq →L[ℂ] Wq)) (B0 : Fin k → Fin (2 * r + k + 1) → ℂ) (w : ℂ) :
    ContDiff ℝ ∞ (xfPi (Wp := Wp) π' B0 w)  := by
  have key : ∀ ν : Fin k → ℂ, capV π' B0 w ν =
      ∑ i : Fin k, ∑ j : Fin k, (((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * star (ν i) * ν j)) •
        LinearMap.toContinuousLinearMap
          (qminor (Qr.EB π' B0) (skip1 i) (skip1 j) w : Module.End ℂ Wq) := by
    intro ν
    simp only [capV, Q.chatA, map_sum, map_smul, Pi.star_apply]
  have hc : ∀ i j : Fin k, ContDiff ℝ ∞ (fun ν : Fin k → ℂ =>
      (((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * star (ν i) * ν j))) := by
    intro i j
    have hi : ContDiff ℝ ∞ (fun ν : Fin k → ℂ => ν i) := contDiff_apply ℝ ℂ i
    have hj : ContDiff ℝ ∞ (fun ν : Fin k → ℂ => ν j) := contDiff_apply ℝ ℂ j
    have hi' : ContDiff ℝ ∞ (fun ν : Fin k → ℂ => star (ν i)) := by
      first
        | exact Complex.conjCLE.contDiff.comp hi
        | exact Complex.conjLIE.contDiff.comp hi
        | (convert Complex.conjCLE.contDiff.comp hi using 1)
    exact (contDiff_const.mul hi').mul hj
  have hs : ContDiff ℝ ∞ (fun ν : Fin k → ℂ => capV π' B0 w ν) := by
    simp only [key]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hc i j).smul contDiff_const
  exact (((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip).restrictScalars ℝ).contDiff.comp hs

