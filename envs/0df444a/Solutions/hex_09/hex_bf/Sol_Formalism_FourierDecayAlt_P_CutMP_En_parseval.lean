-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.En.parseval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:17:53.744151+00:00
-- url     : https://prove2.me/submissions/e3b86255-f94e-4fdd-838a-b155387cf6b0

import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Theorems.hex_76.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutMP_En_hsVec_sum_smul
import Theorems.hex_71.hex_00.Thm_Formalism_FourierDecayAlt_P_A5x8_inner_sum
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open scoped ContDiff ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.En
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι : Type} [Fintype ι] (e : ι → (W →L[ℂ] V))
    (X Y : W →L[ℂ] V) (hX : X = ∑ ρ, inner ℂ (B.hsVec (e ρ)) (B.hsVec X) • e ρ) :
    inner ℂ (B.hsVec Y) (B.hsVec X) =
      ∑ ρ, inner ℂ (B.hsVec (e ρ)) (B.hsVec X) * conj (inner ℂ (B.hsVec (e ρ)) (B.hsVec Y)) := by
  conv_lhs => rw [hX]
  rw [hsVec_sum_smul, inner_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [inner_smul_right, inner_conj_symm]
end Formalism.FourierDecayAlt.P.CutMP.En
