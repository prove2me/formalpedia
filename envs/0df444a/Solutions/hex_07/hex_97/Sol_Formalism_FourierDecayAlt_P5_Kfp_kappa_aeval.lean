-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.kappa_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:37:33.933613+00:00
-- url     : https://prove2.me/submissions/d788beef-c71f-4322-a519-2a73062901bf

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution {P : M.Par} {𝒜 : Type} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] (d : NFData P 𝒜) (Y : ℂ)
    (p : Polynomial ℂ) (f : M.Ty P → ℂ) (hp : ∀ ρ, p.eval (M.xC P ρ Y) = f ρ) :
    d.κ f = Polynomial.aeval (d.x Y) p := by
  have hf : f = Polynomial.aeval (fun ρ => M.xC P ρ Y) p := by
    funext ρ
    rw [← hp ρ, ← Polynomial.coe_aeval_eq_eval]
    exact Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : M.Ty P => ℂ) ρ) (fun ρ => M.xC P ρ Y) p
  rw [hf, ← Polynomial.aeval_algHom_apply]
  rfl
end Formalism.FourierDecayAlt.P5.Kfp
