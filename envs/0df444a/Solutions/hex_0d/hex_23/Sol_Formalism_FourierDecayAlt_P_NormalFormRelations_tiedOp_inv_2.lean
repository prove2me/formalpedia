-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:27.842171+00:00
-- url     : https://prove2.me/submissions/f2176ff8-c7e9-4083-99db-b74014431555

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_40.hex_2d.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_actA_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {a b : Q.Pr V} {a' b' : MA.A P (MA.DQ P)} (h : IsIntertwinedEndomorphism τ a.1 a') (h1 : a * b = 1)
    (h2 : b' * a' = 1) : IsIntertwinedEndomorphism τ b.1 b' := fun Φ => by
  have e : a.1 (b.1 Φ) = Φ := by
    have : (a * b).1 Φ = Φ := by rw [h1]; rfl
    exact this
  rw [← jdh_actA_one P (τ (b.1 Φ)), ← h2, Gauge.actA_mul, ← h, e]
end Formalism.FourierDecayAlt.P.NormalFormRelations
