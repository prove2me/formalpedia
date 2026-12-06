-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.torus_action_x0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:13.760802+00:00
-- url     : https://prove2.me/submissions/16b1b91e-e977-4817-99cb-49139c561c5e

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_0b.hex_13.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart1_EE
import Theorems.hex_59.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart2_EE
import Theorems.hex_62.hex_10.Thm_Formalism_FourierDecayAlt_P_CutHL_rdV_torus
import Theorems.hex_c2.hex_68.Thm_Formalism_FourierDecayAlt_P_CutHL_torus_id
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}
theorem solution : TorusDirectionAtBasePoint := by
  intro E _ _ k r j hj Dm Ψ Z τ γ hD hS hZ hτ hγ hx
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_EE hj, hpart2_EE hj, rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx,
    rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx]
  unfold PBP.dz
  exact torus_id _ τ
