-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBASM.waveLocB_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:26.324867+00:00
-- url     : https://prove2.me/submissions/f9496e17-f410-4e8e-a6cf-46f979d64cd4

import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
import Definitions.hex_3e.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalPositiveCompactSupport
import Definitions.hex_8c.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfLeaves
import Theorems.hex_2c.hex_2d.Thm_Formalism_FourierDecayAlt_P_wave_local_positive_compact_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBASM
theorem _root_.solution (hPSC : P5.ThmPActualCpt → StandardPairingDecay.PStdC) : P5.ThmPActualCpt → WaveLocB := by
  intro hA Cb
  refine ⟨28 * Real.exp 1, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p f χ A₀ hB
  exact wave_local_positive_compact_support hA (hPSC hA) Cb _ E Wp Wq S p f χ A₀ le_rfl hB
end Formalism.FourierDecayAlt.P.PBASM
