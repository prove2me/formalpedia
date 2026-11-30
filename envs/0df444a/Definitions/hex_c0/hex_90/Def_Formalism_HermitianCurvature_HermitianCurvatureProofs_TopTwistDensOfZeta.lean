-- Prove2me | Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:15:24.622935+00:00
-- url     : https://prove2.me/theorems/c0906948-a3e9-5d05-9987-3546ab8c433c
-- title:
--   Top Twist Dens Of Zeta
-- statement:
--   Definitions and structural lemmas for Top Twist Dens Of Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopTwistDensOfZeta.lean

import Definitions.hex_5b.hex_e8.Def_Formalism_HermitianCurvature_TopEntryWaveEquation
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
section Entries
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end Entries
end Formalism.FourierDecayAlt.P5


