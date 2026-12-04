-- Prove2me | Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:59:00.705226+00:00
-- url     : https://prove2.me/theorems/d399a8af-3d4a-58d0-968f-f422c0ab5e7d
-- title:
--   Spectral Composition Zero
-- statement:
--   Definitions and structural lemmas for Spectral Composition Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Comp0
section loc
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']
end loc
section ops
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end ops
end Comp0
end Formalism.FourierDecayAlt.P.CutSE


