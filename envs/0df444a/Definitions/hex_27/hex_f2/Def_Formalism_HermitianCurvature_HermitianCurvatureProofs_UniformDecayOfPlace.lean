-- Prove2me | Definitions.hex_27.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfPlace
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:57.398492+00:00
-- url     : https://prove2.me/theorems/27f261e6-16c8-535c-903f-3ebc53142a9f
-- title:
--   Uniform Decay Of Place
-- statement:
--   Definitions and structural lemmas for Uniform Decay Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfPlace.lean

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate
noncomputable section
def DecayUnifOfPlace : Prop :=
  P5.ThmPActualCpt → KB.RadHead → KB.HeadTop → Formalism.FourierDecayAlt.P.PBO.DecayUnif → Formalism.FourierDecayAlt.P.PBASM.DecayUnif
end
end Formalism.FourierDecayAlt.P.StandardPairingDecay


