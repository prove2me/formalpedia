-- Prove2me | Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:10:41.512367+00:00
-- url     : https://prove2.me/theorems/d07a0c9f-7a9d-5beb-a18e-4b365b5b46fa
-- title:
--   Integral Bound Of Parts
-- statement:
--   Definitions and structural lemmas for Integral Bound Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralBoundOfParts.lean

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_49.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocTendsto
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
open Classical
def IntBOfParts : Prop := StandardPairingDecay.PStdC → DecayUnif → IntB
end
end Formalism.FourierDecayAlt.P.PBASM
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


