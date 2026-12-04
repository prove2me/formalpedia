-- Prove2me | Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:34:18.466326+00:00
-- url     : https://prove2.me/theorems/ae067032-cf05-5545-8ab7-80d75359fe0b
-- title:
--   Norm Chain Lemmas
-- statement:
--   Definitions and structural lemmas for Norm Chain Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormChainLemmas.lean

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormChainLemmas
open Formalism.FourierDecayAlt.PN Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical
end Formalism.FourierDecayAlt.P.NormChainLemmas
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


