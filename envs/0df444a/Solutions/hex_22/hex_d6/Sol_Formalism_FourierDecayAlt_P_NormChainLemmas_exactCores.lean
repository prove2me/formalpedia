-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormChainLemmas.exactCores
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:08:29.716372+00:00
-- url     : https://prove2.me/submissions/1626e3f5-6971-4301-b871-6806d1afdfac

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Theorems.hex_85.hex_c0.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_component_total_sixty_four
import Theorems.hex_ae.hex_66.Thm_Formalism_HermitianLatticeCounting_Final_S4_omCount
import Theorems.hex_e0.hex_90.Thm_Formalism_HermitianLatticeCounting_Final_S4_step4
import Theorems.hex_74.hex_c9.Thm_Formalism_HermitianLatticeCounting_Final_S4_weightedCS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormChainLemmas
open Formalism.FourierDecayAlt.PN Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical
namespace Formalism.FourierDecayAlt.P.NormChainLemmas
theorem _root_.solution : Formalism.FourierDecayAlt.PN.ExactCores :=
  ⟨Formalism.HermitianLatticeCounting.Final.S4.step4, Formalism.HermitianLatticeCounting.Final.S4.omCount, Formalism.HermitianLatticeCounting.Final.S4.weightedCS,
   Formalism.HermitianLatticeCounting.Final.ExpansionTerms.component_total_sixty_four⟩
end Formalism.FourierDecayAlt.P.NormChainLemmas
