-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.adm11OfBeProp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:24.302421+00:00
-- url     : https://prove2.me/submissions/b16e6851-6622-4a21-9008-10be536f6c34

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_4b.hex_9c.Thm_Formalism_L2_KerInert_Jet_adm11OfIntegralJets
import Theorems.hex_2f.hex_01.Thm_Formalism_L2_KerInert_Jet_beJet_of_prop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution : Adm11OfBeProp := by
  unfold Adm11OfBeProp
  intro D p _ X Y h
  exact adm11OfIntegralJets D p X Y (beJet_of_prop p Y.be h)
end Formalism.L2.KerInert.Jet
