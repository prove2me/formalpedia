-- Prove2me | solution 1 for Formalism.SLP.Final.omegaPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:05:27.522206+00:00
-- url     : https://prove2.me/submissions/fac78d10-82ba-48c5-8684-72256d7e42e9

import Definitions.hex_ee.hex_cd.Def_Formalism_HyperbolicPlaceProducts_Statement
import Definitions.hex_61.hex_3a.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_CardEqCardRangeNsmulMulCardKer
import Definitions.hex_fb.hex_9e.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_SesquilinearDeterminantHolds
import Mathlib
import Definitions.hex_02.hex_ca.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_SubgroupCount
import Definitions.hex_ca.hex_e9.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_OmegaPow
import Definitions.hex_3c.hex_b2.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_CountO
import Definitions.hex_ec.hex_62.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_DedekindLFunctions
import Definitions.hex_3d.hex_5d.Def_Formalism_HyperbolicPlaceProducts_SecondLevelArithmeticNorm
import Theorems.hex_2a.hex_a5.Thm_Formalism_SLP_P_pow_primeFactors_length_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.SLP Formalism.SLP.Final
namespace Formalism.SLP.Final
theorem _root_.solution : Formalism.SLP.OmegaPow := Formalism.SLP.P.pow_primeFactors_length_le
end Formalism.SLP.Final
