-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.dual_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:41:33.950131+00:00
-- url     : https://prove2.me/submissions/2591474a-a1f1-447c-af15-3af5b29fba30

import Definitions.hex_11.hex_de.Def_Formalism_FlagUnipotentLattices_OmSumLong
import Definitions.hex_f3.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ColonCountWeighted
import Definitions.hex_3d.hex_5d.Def_Formalism_HyperbolicPlaceProducts_SecondLevelArithmeticNorm
import Definitions.hex_5e.hex_f2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeDataCounting
import Theorems.hex_6d.hex_00.Thm_P2M_Formalism_HermitianLatticeCounting_P_LatticeDataCounting_dualGen_proof__615129828708

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S6
open scoped BigOperators
open NumberField
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution : DualGen := LatticeDataCounting.dualGen_proof'
end Formalism.HermitianLatticeCounting.P
