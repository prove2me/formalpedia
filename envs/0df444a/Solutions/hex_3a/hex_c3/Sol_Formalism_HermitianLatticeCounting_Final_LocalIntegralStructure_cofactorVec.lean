-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.cofactorVec
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:11:51.989262+00:00
-- url     : https://prove2.me/submissions/2f651cd7-90c0-4562-a44c-7578cff17610

import Definitions.hex_6c.hex_6e.Def_Formalism_FlagUnipotentLattices_DetIndexProductHyperbolicInequality
import Definitions.hex_21.hex_4d.Def_Formalism_FlagUnipotentLattices_DetIndexProductPlacesInequalitySq
import Definitions.hex_d0.hex_a1.Def_Formalism_FlagUnipotentLattices_UnitSumBound
import Definitions.hex_58.hex_84.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LocalIntegralStructure
import Definitions.hex_7a.hex_ec.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ComplexMultiplicationRoot
import Definitions.hex_0b.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ConstantProductFormula
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Theorems.hex_d7.hex_8b.Thm_Formalism_HermitianLatticeCounting_P_cofactor_vector_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
namespace Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
theorem _root_.solution : Formalism.HermitianLatticeCounting.LocalIntegralStructure.CofactorVec := Formalism.HermitianLatticeCounting.P.cofactor_vector_formula
end Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
