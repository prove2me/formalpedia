-- Prove2me | Definitions.hex_90.hex_c6.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_LowerTriangularOverField
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_LowerTriangularOverField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T07:12:15.333803+00:00
-- url     : https://prove2.me/theorems/90c67cbf-52a7-4f77-99c8-c7f57d67ea5c
-- title:
--   Lower Triangular Over Field
-- statement:
--   Definitions and structural lemmas for Lower Triangular Over Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/TransposeWordsProofs/LowerTriangularOverField.lean

import Definitions.hex_6c.hex_60.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockPairingHighestWeight
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_51.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCassemLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
open scoped MonomialOrder
end Formalism.L2.G.Model.TS


