-- Prove2me | Definitions.hex_9a.hex_77.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_FiniteSaturated
-- name    : Formalism_LatticeSlopes_LatticeSlopesProofs_FiniteSaturated
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T16:58:20.450782+00:00
-- url     : https://prove2.me/theorems/9a77f890-fd3b-4a5d-97e5-4bc38845a644
-- title:
--   Finite Saturated
-- statement:
--   Definitions and structural lemmas for Finite Saturated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/FiniteSaturated.lean

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_1a.hex_f7.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolPos
import Definitions.hex_f4.hex_2d.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DegQuot
import Definitions.hex_52.hex_c5.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SaturationProperties
import Definitions.hex_ea.hex_9e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_MuMaxAttained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
namespace Formalism.F
universe u
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end
end Formalism.F


