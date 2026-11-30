-- Prove2me | Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:40:00.675889+00:00
-- url     : https://prove2.me/theorems/b0f88b66-e73a-5b33-81f6-7c64b320879a
-- title:
--   Heisenberg Unitary Holds
-- statement:
--   Definitions and structural lemmas for Heisenberg Unitary Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end
end Formalism.L2.PairingIndexBounds.Mv


