-- Prove2me | Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:19:56.677928+00:00
-- url     : https://prove2.me/theorems/69e54ab7-f37f-45ea-994e-c2017762ffd2
-- title:
--   Operators Preserve Lattices
-- statement:
--   Definitions and structural lemmas for Operators Preserve Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/OperatorsPreserveLattices.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
def Wc {r n : ℕ} (c : Fin r) : Fin r × Fin n → ℤ := fun v => ((lgraded_wa (n := n) c v : ℕ) : ℤ)
variable {p : ℕ}
end Formalism.L2.G.Model


