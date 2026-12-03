-- Prove2me | Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:56:16.016524+00:00
-- url     : https://prove2.me/theorems/ac176356-9635-5594-b60c-338d81b18f2b
-- title:
--   In HHGam Unip Ku Core
-- statement:
--   Definitions and structural lemmas for In HHGam Unip Ku Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
def Gm (m : ℕ) : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I) :=
  unitaryCongruence.Mo X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < m})
end Formalism.L2.SG.PoincareInHH.Cut.GU


