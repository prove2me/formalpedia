-- Prove2me | Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:32:22.782511+00:00
-- url     : https://prove2.me/theorems/9b2b0fa5-5098-49e7-9980-bb29c6c5688d
-- title:
--   Bridge Lem V
-- statement:
--   Definitions and structural lemmas for Bridge Lem V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemV.lean

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def boundTwo (E : Type) [Field E] [NumberField E] : ℝ :=
  2 ^ fDeg E * (2 * vInv E) ^ fDeg E * (1 + (fDeg E : ℝ) * Real.log (2 * vInv E)) ^ (2 * fDeg E) *
    ((vInv E / Real.pi) ^ 2) ^ fDeg E * Real.exp (2 * Real.pi ^ 2 * fDeg E / 3)
def MassTwoBound : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E], IsCMUnram E →
    mass (Formalism.MainNotions.StandardLattice.stdForm E 2) (Formalism.MainNotions.StandardLattice.stdLat E 2) ≤ boundTwo E
end Formalism.MainNotions.BridgeLemV
end


