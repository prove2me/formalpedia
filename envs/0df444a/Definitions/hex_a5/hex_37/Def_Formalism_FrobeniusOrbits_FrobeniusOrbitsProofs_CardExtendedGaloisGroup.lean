-- Prove2me | Definitions.hex_a5.hex_37.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardExtendedGaloisGroup
-- name    : Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardExtendedGaloisGroup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-24T13:53:47.280401+00:00
-- url     : https://prove2.me/theorems/a537f5d5-7c4a-4bca-be27-8fb6b21438d9
-- title:
--   Card Extended Galois Group
-- statement:
--   Definitions and structural lemmas for Card Extended Galois Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/CardExtendedGaloisGroup.lean

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_34.hex_b0.Def_Formalism_FrobeniusOrbits_DiscrMaximalRealCyclotomic
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a3.hex_6d.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_FrobMulInertia
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
noncomputable section
namespace Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
namespace Misc2
end Misc2
open Misc2
namespace Misc2
def conjHom {G : Type*} [Group G] (χ : G →* ℂˣ) : G →* ℂ :=
  (starRingEnd ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
def twHom (e : ℕ) (χ : GG e →* ℂˣ) : GG e →* ℂ :=
  (Units.coeHom ℂ).comp (chC e) * conjHom χ
end Misc2
end Formalism.FrobeniusOrbits


