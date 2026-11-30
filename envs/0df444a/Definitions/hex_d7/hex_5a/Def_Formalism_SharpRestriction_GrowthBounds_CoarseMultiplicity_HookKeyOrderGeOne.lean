-- Prove2me | Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:06.356571+00:00
-- url     : https://prove2.me/theorems/d75a2593-f946-4f1e-b3d6-e4242d913ca7
-- title:
--   Hook Key Order Ge One
-- statement:
--   Definitions and structural lemmas for Hook Key Order Ge One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/HookKeyOrderGeOne.lean

import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
section Order
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
end Order
section Rg
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
  {k : ℕ} {ι : Type}
def hKey (O : Type) [CommRing O] [IsDomain O] {ι : Type} (k : ℕ) (l l' : ι) : MvPolynomial (ι × Fin k) (KK O) :=
  ∑ a : Fin k, X (l, a) * X (l', a)
end Rg
end Formalism.MainNotions.ColumnSystems.Pf


