-- Prove2me | Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
-- name    : Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:02:44.084677+00:00
-- url     : https://prove2.me/theorems/4ad6aa04-8667-4994-9fdf-af8e7d523df9
-- title:
--   Coeff First Pairing Linear
-- statement:
--   Definitions and structural lemmas for Coeff First Pairing Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffFirstPairingLinear.lean

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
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
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace PhPowP
open PartialDerivEval
section Gen
variable {C : Type} [Field C] {V : VF C}
def divL {σ : Type} (l : ℕ) (α : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun n => n / l) (Nat.zero_div l) α
end Gen
section Slice
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
end Slice
section FBs
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
end FBs
end PhPowP
end Formalism.L2.FormalSeriesBounds


