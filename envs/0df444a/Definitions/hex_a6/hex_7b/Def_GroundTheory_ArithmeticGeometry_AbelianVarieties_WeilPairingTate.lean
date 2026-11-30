-- Prove2me | Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:59:32.357867+00:00
-- url     : https://prove2.me/theorems/a67b166c-990b-5734-9f87-2b568f199f0f
-- title:
--   Weil Pairing Tate
-- statement:
--   Definitions and structural lemmas for Weil Pairing Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairingTate.lean

import Mathlib
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_b7.hex_9a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.Abelian
open WeierstrassCurve
universe u
section Tate
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] {W : WeierstrassCurve F}
  [W.IsElliptic]
end Tate
section Galois
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [DecidableEq L] [IsAlgClosed L]
  (W₀ : WeierstrassCurve K) [W₀.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
end Galois
end GroundTheory.Arith.Abelian


