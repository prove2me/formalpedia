-- Prove2me | Definitions.hex_1e.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:19:10.102964+00:00
-- url     : https://prove2.me/theorems/1e978041-b0ec-5514-b7ad-4531b9164f00
-- title:
--   Good Le Small Mat
-- statement:
--   Definitions and structural lemmas for Good Le Small Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodLeSmallMat.lean

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
open Classical in

def GoodLeSmallMat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n m : ℕ) (X Y : Fin n → Fin m → ℤ_[p]) (c : Fin m → ℚ_[p]) (D : ℤ),
    (∀ i j, ∑ a, (X i a : ℚ_[p]) * c a * (Y j a : ℚ_[p]) = if i = j then (p : ℚ_[p]) ^ D else 0) →
    n ≤ (Finset.univ.filter (fun a : Fin m => c a ≠ 0 ∧ (c a).valuation ≤ D)).card
end Formalism.MainNotions.G.SymmetricFormBlocks
end


