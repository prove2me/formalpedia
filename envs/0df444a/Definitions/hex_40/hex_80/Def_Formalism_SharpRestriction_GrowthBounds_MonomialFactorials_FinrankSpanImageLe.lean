-- Prove2me | Definitions.hex_40.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankSpanImageLe
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankSpanImageLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:27:18.694943+00:00
-- url     : https://prove2.me/theorems/4080a30f-d724-5077-b891-146f6b0457ec
-- title:
--   Finrank Span Image Le
-- statement:
--   Definitions and structural lemmas for Finrank Span Image Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankSpanImageLe.lean

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
section Dim
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def PG {N r : ℕ} (D : BlockData N) (j : Fin (gmB D).T.t → ℕ) (jp : ℕ) :
    MvPolynomial (Formalism.GM.M.BVar N r (gmB D).T.t) ℚ_[p] :=
  (∏ i, (gmB D).Ehat p (r := r) i ^ j i) * (gmB D).Eplus p (r := r) ^ jp *
    (∏ i, X (Formalism.GM.M.scalZ N r (gmB D).T.t (Fin.castSucc i)) ^ (gmB D).T.z i) *
    X (Formalism.GM.M.scalZ N r (gmB D).T.t (Fin.last (gmB D).T.t)) ^ (gmB D).zPlus
end Dim
end Formalism.MainNotions.G.SymmetricFormBlocks
end


