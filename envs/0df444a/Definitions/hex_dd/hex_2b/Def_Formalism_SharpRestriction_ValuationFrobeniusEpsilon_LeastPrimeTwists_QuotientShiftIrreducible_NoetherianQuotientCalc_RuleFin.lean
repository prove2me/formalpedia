-- Prove2me | Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:00:27.605145+00:00
-- url     : https://prove2.me/theorems/dd2b9313-a7c8-5c8c-93f9-c2aae989afab
-- title:
--   Rule Fin
-- statement:
--   Definitions and structural lemmas for Rule Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
section Len
variable {B : Type} [CommRing B] [IsLocalRing B]
end Len
section Degs
variable {k : ℕ}
end Degs
section Ring
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
end Ring
section Gens
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
def genPiece (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (T : Finset F.M) (dg : F.M → Deg k)
    (m : Deg k) : Submodule B F.M :=
  ⨆ x ∈ T, (𝒜 (m - dg x)).map ((LinearMap.toSpanSingleton R F.M x).restrictScalars B)
end Gens
end Formalism.MainNotions.V.Pf.V2.Calc


