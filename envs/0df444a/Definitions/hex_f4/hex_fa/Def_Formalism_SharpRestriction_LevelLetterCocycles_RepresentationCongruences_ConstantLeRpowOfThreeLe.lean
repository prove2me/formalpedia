-- Prove2me | Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:32.260266+00:00
-- url     : https://prove2.me/theorems/f4faa607-9df3-5e5b-b376-fef49e7dc3bf
-- title:
--   Constant Le Rpow Of Three Le
-- statement:
--   Definitions and structural lemmas for Constant Le Rpow Of Three Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
structure PhiData (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : ℕ) where
  φ : O⟦X⟧ →ₐ[O] O⟦X⟧
  u : O⟦X⟧
  hu : IsUnit u
  hl : (l : O) ∈ IsLocalRing.maximalIdeal O
  hl0 : (l : O) ≠ 0
  hφ0 : φ (X - C (l : O)) = u * (X - C (l : O)) * X ^ (l - 1)
  hred : ∀ f : O⟦X⟧, (φ f).map (IsLocalRing.residue O) =
    subst ((u * X ^ l).map (IsLocalRing.residue O)) (f.map (IsLocalRing.residue O))
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
noncomputable def PhiData.eps : O⟦X⟧ := 1 - P.u * X ^ (l - 1)
noncomputable def PhiData.p (s : ℕ) : O⟦X⟧ := (P.φ : O⟦X⟧ → O⟦X⟧)^[s] X
noncomputable def eO (l : ℕ) : ℕ := (IsDiscreteValuationRing.addVal O (l : O)).toNat
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
end Formalism.MainNotions.N.FrobeniusPowerSeries


