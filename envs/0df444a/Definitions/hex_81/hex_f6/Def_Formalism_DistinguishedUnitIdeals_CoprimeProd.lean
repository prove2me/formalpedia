-- Prove2me | Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
-- name    : Formalism_DistinguishedUnitIdeals_CoprimeProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:29:50.092853+00:00
-- url     : https://prove2.me/theorems/81f6ce27-d297-5f08-be7a-614fbe29d91f
-- title:
--   Coprime Prod
-- statement:
--   Definitions and structural lemmas for Coprime Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/CoprimeProd.lean

import Mathlib
import Definitions.hex_26.hex_00.Def_Formalism_DistinguishedUnitIdeals_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
def SatDist : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (d : ℕ) (p : PowerSeries O), UnitDist ϖ d p →
      ∀ (k N : ℕ) (z : PowerSeries O), PowerSeries.C (ϖ ^ N) * z ∈ Ideal.span {p ^ k} →
        z ∈ Ideal.span {p ^ k}
def ConstDist : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (d : ℕ) (p : PowerSeries O), UnitDist ϖ d p → 1 ≤ d →
      ∀ (c : O) (y N : ℕ) (a : PowerSeries O),
        PowerSeries.C (ϖ ^ N) * (PowerSeries.C c - PowerSeries.C (ϖ ^ y) * a) ∈ Ideal.span {p} →
        ϖ ^ y ∣ c
def CoprimeProd : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (d d' : ℕ) (p p' : PowerSeries O), UnitDist ϖ d p → UnitDist ϖ d' p' → CoprimeRat ϖ p p' →
      ∀ (a b : ℕ) (z : PowerSeries O), z ∈ Ideal.span {p ^ a} → z ∈ Ideal.span {p' ^ b} →
        z ∈ Ideal.span {p ^ a * p' ^ b}
end Formalism.ExponentWindows


