-- Prove2me | Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
-- name    : Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:40.454263+00:00
-- url     : https://prove2.me/theorems/bdc7d011-ef76-52be-b386-34b8ca4af645
-- title:
--   Rank Bound
-- statement:
--   Definitions and structural lemmas for Rank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/MetricStatements/RankBound.lean

import Mathlib
import Definitions.hex_a9.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MainNotions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.HS
open NumberField
def PropHS : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [StarRing F] [IsTotallyComplex F] (D N n δ T : ℕ)
    (X : ChowData F D N n δ) (Z : HSData X T) (J C : ℝ), 2 ≤ D → D + 1 ≤ T → 26 ≤ C → Z.ResBound J →
    Claim C T D n 1 X.Λ Z.β Z.ΛD Z.ΛT J δ X.h (Z.d T) Z.degMT
def RankBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (D N n δ T : ℕ)
    (X : ChowData F D N n δ) (Z : HSData X T) (J : ℝ), 2 ≤ D → D + 1 ≤ T → Z.ResBound J →
    (T - 1).choose D * δ ≤ Z.d T
end GlobalTheory.CompanionTheory.Ar.HS


