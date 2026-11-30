-- Prove2me | Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:41:41.394692+00:00
-- url     : https://prove2.me/theorems/3069399a-c1f3-500c-a18f-afc15d845f4f
-- title:
--   Two Sums Condition
-- statement:
--   Definitions and structural lemmas for Two Sums Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TwoSumsCondition.lean

import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
abbrev wK' (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K'] (c : WW p) : K' :=
  algebraMap (K0 p) K' (algebraMap (WW p) (K0 p) c)
def sOf {p : ℕ} [Fact p.Prime] {n' r0 r1 : ℕ} (B : OmBasis p n') (K' : Type) [Field K'] [Algebra (K0 p) K']
    (μ : PowerSeries K') (x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1) : MvPowerSeries (Zidx n' r0 r1) K' :=
  PowerSeries.subst (coordZ B K' 1 x) μ
def TwoSumsCondition (p : ℕ) [Fact p.Prime] : Prop :=
  5 ≤ p → ∀ c : WW p, (sigW p)^[2] c = c → ∀ (n' r0 r1 : ℕ), 2 ≤ n' → Even n' → ∀ (B : OmBasis p n')
    (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K'), vp ^ (p ^ 2 - 1) = (p : K') →
    ∀ μ : PowerSeries K', PowerSeries.constantCoeff μ = 0 →
      (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X →
    ∃ u : Fin n' → K', (∀ s, u s ∈ Rp p K' vp) ∧ ∃ Y : MvPowerSeries (Zidx n' r0 r1) K', IntR (Rp p K' vp) Y ∧
      ∑ e : Eidx n' r0 r1, (MvPowerSeries.C (wK' p K' c) * (sOf B K' μ (Sum.inl e) * sOf B K' μ (Sum.inr e) ^ p) -
          MvPowerSeries.C (wK' p K' (sigW p c)) * (sOf B K' μ (Sum.inr e) * sOf B K' μ (Sum.inl e) ^ p)) =
        hhS p K' u + MvPowerSeries.C (p : K') * Y
variable {p : ℕ} [hp : Fact p.Prime]
end Formalism.MainNotions.FormalGroupSystem.Pf


