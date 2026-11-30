-- Prove2me | Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T17:27:31.188555+00:00
-- url     : https://prove2.me/theorems/8688c78f-2772-5646-8086-42f5d2cf54ca
-- title:
--   Exists Solution Ord Ge Radius
-- statement:
--   Definitions and structural lemmas for Exists Solution Ord Ge Radius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}
def Agree (D : ℕ) (g g' : MvPowerSeries (Fin M) C) : Prop :=
  ∀ α : Fin M →₀ ℕ, Finsupp.degree α < D → coeff α g = coeff α g'
end
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}
def Phi (p : ℕ) (c : Fin d → ℕ → Fin d → C) (z t : Fin d → MvPowerSeries (Fin M) C) :
    Fin d → MvPowerSeries (Fin M) C :=
  fun b => z b - lgSum p c t b + t b
def iterT (p : ℕ) (c : Fin d → ℕ → Fin d → C) (z : Fin d → MvPowerSeries (Fin M) C) :
    ℕ → Fin d → MvPowerSeries (Fin M) C :=
  fun k => Nat.rec (motive := fun _ => Fin d → MvPowerSeries (Fin M) C) 0
    (fun _ t => Phi p c z t) k
def limT (p : ℕ) (c : Fin d → ℕ → Fin d → C) (z : Fin d → MvPowerSeries (Fin M) C) :
    Fin d → MvPowerSeries (Fin M) C :=
  fun b α => coeff α (iterT p c z (Finsupp.degree α + 1) b)
section
variable {p : ℕ} {c : Fin d → ℕ → Fin d → C} {z : Fin d → MvPowerSeries (Fin M) C}
  (hp : 3 ≤ p) (hc0 : ∀ a, c a 0 = Pi.single a 1)
  (hz : ∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0)
include hc0 hz
include hp
end
end
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
variable {C : Type} [Field C] {d M : ℕ}
end GlobalTheory.DepthRadii


