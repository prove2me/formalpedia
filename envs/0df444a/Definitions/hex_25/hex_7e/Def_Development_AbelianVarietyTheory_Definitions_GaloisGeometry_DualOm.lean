-- Prove2me | Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:35:44.48905+00:00
-- url     : https://prove2.me/theorems/257e8581-49df-47fa-8527-8497e7891cb8
-- title:
--   Dual Om
-- statement:
--   Definitions and structural lemmas for Dual Om, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DualOm.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThBe0
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]
def lg {κ : Type} (k : κ) : MvPowerSeries κ ℂ_[l] :=
  PowerSeries.subst (MvPowerSeries.X k : MvPowerSeries κ ℂ_[l]) (logF l)
structure IsFrob (σ : ℂ_[l] →+* ℂ_[l]) : Prop where
  norm_eq : ∀ x, ‖σ x‖ = ‖x‖
  lift : ∀ x ∈ Wp l, ∃ y ∈ Wp l, σ x = x ^ l + (l : ℂ_[l]) * y
def at2 {κ : Type} (b0 : MvPowerSeries (Fin 2) ℂ_[l]) (x y : MvPowerSeries κ ℂ_[l]) : MvPowerSeries κ ℂ_[l] :=
  MvPowerSeries.subst (fun i : Fin 2 => if i = 0 then x else y) b0
structure IsBe0 (σ : ℂ_[l] →+* ℂ_[l]) (b0 : MvPowerSeries (Fin 2) ℂ_[l]) : Prop where
  coef : CoefWf b0
  axes : ∀ n, MvPowerSeries.coeff n b0 ≠ 0 → n 0 ≠ 0 ∧ n 1 ≠ 0
  add₁ : SimeqW (at2 b0 (lg 0 + lg 1) (lg 2) : MvPowerSeries (Fin 3) ℂ_[l]) (at2 b0 (lg 0) (lg 2) + at2 b0 (lg 1) (lg 2))
  add₂ : SimeqW (at2 b0 (lg 0) (lg 1 + lg 2) : MvPowerSeries (Fin 3) ℂ_[l]) (at2 b0 (lg 0) (lg 1) + at2 b0 (lg 0) (lg 2))
  conj : ∀ α ∈ Wp l, σ (σ α) = α →
    SimeqW (at2 b0 (MvPowerSeries.C α * lg 0) (lg 1) : MvPowerSeries (Fin 2) ℂ_[l]) (at2 b0 (lg 0) (MvPowerSeries.C (σ α) * lg 1))
structure DualOm (σ : ℂ_[l] →+* ℂ_[l]) (d : ℕ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (om om' : ρ → ℂ_[l]) : Prop where
  card : 2 * Fintype.card ρ = d
  mem : ∀ r, om r ∈ Wp l ∧ om' r ∈ Wp l
  fix : ∀ r, (σ ^ d) (om r) = om r ∧ (σ ^ d) (om' r) = om' r
  dual : ∀ r r', ∑ i ∈ Finset.range (d / 2), (σ ^ (2 * i)) (om r * om' r') = if r = r' then 1 else 0
def zOm (σ : ℂ_[l] →+* ℂ_[l]) {d : ℕ} {ρ : Type} [Fintype ρ] (om om' : ρ → ℂ_[l]) (s : ZMod d) : MvPowerSeries (ρ ⊕ ρ) ℂ_[l] :=
  if Even s.val then ∑ r, MvPowerSeries.C ((σ ^ s.val) (om r)) * lg (Sum.inl r)
  else ∑ r, MvPowerSeries.C ((σ ^ s.val) (om' r)) * lg (Sum.inr r)
end GlobalTheory.ThBe0


