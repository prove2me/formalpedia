-- Prove2me | Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:14:00.91814+00:00
-- url     : https://prove2.me/theorems/de6bad2b-37fe-53fd-8cec-652ba9263954
-- title:
--   Om Mor Pull Indep
-- statement:
--   Definitions and structural lemmas for Om Mor Pull Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/OmMorPullIndep.lean

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.IterG
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
def PtN (P : F.ptK κ ⟶ F.ptK κ) : ℕ → (F.ptK κ ⟶ F.ptK κ)
  | 0 => 𝟙 _
  | N + 1 => PtN P N ≫ P
theorem dpPow {φb : b.R →+* b.R} (dφ : IsDPMorphism b.γ b.γ φb) (N : ℕ) : IsDPMorphism b.γ b.γ (φb ^ N) := by
  induction N with
  | zero => exact (DPMorphism.id _).isDPMorphism
  | succ N ih =>
    rw [pow_succ]
    exact IsDPMorphism.comp _ ih dφ
theorem strN {φb : b.R →+* b.R} (P : F.ptK κ ⟶ F.ptK κ)
    (str : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (φb r))) (N : ℕ)
    (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R) :
    ((PtN P N).app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ ((φb ^ N) r)) := by
  induction N generalizing r with
  | zero => rfl
  | succ N ih =>
    change (P.app B₀ ((PtN P N).app B₀ y)).1.1 (Ideal.Quotient.mk _ r) = _
    rw [str, ih, pow_succ, RingHom.mul_def, RingHom.comp_apply]
theorem hcN {Λ : Type} [CommRing Λ] {c : Λ →+* b.R} {φb : b.R →+* b.R} {σ₀ : Λ →+* Λ} (hc : ∀ a, φb (c a) = c (σ₀ a))
    (N : ℕ) (a : Λ) : (φb ^ N) (c a) = c ((σ₀ ^ N) a) := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, hc, ih]
variable (ht) in

def morN {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) {φb : b.R →+* b.R} (dφ : IsDPMorphism b.γ b.γ φb)
    (P : F.ptK κ ⟶ F.ptK κ) (str : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (φb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, φb (c a) = c (σ₀ a)) (N : ℕ) :
    CH.Mor (B.OM (F.cr b ht κ) c) (B.OM (F.cr b ht κ) c) (σ₀ ^ N) :=
  B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (φb ^ N) rfl (dpPow dφ N) (PtN P N) (strN P str N))
    (σ₀ ^ N) (hcN hc N)
variable (ht) in

def mor1 {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) {φb : b.R →+* b.R} (dφ : IsDPMorphism b.γ b.γ φb)
    (P : F.ptK κ ⟶ F.ptK κ) (str : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (φb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, φb (c a) = c (σ₀ a)) : CH.Mor (B.OM (F.cr b ht κ) c) (B.OM (F.cr b ht κ) c) σ₀ :=
  B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) φb rfl dφ P str) σ₀ hc
end CrystallineSemistableComparison.IterG


