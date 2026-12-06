-- Prove2me | Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:34.881036+00:00
-- url     : https://prove2.me/theorems/f4e05461-ed15-5a91-8580-d97a99a0164d
-- title:
--   Lie Inj
-- statement:
--   Definitions and structural lemmas for Lie Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LieInj.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.HTLat
open scoped NNReal
namespace GlobalTheory.DetInv
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] [Algebra ℤ_[p] C] [Algebra ℤ_[p] O]
  [IsScalarTower ℤ_[p] O C] [IsAlgClosed C] [CharZero C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} {h : ℕ}
  {Γ : Type} [CommRing Γ] [Algebra ℤ_[p] Γ]
structure IsTie (P : Point p v O Λ) (D : Datum ε h Γ) (j : Λ →+* Γ)
    (φ : P.V ≃ₗ[C] (Fin h → C)) : Prop where
  lat : ∀ x, x ∈ P.latT ↔ ∀ i, φ x i ∈ (algebraMap O C).range
  act : ∀ a x, φ (P.actV a x) = (actT D (j a)).map (algebraMap O C) *ᵥ φ x
  lie : ∀ x, x ∈ P.latLie ↔ φ x ∈ D.Lie.map (incl C h)
  lieInj : Function.Injective P.bLie
  ker : ∀ x, x ∈ P.W ↔ alC C D (φ x) = 0
  fil : ∀ x, (∀ i, alC C D (φ x) i ∈ (algebraMap O C).range) ↔
    ∀ y ∈ P.latLie, P.pairV y x ∈ (algebraMap O C).range
end GlobalTheory.DetInv


