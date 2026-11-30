-- Prove2me | Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:56:50.873253+00:00
-- url     : https://prove2.me/theorems/0bec7f4a-607d-4851-9027-82ffb6ceab1c
-- title:
--   Exists Aut All
-- statement:
--   Definitions and structural lemmas for Exists Aut All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutAll.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
def IsGen (T : Tower p Ω) (m s : ℕ) (τ γ : Gal p Ω) : Prop :=
  (∀ n, τ (T.ζ n) = T.ζ n) ∧ (∀ n, τ (T.qq n) = T.ζ n ^ (p ^ s) * T.qq n) ∧
  (∀ n, γ (T.ζ n) = T.ζ n ^ (1 + p ^ m)) ∧ ∀ n, γ (T.qq n) = T.qq n
def Infl1 (T : Tower p Ω) (G : Subgroup (Gal p Ω)) (w : Gal p Ω → Ω) : Prop :=
  ∀ g ∈ G, ∀ t ∈ Hinf T, w (g * t) = w g ∧ t (w g) = w g
def Infl2 (T : Tower p Ω) (G : Subgroup (Gal p Ω)) (ξ : Gal p Ω → Gal p Ω → Ω) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, ∀ t ∈ Hinf T, ∀ t' ∈ Hinf T,
    ξ (g * t) (h * t') = ξ g h ∧ t (ξ g h) = ξ g h
def CobI (T : Tower p Ω) (G : Subgroup (Gal p Ω)) (k : ℕ) (χ : Gal p Ω → ZMod (p ^ k))
    (ξ : Gal p Ω → Gal p Ω → Ω) : Prop :=
  ∃ w : Gal p Ω → Ω, IntegralLocallyConstCochainModPow k G w ∧ Infl1 T G w ∧ ∀ g ∈ G, ∀ h ∈ G,
    Cong p k (ξ g h) (((χ g).val : Ω) * g (w h) - w (g * h) + w g)
def relInv (ξ : Gal p Ω → Gal p Ω → Ω) (τ γ : Gal p Ω) (a : ℕ) : Ω :=
  ξ γ τ - ξ (τ ^ a) γ - ∑ i ∈ Finset.Ico 1 a, ξ (τ ^ i) τ
def relD (τ γ : Gal p Ω) (a : ℕ) (x y : Ω) : Ω :=
  (a : Ω) * γ x - ∑ i ∈ Finset.range a, (τ ^ i) x + y - (τ ^ a) y
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
end GlobalTheory.K5.Rel


