-- Prove2me | Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:45:22.250135+00:00
-- url     : https://prove2.me/theorems/52ed79a7-41c2-567e-8ba5-1b90578d016c
-- title:
--   Marked Sum Irr
-- statement:
--   Definitions and structural lemmas for Marked Sum Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MarkedSumIrr.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped Classical
namespace GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]
def markedSumIrr (G : HTGroup p) (wt sel : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ)
    (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ) : ℂ :=
  ∑ᶠ q : Cls G, if Irreducible (Quot.out q).pol ∧ (Quot.out q).Mark (sel (Quot.out q).pol) then
    wt (Quot.out q).pol * (Quot.out q).term Kf f r K φ else 0
def fullSumIrr (G : HTGroup p) (wt : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ)
    (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ) : ℂ :=
  ∑ᶠ q : Cls G, if Irreducible (Quot.out q).pol ∧ ∃ μ, (Quot.out q).Mark μ then
    wt (Quot.out q).pol * (Quot.out q).term Kf f r K φ else 0
def CompareIrr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → ∀ (wt sel : Polynomial G.F → ℂ), IsSel G sel →
    ∀ (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f →
    ∀ (r : ℕ), 0 < r → ∀ (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ),
      IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ → IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' →
      Match G r K φ K' f' →
      (G.n : ℂ) * markedSumIrr G wt sel L.K.toSubgroup f r K φ = fullSumIrr G wt L.K.toSubgroup f 1 K' f'
end GlobalTheory.LKMid


