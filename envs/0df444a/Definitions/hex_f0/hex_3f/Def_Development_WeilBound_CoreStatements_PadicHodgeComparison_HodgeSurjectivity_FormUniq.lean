-- Prove2me | Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:45:07.613163+00:00
-- url     : https://prove2.me/theorems/f03f58cc-b322-518a-9d9c-113d40a4661f
-- title:
--   Form Uniq
-- statement:
--   Definitions and structural lemmas for Form Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/FormUniq.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
def OmRes : Prop := ∀ (K : Type) [Field K] (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (V V' : Z.Opens) (h : V' ≤ V)
  (k : inU q V' ≤ inU q V), ∃ φ : Sec q V →ₐ[K] Sec q V', (∀ g, φ g = rs h g) ∧
    (∀ (a : ℕ) (g₀ : Sec q V) (g : Fin a → Sec q V) c, IsForm q V g₀ g c →
      IsForm q V' (φ g₀) (fun j => φ (g j)) ((resU (G q a) k).pull a c)) ∧
    ∀ (a : ℕ) e e', IsOm q V a e → IsOm q V' a e' → ∀ ω, (resU (G q a) k).pull a (e ω) = e' (omMap φ a ω)
def FormUniq : Prop := ∀ (K : Type) [Field K] (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens),
  Nonempty (Lifts q V) ∧ ∀ (a : ℕ) (g₀ : Sec q V) (g : Fin a → Sec q V), ∃! c, IsForm q V g₀ g c
def TopRes : Prop := ∀ (R : Type) [CommRing R] (C : Type 1) [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) (U Q : ObjectProperty C),
  (∀ T, U T) → ∀ n, Function.Bijective ((CH.Mor.restrict F U.ι).pullC n) ∧
    ∀ z, (CH.Mor.restrict F U.ι).pullC n z ∈ relS (U.ι ⋙ F) (fun T => Q T.obj) n ↔ z ∈ relS F Q n
end CrystallineSemistableComparison.Onto
end


