-- Prove2me | Definitions.hex_02.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AddJFintype
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AddJFintype
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:28:18.734118+00:00
-- url     : https://prove2.me/theorems/027391a1-d3ed-596d-ab70-e2d536d4164a
-- title:
--   Add JFintype
-- statement:
--   Definitions and structural lemmas for Add JFintype, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AddJFintype.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagStep
abbrev addJ {K : Type} (J : K → Type) (N : ℕ) : Unit ⊕ K → Type := Sum.elim (fun _ => Fin (N + 1)) J
instance addJ_fintype {K : Type} (J : K → Type) [∀ k, Fintype (J k)] (N : ℕ) : ∀ k, Fintype (addJ J N k)
  | .inl _ => inferInstanceAs (Fintype (Fin (N + 1)))
  | .inr k => inferInstanceAs (Fintype (J k))
def addY {K : Type} {J : K → Type} {N : ℕ} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] [Algebra Ω₀ Ω]
    (y : (Σ k, J k) → Ω₀) (x' : Fin (N + 1) → Ω) : (Σ k, addJ J N k) → Ω
  | ⟨.inl _, a⟩ => x' a
  | ⟨.inr k, a⟩ => algebraMap Ω₀ Ω (y ⟨k, a⟩)
def addV {K : Type} (J : K → Type) (N : ℕ) : (Σ k, J k) → Σ k, addJ J N k := fun p => ⟨.inr p.1, p.2⟩
end GlobalTheory.CompanionTheory.Ar.FlagStep


