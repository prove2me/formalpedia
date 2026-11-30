-- Prove2me | Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:41:15.094978+00:00
-- url     : https://prove2.me/theorems/9e20fc40-7941-4118-a8d4-e4fc232d3fd0
-- title:
--   Deg Push Fib
-- statement:
--   Definitions and structural lemmas for Deg Push Fib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_1b.Thm_SheetDecomposition_ValEq_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
namespace Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
def entPair : Ent (rk Ψ p q) → PairIx Ψ p q
  | ⟨.inl τ, ⟨l, m⟩, h⟩ => (τ, ⟨(Fin.castAdd q m, Fin.castAdd q l), h, by
      have h1 : (l : ℕ) < p := l.2
      have h2 : (m : ℕ) < p := m.2
      exact iff_of_true h2 h1⟩)
  | ⟨.inr τ, ⟨l, m⟩, h⟩ => (τ, ⟨(Fin.natAdd p m, Fin.natAdd p l), by
      have h' : (m : ℕ) < l := h
      exact ⟨show p + (m : ℕ) < p + l by omega, iff_of_false (show ¬ p + (m : ℕ) < p by omega)
        (show ¬ p + (l : ℕ) < p by omega)⟩⟩)
def dif {n : ℕ} (st : Fin n → K → ℤ) (m : Fin n) : K → ℤ :=
  st m - if h : 0 < (m : ℕ) then st ⟨m - 1, by omega⟩ else 0
def rootOf (st : ∀ s, Fin (rk Ψ p q s) → K → ℤ) (t : Ψ × Fin (p + q)) : K → ℤ :=
  if h : (t.2 : ℕ) < p then dif (st (.inl t.1)) ⟨t.2, h⟩
  else -dif (st (.inr t.1)) ⟨p + q - 1 - t.2, by have := t.2.2; show _ < q; omega⟩
section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω}
end
def uConst (Ψ : Type) [Fintype Ψ] (p q : ℕ) : ℤ :=
  uNum (rk Ψ p q) fun j => fibDeg (rootOf fun s m => plDeg ⟨s, m⟩) ((Finite.equivFin (PairIx Ψ p q)).symm j)
variable {Ψ' : Type} {Ω : Type}
def reU (ε : Ψ' → Ψ) (u : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) :
    ∀ s, Matrix (Fin (rk Ψ' p q s)) (Fin (rk Ψ' p q s)) Ω
  | .inl τ => u (.inl (ε τ))
  | .inr τ => u (.inr (ε τ))
def reEnt (ε : Ψ' → Ψ) : Ent (rk Ψ' p q) → Ent (rk Ψ p q)
  | ⟨.inl τ, x⟩ => ⟨.inl (ε τ), x⟩
  | ⟨.inr τ, x⟩ => ⟨.inr (ε τ), x⟩
end Fib
open Fib
end SheetDecomposition


