-- Prove2me | Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
-- name    : Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:11.208926+00:00
-- url     : https://prove2.me/theorems/abe0f10c-49d8-54c6-a1fb-a5f10ed7017e
-- title:
--   Fischer
-- statement:
--   Definitions and structural lemmas for Fischer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/Fischer.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.SW
namespace GlobalTheory.Ker
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}
abbrev WR (X : Data E r) (n : ℕ) : Type := X.Ψ → Fin n → Fin r → ℂ
def embR (y : Matrix (Fin n) (Fin r) E) : WR X n := fun τ k a => τ.1 (y k a)
def zR (x : Frame X.Ψ r) (v : WR X n) : Fin n → Fin g → ℂ := fun k i =>
  if ((idx i).2 : ℕ) < X.p0 then
    hermC (idx i).1.1 X.Gm (FD.col (mat x (idx i).1) (idx i).2) (v (idx i).1 k)
  else ((mat x (idx i).1)⁻¹ *ᵥ v (idx i).1 k) (idx i).2
def EFR (v v' : WR X n) : ℝ :=
  ∑ τ : X.Ψ, ∑ k, 2 * (τ.1 (-(X.κ0 / 2)) * hermC τ.1 X.Gm (v τ k) (v' τ k)).re
def gaussR (x : Frame X.Ψ r) (z : Fin n → Fin g → ℂ) : ℂ :=
  cexp (-(Real.pi / 2 * ∑ k, GlobalTheory.Dict.hx X bas idx x (z k) (z k)))
def thR (φ : TF n g) (x : Frame X.Ψ r) (v : WR X n) : ℂ :=
  gaussR X bas idx x (zR X idx x v) * thA X bas idx φ x (zR X idx x v)
def latR (n N : ℕ) : AddSubgroup (WR X n) :=
  AddSubgroup.closure {v | ∃ y : Matrix (Fin n) (Fin r) E, (∀ k, y k ∈ X.Λ) ∧ v = N • embR X y}
def IsONFr (x : Frame X.Ψ r) : Prop := ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X
def IdemTwo (w : E) : Prop := ∃ b : E, IsIntegral ℤ b ∧ w * cc w = 2 * b
def fischer {σ : Type} (P Q : MvPolynomial σ ℂ) : ℂ :=
  ∑ m ∈ P.support, ((m.prod fun _ e => e.factorial : ℕ) : ℂ) * (P.coeff m * conj (Q.coeff m))
end
end GlobalTheory.Ker


