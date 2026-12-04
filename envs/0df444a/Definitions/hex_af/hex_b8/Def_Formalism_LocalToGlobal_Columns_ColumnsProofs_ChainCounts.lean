-- Prove2me | Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- name    : Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:18.909372+00:00
-- url     : https://prove2.me/theorems/afb8c0b6-3882-5cfd-a4a5-08ae04deeddc
-- title:
--   Chain Counts
-- statement:
--   Definitions and structural lemmas for Chain Counts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace ChainCounts
section Gen
variable {E : Type} [Field E] [NumberField E]
def UnifAt (P : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))
theorem card_quot (P : HeightOneSpectrum (𝓞 E)) : Nat.card (𝓞 E ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
instance finite_quot (P : HeightOneSpectrum (𝓞 E)) : Finite (𝓞 E ⧸ P.asIdeal) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quot, Ne, Ideal.absNorm_eq_zero_iff]
  exact P.ne_bot
end Gen
section Scl
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def basV (q N : ℕ) (e : ℕ → ℤ) (l : Fin N) : Sp E N := ((q : E) ^ e l.1) • (Pi.single l 1 : Sp E N)
def redM (P : HeightOneSpectrum (𝓞 E)) {N : ℕ} (e : ℕ → ℤ) (κ : Sp E N ≃ₗ[E] Sp E N) : Fin N → Fin N → 𝓞 E ⧸ P.asIdeal :=
  fun l l' => redP P (((qOf P : E) ^ e l.1)⁻¹ * κ (basV (qOf P) N e l') l)
end Scl
section AtG
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end AtG
section Yb
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Yb
section Chain
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
def UnifG (Pr : Primes X) : Prop := ∀ P ∈ Pr.vGs, UnifAt P
def redIdx (j : ℕ) (b : L.β j) :
    ∀ P : rowSG Pr sel mu, Fin (R.N j + cOf R j) → Fin (R.N j + cOf R j) → 𝓞 X.E ⧸ P.1.asIdeal :=
  fun P => redM P.1 (LocE.scE (R.N j) fun i => i + 1) (L.h j b P)
def redY {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (d : Deco X.E n ST Pr.vGs) (Y : Set (Sp X.E n)) :
    ∀ P : rowSG Pr sel mu, Fin n → 𝓞 X.E ⧸ P.1.asIdeal :=
  fun P => if h : P.1 ∈ Pr.vGs then d.be ⟨P.1, h⟩ (((qOf P.1 : ℕ) : X.E) • repY Y) else 0
structure CountsN (m2 : ℕ) : Prop where
  n0 : Fintype.card (L.β 0) = 1
  nLast : Fintype.card (L.β (m2 + 1)) = 1
  nMid : ∀ j, 1 ≤ j → j ≤ m2 → Fintype.card (L.β j) ≤ (Pr.g 0 * Pr.g 1) ^ (X.f * R.N R.m ^ 2)
  ybFin : ∀ (u : Pr.Word) (p : ChPt (R := R) sel mu u (m2 + 1)), (ybSet sel mu cst p.deco.1.N).Finite
  nY : ∀ (u : Pr.Word) (p : ChPt (R := R) sel mu u (m2 + 1)),
    (ybSet sel mu cst p.deco.1.N).ncard ≤ (Pr.g 0 * Pr.g 1) ^ (X.f * R.N R.m)
end Chain
section Unram
open Classical
variable {X : Fields} {Pr : Primes X}
end Unram
section Final
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end Final
end ChainCounts
end Formalism.L2.Col


