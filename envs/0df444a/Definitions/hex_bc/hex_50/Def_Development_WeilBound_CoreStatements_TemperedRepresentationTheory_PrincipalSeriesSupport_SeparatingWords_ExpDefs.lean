-- Prove2me | Definitions.hex_bc.hex_50.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_SeparatingWords_ExpDefs
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_SeparatingWords_ExpDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:20:05.802421+00:00
-- url     : https://prove2.me/theorems/bc50c6ac-28d2-5a63-9807-9eaf7c689dca
-- title:
--   Exp Defs
-- statement:
--   Definitions and structural lemmas for Exp Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/SeparatingWords/ExpDefs.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
namespace Ysupp.Exp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def zc (z : ℂˣ) : IrrGL k := IrrGL.ofChar (unrChar k z) (isSmoothChar_of_isUnram (isUnram_unrChar k z))
def IsTop {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (z : ℂˣ)
    (a : ℕ) : Prop :=
  (∃ w, wordMult π (List.replicate a z ++ w) ≠ 0) ∧ ∀ w, wordMult π (List.replicate (a + 1) z ++ w) = 0
def WordsSeparate : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (p : Fin n → IrrGL k) (c : Fin n → ℂ), Function.Injective p → (∀ i, ∃ w, wordMult (p i).rep w ≠ 0) →
      (∀ w, ∑ i, c i * ((wordMult (p i).rep w).toNat : ℂ) = 0) → ∀ i, c i = 0
def Deriv : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsSmooth π → π.IsIrreducible → ∀ (z : ℂˣ) (a : ℕ), 0 < a → IsTop π z a →
      ∃ (y : IrrGL k) (hd : ∑ j, (Fin.append (fun _ : Fin a => zc k z) ![y] j).1 = N),
        (∃ m : ℕ, 0 < m ∧ ∀ w, wordMult π (List.replicate a z ++ w) = (m : ℕ∞) * wordMult y.rep w) ∧
        (∀ w, wordMult y.rep (z :: w) = 0) ∧
        ∃ φ : π.IntertwiningMap (prodIrr (Fin.append (fun _ : Fin a => zc k z) ![y]) hd), Function.Injective φ
def Socle : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (z : ℂˣ) (a N : ℕ) (y : IrrGL k), (∃ w, wordMult y.rep w ≠ 0) → (∀ w, wordMult y.rep (z :: w) = 0) →
    ∀ (hd : ∑ j, (Fin.append (fun _ : Fin a => zc k z) ![y] j).1 = N)
      (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GL (Fin N) k) V) (τ : Representation ℂ (GL (Fin N) k) W),
      π.IsIrreducible → τ.IsIrreducible →
      ∀ (φ : π.IntertwiningMap (prodIrr (Fin.append (fun _ : Fin a => zc k z) ![y]) hd))
        (ψ : τ.IntertwiningMap (prodIrr (Fin.append (fun _ : Fin a => zc k z) ![y]) hd)),
        Function.Injective φ → Function.Injective ψ → Nonempty (π.Equiv τ)
end Ysupp.Exp


