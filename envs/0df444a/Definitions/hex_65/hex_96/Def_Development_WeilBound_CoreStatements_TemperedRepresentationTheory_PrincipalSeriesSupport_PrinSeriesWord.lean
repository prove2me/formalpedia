-- Prove2me | Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T05:43:10.807966+00:00
-- url     : https://prove2.me/theorems/6596a07d-1794-543e-ab98-43b37b3ee6b4
-- title:
--   Prin Series Word
-- statement:
--   Definitions and structural lemmas for Prin Series Word, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/PrinSeriesWord.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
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
namespace Ysupp
def ProdSupport : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (c N : ℕ) (y : Fin c → IrrGL k) (hd : ∑ a, (y a).1 = N) (t : Fin c → Multiset (IrrGL k)),
    (∀ a, HasSupport (y a).rep (t a)) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
      π.IsIrreducible → IsSubquotient π (prodIrr y hd) → HasSupport π (∑ a, t a)
def SubEmbedding : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsSmooth π → π.IsIrreducible →
      ∃ (c : ℕ) (x : Fin c → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ a, (x a).IsCusp) ∧
        ∃ φ : π.IntertwiningMap (prodIrr x hd), Function.Injective φ
def PrinSeriesWord : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (c N : ℕ) (x : Fin c → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ a, (x a).IsUnramChar) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
      IsSmooth π → π.IsIrreducible → ∀ φ : π.IntertwiningMap (prodIrr x hd), Function.Injective φ →
        ∃ w, wordMult π w ≠ 0
end Ysupp


