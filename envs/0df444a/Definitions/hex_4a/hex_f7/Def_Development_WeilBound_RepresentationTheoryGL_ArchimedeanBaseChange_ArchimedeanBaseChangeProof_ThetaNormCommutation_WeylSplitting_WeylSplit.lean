-- Prove2me | Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:36.730492+00:00
-- url     : https://prove2.me/theorems/4af7dd6d-96d7-55d5-8d58-507c30439137
-- title:
--   Weyl Split
-- statement:
--   Definitions and structural lemmas for Weyl Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/WeylSplitting/WeylSplit.lean

import Definitions.hex_37.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_IsTransl
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
namespace PositivityTheory.Rg.BcB.G8.G2
def dInf {E : Type} [Field E] [NumberField E] (e : InfinitePlace E → ℤ) (R : E) : ℂ :=
  ∏ v : InfinitePlace E, (starRingEnd ℂ (v.embedding R) / (‖v.embedding R‖ : ℂ)) ^ e v / (‖v.embedding R‖ : ℂ)
def ProdDelta : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (μ : HChar E)
  (e : InfinitePlace E → ℤ), IsMu μ e → ∀ S : Set (Pl E), IsSection S → ∀ (a b : ℕ) (p₁ p₂ : E[X]), p₁ ∈ Ell E a →
    p₂ ∈ Ell E b → IsCoprime p₁ p₂ →
      (Function.mulSupport fun w : Pl E => delta w (μ.loc w) (atPl w p₁) (atPl w p₂)).Finite ∧
      ∏ᶠ w ∈ S, delta w (μ.loc w) (atPl w p₁) (atPl w p₂) = dInf e (resultant p₁ p₂)
def WeylSplit : Prop := ∀ (n a : ℕ), a ≤ n → ∀ e : ℤ, Odd e → ∀ lam : DomWeight n,
  ∃ (ι : Type) (_ : Fintype ι) (l₁ : ι → DomWeight a) (l₂ : ι → DomWeight (n - a)) (sg : ι → ℤˣ),
    (∀ i, (infOfWeight (l₁ i)).map (· + ((n - a : ℕ) : ℂ) * (e : ℂ) / 2) +
      (infOfWeight (l₂ i)).map (· + (a : ℂ) * (e : ℂ) / 2) = infOfWeight lam) ∧
    ∀ p₁ p₂ : ℂ[X], p₁.Monic → p₂.Monic → p₁.natDegree = a → p₂.natDegree = n - a → (p₁ * p₂).Separable →
      (∀ z ∈ (p₁ * p₂).roots, ‖z‖ = 1) →
      starRingEnd ℂ (chAt lam (p₁ * p₂)) =
        (starRingEnd ℂ (resultant p₁ p₂) / (‖resultant p₁ p₂‖ : ℂ)) ^ e / (‖resultant p₁ p₂‖ : ℂ) *
          ∑ i, ((sg i : ℤ) : ℂ) * starRingEnd ℂ (chAt (l₁ i) p₁) * starRingEnd ℂ (chAt (l₂ i) p₂)
def KapMul : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (a b : ℕ) (P₁ P₂ : E[X]),
  P₁ ∈ Ell E a → P₂ ∈ Ell E b → IsCoprime P₁ P₂ → kap (P₁ * P₂) = kap P₁ * kap P₂
def KapOrbAE : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ,
  ∀ (K' : ∀ w : Pl E, Subgroup (UL n w)) (f : ∀ w : Pl E, UL n w → ℂ), GlobalTheory.BCT.IsTest (KL n) K' f →
  ∀ p₁ p₂ : E[X], p₁ ∈ Ell E p₁.natDegree → p₂ ∈ Ell E p₂.natDegree → IsCoprime p₁ p₂ → p₁.natDegree + p₂.natDegree = n →
    (Function.mulSupport fun w : Pl E => kapOrb n w (atPl w p₁) (atPl w p₂) (f w)).Finite
def EllLocal : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (p₁ p₂ : E[X]), p₁ ∈ Ell E a →
  p₂ ∈ Ell E b → IsCoprime p₁ p₂ → ∀ w : Pl E, (atPl w p₁).Monic ∧ (atPl w p₂).Monic ∧ (atPl w p₁).natDegree = a ∧
    (atPl w p₂).natDegree = b ∧ (atPl w p₁ * atPl w p₂).Separable ∧ IsCsr w (atPl w p₁) ∧ IsCsr w (atPl w p₂)
def ChWMap : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (lam : InfinitePlace E → DomWeight n) (P : E[X]),
  chW lam P = ∏ v : InfinitePlace E, starRingEnd ℂ (chAt (lam v) (P.map v.embedding))
end PositivityTheory.Rg.BcB.G8.G2
end


