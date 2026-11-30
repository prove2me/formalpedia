-- Prove2me | Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:48.481041+00:00
-- url     : https://prove2.me/theorems/a46447fd-be24-4ec9-914e-ec152a17b4a9
-- title:
--   Mahler Jet Coefficient Mul
-- statement:
--   Definitions and structural lemmas for Mahler Jet Coefficient Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def dd (u : V) (f : V → ℂ) : V → ℂ := fun x => fderiv ℂ f x u
def ddl {κ : Type} (v : κ → V) (L : List κ) (f : V → ℂ) : V → ℂ := L.foldr (fun a h => dd (v a) h) f
section Alg
variable {κ : Type} [Fintype κ]
open MvPolynomial
theorem sum_support_eq {σ : Type} (c : (σ →₀ ℕ) → ℂ) (r : MvPolynomial σ ℂ) (s : Finset (σ →₀ ℕ))
    (hs : r.support ⊆ s) : ∑ m ∈ r.support, r.coeff m * c m = ∑ m ∈ s, r.coeff m * c m :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.mem_support_iff, not_not] at hm; rw [hm, zero_mul]
def lin {σ : Type} (c : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →+ ℂ where
  toFun p := ∑ m ∈ p.support, p.coeff m * c m
  map_zero' := by simp
  map_add' p q := by
    classical
    rw [sum_support_eq c (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
      sum_support_eq c p _ Finset.subset_union_left, sum_support_eq c q _ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    simp only [MvPolynomial.coeff_add, add_mul]
def LJ (v : κ → V) (f : V → ℂ) : MvPolynomial κ ℂ →+ ℂ := lin (monoJet v f)
def BJ (v : κ → V) (F G : V → ℂ) : MvPolynomial (κ ⊕ κ) ℂ →+ ℂ :=
  lin fun e =>
    monoJet v F (Finsupp.sumFinsuppAddEquivProdFinsupp e).1 * monoJet v G (Finsupp.sumFinsuppAddEquivProdFinsupp e).2
def cop : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial (κ ⊕ κ) ℂ :=
  aeval fun i => X (Sum.inl i) + X (Sum.inr i)
def Pn {σ : Type} [Fintype σ] (n : σ → ℕ) : MvPolynomial σ ℂ :=
  ∏ i, C (((n i).factorial : ℂ)⁻¹) * Polynomial.aeval (X i : MvPolynomial σ ℂ) (descPochhammer ℂ (n i))
end Alg
section Alg2
open MvPolynomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]
end Alg2
end GlobalTheory.MomN.MahlerProd
namespace GlobalTheory.MomN
open GlobalTheory.MomN.MahlerProd
open scoped ContDiff
end GlobalTheory.MomN


