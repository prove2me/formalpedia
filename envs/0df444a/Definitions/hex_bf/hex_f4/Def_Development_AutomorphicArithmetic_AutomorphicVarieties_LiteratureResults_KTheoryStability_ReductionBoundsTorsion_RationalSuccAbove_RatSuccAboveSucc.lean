-- Prove2me | Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:12:30.536456+00:00
-- url     : https://prove2.me/theorems/bff4891e-c0e3-4bfe-8ba4-6741d755d9ca
-- title:
--   Rat Succ Above Succ
-- statement:
--   Definitions and structural lemmas for Rat Succ Above Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean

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
namespace PositivityTheory.KB.SimplicialChains
abbrev HC (X : Type) (n : ℕ) : Type := (Fin n → X) →₀ ℝ
def hbd (X : Type) (n : ℕ) : HC X (n + 1) →ₗ[ℝ] HC X n :=
  Finsupp.linearCombination ℝ fun t : Fin (n + 1) → X =>
    ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (t ∘ j.succAbove) (1 : ℝ)
def cone {X : Type} (a : X) (n : ℕ) : HC X n →ₗ[ℝ] HC X (n + 1) :=
  Finsupp.lmapDomain ℝ ℝ fun t : Fin n → X => (Fin.cons a t : Fin (n + 1) → X)
def chMap {X Y : Type} (f : X → Y) (n : ℕ) : HC X n →ₗ[ℝ] HC Y n :=
  Finsupp.lmapDomain ℝ ℝ fun t : Fin n → X => f ∘ t
section Tuples
variable {X Y Z : Type}
end Tuples
section Group
variable {G : Type} [Group G]
def rho (a : G) (n : ℕ) : HC G n →ₗ[ℝ] HC G n := chMap (· * a) n
def hD (a : G) : ∀ n, HC G n →ₗ[ℝ] HC G (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℝ fun t : Fin (n + 1) → G =>
      cone (t 0) (n + 1) (Finsupp.single t 1 - rho a (n + 1) (Finsupp.single t 1)
        - hD a n (hbd G n (Finsupp.single t 1)))
def rat {n : ℕ} (x : Fin (n + 1) → G) : Fin n → G := fun i => (x i.castSucc)⁻¹ * x i.succ
def ph (n : ℕ) : HC G (n + 1) →ₗ[ℝ] HC G n := Finsupp.lmapDomain ℝ ℝ rat
def ps (n : ℕ) : HC G n →ₗ[ℝ] HC G (n + 1) := Finsupp.lmapDomain ℝ ℝ Fin.partialProd
def ibd (G : Type) [Group G] (m : ℕ) : HC G (m + 1) →ₗ[ℝ] HC G m :=
  Finsupp.linearCombination ℝ fun g =>
    Finsupp.single (fun i => g i.succ) 1 +
      ∑ j : Fin (m + 1), ((-1 : ℝ) ^ ((j : ℕ) + 1)) • Finsupp.single (Fin.contractNth j (· * ·) g) 1
def icmap {H : Type} [Group H] (f : G →* H) (m : ℕ) : HC G m →ₗ[ℝ] HC H m :=
  Finsupp.lmapDomain ℝ ℝ fun g i => f (g i)
def hI (a : G) (m : ℕ) : HC G m →ₗ[ℝ] HC G (m + 1) := ph (m + 1) ∘ₗ hD a (m + 1) ∘ₗ ps m
end Group
end PositivityTheory.KB.SimplicialChains


