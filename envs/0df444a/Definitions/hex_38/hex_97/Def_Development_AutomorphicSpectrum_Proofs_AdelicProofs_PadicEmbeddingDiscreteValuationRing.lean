-- Prove2me | Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:09:41.331957+00:00
-- url     : https://prove2.me/theorems/38973844-1bf7-58f3-be6f-14ffd0b7a9f2
-- title:
--   Padic Embedding Discrete Valuation Ring
-- statement:
--   Definitions and structural lemmas for Padic Embedding Discrete Valuation Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/PadicEmbeddingDiscreteValuationRing.lean

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])
theorem norm_natCast_padicComplex (p : Nat.Primes) (n : ℕ) :
    ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  have h := PadicComplex.norm_extends' (p : ℕ) (n : ℚ_[p])
  simpa using h
def unitBall : ValuationSubring K where
  carrier := {a | ‖j a‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    simpa using ha
  mem_or_inv_mem' := fun a => by
    simp only [Subring.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
      Set.mem_setOf_eq, map_inv₀, norm_inv]
    rcases le_total ‖j a‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
theorem integer_mem_unitBall (a : 𝓞 K) : (a : K) ∈ unitBall j := by
  have h : IsIntegral (unitBall j) (a : K) :=
    IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral_coe a)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2
theorem norm_integer_le_one (a : 𝓞 K) : ‖j (a : K)‖ ≤ 1 := integer_mem_unitBall j a
def primeBelow : Ideal (𝓞 K) where
  carrier := {a | ‖j (a : K)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_integer_le_one j c)).trans_lt ha
theorem mem_primeBelow {a : 𝓞 K} : a ∈ primeBelow j ↔ ‖j (a : K)‖ < 1 := Iff.rfl
instance primeBelow_isPrime : (primeBelow j).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : 𝓞 K) ∈ primeBelow j := h ▸ Submodule.mem_top
    simp [mem_primeBelow] at this
  · by_contra hc
    push_neg at hc
    obtain ⟨ha, hb⟩ := hc
    have ha1 : ‖j (a : K)‖ = 1 := le_antisymm (norm_integer_le_one j a) (not_lt.1 ha)
    have hb1 : ‖j (b : K)‖ = 1 := le_antisymm (norm_integer_le_one j b) (not_lt.1 hb)
    have := (mem_primeBelow j).1 hab
    simp [ha1, hb1] at this
theorem norm_p_lt_one : ‖j ((p : ℕ) : K)‖ < 1 := by
  rw [map_natCast, norm_natCast_padicComplex, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (p.2.one_lt))
theorem primeBelow_ne_bot : primeBelow j ≠ ⊥ := by
  intro h
  have h1 : (((p : ℕ) : 𝓞 K)) ∈ primeBelow j := by
    rw [mem_primeBelow]
    simpa using norm_p_lt_one j
  rw [h, Ideal.mem_bot] at h1
  exact p.2.ne_zero (by exact_mod_cast h1)
def place : HeightOneSpectrum (𝓞 K) := ⟨primeBelow j, primeBelow_isPrime j, primeBelow_ne_bot j⟩
end GlobalTheory.CompanionTheory.Ar.Fl.ValRing


