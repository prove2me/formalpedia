-- Prove2me | solution 1 for GlobalTheory.LthPowRed.not_valuation_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:43.95049+00:00
-- url     : https://prove2.me/submissions/57683b07-8904-4f9e-933a-a78a15ba1a79

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
import Theorems.hex_da.hex_62.Thm_GlobalTheory_LthPowRed_finiteDimensional_adjoin_map
import Theorems.hex_13.hex_fc.Thm_GlobalTheory_LthPowRed_core
import Theorems.hex_99.hex_f9.Thm_GlobalTheory_T_gauss_valuation_extension_unique_bertiniNoether


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution : ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    {K : Type} [Field K] [Algebra F K] (t : K), Transcendental F t →
    FiniteDimensional (IntermediateField.adjoin F {t}) K → ∀ (l : ℕ), l.Prime → ∀ (s : K),
    (∀ u : K, u ^ l ≠ s) → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring F,
    ((q : ℕ) : F) ∈ V.nonunits → ∀ W : ValuationSubring K, ((∀ a : F, algebraMap F K a ∈ W ↔ a ∈ V) ∧
    (∀ P : Polynomial F, (∀ i, P.coeff i ∈ V) → (∃ i, P.coeff i ∈ V ∧ P.coeff i ≠ 0 ∧ (P.coeff i)⁻¹ ∈ V) →
    W.valuation (Polynomial.aeval t P) = 1)) → ∀ (h : K) (c : F), h ≠ 0 → c ≠ 0 → c ∈ V → c⁻¹ ∈ V →
    ¬ W.valuation (s * h ^ l - algebraMap F K c) < 1 := by
  intro F _ _ _ _ K _ _ t ht hfin l hl s hs
  haveI : Fact (Irreducible (X ^ l - C s)) := ⟨X_pow_sub_C_irreducible_of_prime hl hs⟩
  have hf0 : (X ^ l - C s : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hl.pos s
  have hKL : FiniteDimensional K (AdjoinRoot (X ^ l - C s)) := (AdjoinRoot.powerBasis hf0).finite
  haveI : NeZero (l : F) := ⟨Nat.cast_ne_zero.2 hl.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F l
  have htL : Transcendental F (algebraMap K (AdjoinRoot (X ^ l - C s)) t) :=
    (transcendental_algebraMap_iff (algebraMap K _).injective).2 ht
  have hfinL := finiteDimensional_adjoin_map (F := F) hKL t hfin
  obtain ⟨S₀, hS₀⟩ := GlobalTheory.T.gauss_valuation_extension_unique_bertiniNoether _ htL hfinL
  refine ⟨insert l S₀, fun q hq hqS V hqV W hW h c _hh hc0 hcV hciV => ?_⟩
  have hql : q ≠ l := fun e => hqS (e ▸ Finset.mem_insert_self _ _)
  have hqS₀ : q ∉ S₀ := fun e => hqS (Finset.mem_insert_of_mem e)
  have hθ : AdjoinRoot.root (X ^ l - C s) ^ l = algebraMap K _ s := by
    have := AdjoinRoot.eval₂_root (X ^ l - C s)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    rw [AdjoinRoot.algebraMap_eq]; exact this
  have hτroot : aeval (algebraMap F _ ζ₀ * AdjoinRoot.root (X ^ l - C s)) (X ^ l - C s) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, hθ, ← map_pow, hζ₀.pow_eq_one, map_one, one_mul,
      sub_self]
  have hτ : AdjoinRoot.liftAlgHom (X ^ l - C s) (Algebra.ofId K _) _ hτroot
      (AdjoinRoot.root (X ^ l - C s)) = algebraMap F _ ζ₀ * AdjoinRoot.root (X ^ l - C s) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  exact core t hl hζ₀ s _ hθ _ hτ V hq hql hqV (hS₀ q hq hqS₀ V hqV) W hW h c hc0 hcV hciV
end GlobalTheory.LthPowRed
